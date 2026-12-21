(* Parallel invocation of tactics *)

(* Forked children must never touch the toplevel's standard descriptors:
   under an IDE (coqtop -emacs, coqidetop) stdin/stdout carry the prover
   protocol, and a child that escapes into the read-eval-print loop starts
   competing with the parent for those channels, desynchronizing the UI
   from the kernel (issue #180).  This can actually happen: on Ctrl-C the
   toplevel's [Sys.catch_break] handler raises [Sys.Break] in every
   process of the terminal's foreground group, including our forks, and
   [Proofview.tclOR] does not catch critical exceptions, so a worker
   unwinds past [Unix._exit] into [Coqloop].  Detaching the descriptors
   makes any such escape harmless (the REPL reads EOF and exits), and
   restoring the default SIGINT behaviour makes Ctrl-C simply kill the
   child. *)
let detach_child () =
  Sys.set_signal Sys.sigint Sys.Signal_default;
  (* A child that still escapes past [Unix._exit] (a critical exception
     unwinding into the toplevel loop, which then reads EOF from
     /dev/null and exits normally) must report failure, not success:
     legitimate terminations use [Unix._exit], which bypasses
     [at_exit].  Exiting immediately here also prevents flushing of
     inherited channel buffers (the concern of PR #229) on any
     remaining [Stdlib.exit] path. *)
  at_exit (fun () -> Unix._exit 2);
  (* An exception must never escape from a freshly forked child; and a
     child whose descriptors could not be detached would keep the
     toplevel's protocol channels, recreating the hazard above, so
     abort it outright (its exit status reports a failed tactic). *)
  try
    let devnull = Unix.openfile "/dev/null" [Unix.O_RDWR] 0o600 in
    Unix.dup2 devnull Unix.stdin;
    Unix.dup2 devnull Unix.stdout;
    Unix.dup2 devnull Unix.stderr;
    (* [openfile] returns the lowest free descriptor: if a standard
       descriptor was closed at fork time, [devnull] IS that
       descriptor, and closing it would undo its own redirection. *)
    if devnull <> Unix.stdin && devnull <> Unix.stdout && devnull <> Unix.stderr
    then Unix.close devnull
  with _ -> Unix._exit 2

(* The body of a forked worker: detach from the toplevel, run the
   tactic, and report success or failure through the exit status.
   When [time > 0] the worker also arms a SIGALRM deadline slightly
   beyond the timeout: the parent normally kills it earlier, so the
   alarm only bounds the lifetime of a worker orphaned by a parent
   that died without cleaning up -- and a worker signalling itself
   cannot hit a recycled pid. *)
let worker time tac =
  detach_child ();
  (* Arm the alarm only for a representable deadline: [Unix.alarm]
     truncates its argument to a 32-bit [unsigned int], and [time + 5]
     must not overflow [int] (31 bits on a 32-bit build).  A larger
     [time] -- never a real time limit -- leaves the alarm unarmed
     rather than firing early and killing a live worker before its
     timeout. *)
  if time > 0 && time <= 1_000_000_000 then
    begin
      Sys.set_signal Sys.sigalrm Sys.Signal_default;
      ignore (Unix.alarm (time + 5))
    end;
  Proofview.tclOR
    (Proofview.tclBIND tac (fun _ -> Unix._exit 0))
    (fun _ -> Unix._exit 1)

(* Restart [f x] when interrupted by a signal whose OCaml handler
   returns normally: the kernel then fails the underlying system call
   with EINTR, which must not be confused with a real error.  A
   handler that raises instead -- [Sys.Break] on Ctrl-C -- propagates
   out of [f] as usual. *)
let rec restart_on_eintr f x =
  try f x with Unix.Unix_error (Unix.EINTR, _, _) -> restart_on_eintr f x

(* [f ()] with SIGINT and SIGALRM blocked in the calling thread, so
   that neither Ctrl-C ([Sys.Break]) nor an enclosing [Timeout] can
   interrupt it; a signal arriving meanwhile is delivered when [f]
   returns.  [Fun.protect] is not used: the exception of that signal,
   raised while the mask is restored, must propagate as itself rather
   than as [Fun.Finally_raised]. *)
let with_signals_blocked f =
  let old = Thread.sigmask Unix.SIG_BLOCK [Sys.sigint; Sys.sigalrm] in
  let restore () = ignore (Thread.sigmask Unix.SIG_SETMASK old) in
  match f () with
  | r -> restore (); r
  | exception e ->
     let e = Exninfo.capture e in
     restore ();
     Exninfo.iraise e

(* The workers forked and not yet reaped are kept in [unreaped].  The
   kernel cannot recycle the pid of a child until it is reaped, so
   only these pids may be signalled: any other may by now denote an
   unrelated process, or a child started by other code in this
   process.  To keep the record exact, a worker is added to it and
   removed from it with signals blocked (see [with_signals_blocked]),
   in the same step as it is forked or reaped. *)

(* Poll the worker [pid] without blocking, removing it from [unreaped]
   when it has finished.  Call with signals blocked.  A worker whose
   status is lost -- ECHILD: reaped by other code -- counts as
   failed. *)
let poll_worker unreaped pid =
  let finished r = unreaped := List.filter (fun p -> p <> pid) !unreaped; r in
  match restart_on_eintr (Unix.waitpid [Unix.WNOHANG]) pid with
  | (0, _) -> `Running
  | (_, Unix.WEXITED 0) -> finished `Succeeded
  | (_, Unix.WSIGNALED s) when s = Sys.sigint -> finished `Interrupted
  | _ -> finished `Failed
  | exception Unix.Unix_error (Unix.ECHILD, _, _) -> finished `Failed

(* SIGKILL and reap the [unreaped] workers.  SIGKILL, unlike SIGTERM,
   cannot be caught: a worker inherits every signal handler of the
   process, and one that handled SIGTERM instead of dying would leave
   the cleanup waiting for it forever.  Workers hold nothing that
   needs an orderly shutdown, and a killed worker dies at once, so
   blocking signals for the whole cleanup delays an interrupt only
   briefly. *)
let kill_children unreaped =
  with_signals_blocked
    (fun () ->
      List.iter
        (fun pid ->
          if poll_worker unreaped pid = `Running then
            begin
              (try Unix.kill pid Sys.sigkill
               with Unix.Unix_error (Unix.ESRCH, _, _) -> ());
              (try ignore (restart_on_eintr (Unix.waitpid []) pid)
               with Unix.Unix_error (Unix.ECHILD, _, _) -> ());
              unreaped := List.filter (fun p -> p <> pid) !unreaped
            end)
        !unreaped)

(* Bounds of the interval between two polls of the workers.  The
   interval starts short and doubles, so a result arriving at time [t]
   is noticed by about [2t] but at most 50 ms late.  The bound keeps
   the delay small when sequential calls -- reconstruction batches --
   add it up, while polling, a few non-blocking system calls each
   time, costs about 0.1% of an otherwise idle core.  Waiting never
   extends past the deadline, and a signal cuts the sleep short. *)
let min_poll_interval = 0.001
let max_poll_interval = 0.05

(* The parent waits by polling each of its own workers with
   [waitpid [WNOHANG]], sleeping in between, and checks the deadline
   against the clock.  The parent shares its process with Rocq and
   every other extension, so it must not touch process-wide state it
   does not own, and must not depend on what other code in the
   process does:

   - [Unix.wait] reaps any child of the process: it would steal the
     exit status of a child started by other code, whose pid could
     then be recycled while that code still holds it.  [waitpid] on
     our own pids touches no other child.

   - Rocq's [Control.timeout], and [Proofview.tclTIMEOUT] built on it,
     are unsuitable here (as of Rocq 9.2, unchanged on master):
     * they take over the process-wide real-time interval timer and
       SIGALRM handler, which other code may be using;
     * the timeout is an asynchronous exception: any catch-all
       handler in the timed code swallows it, after which the timer
       never fires again (Coq issue #7430), and it is raised only at
       OCaml poll points, so long-running C code delays it;
     * restoring the previous timer after the timed function returns
       is not protected from the signal (on OCaml 5 without
       memprof-limits): a SIGALRM landing in that window raises
       inside the cleanup, failing with the anomaly
       "Fun.Finally_raised: Control.Timeout" and possibly leaving an
       enclosing timer unrestored, so that an enclosing [Timeout]
       never fires.  Stress testing with workers finishing at the
       deadline hit this about once in 3600 calls.
     Killing a worker process works whatever the code in it does.

   - Interrupts arrive either as SIGINT ([Sys.Break], which also cuts
     the sleep short) or, with no signal at all, through Rocq's
     interrupt flag, which is noticed only where
     [Control.check_for_interrupt] is called -- so every poll calls
     it. *)
let await time unreaped pids =
  let deadline =
    if time > 0 then Unix.gettimeofday () +. float_of_int time else infinity
  in
  let rec poll running interval =
    Control.check_for_interrupt ();
    let polled =
      with_signals_blocked
        (fun () ->
          List.map (fun pid -> (pid, poll_worker unreaped pid)) running)
    in
    let find r = List.find_opt (fun (_, r') -> r' = r) polled in
    (* The workers have the default SIGINT behaviour, so a worker
       killed by SIGINT means Ctrl-C: propagate the interrupt instead
       of racing with the parent's own pending [Sys.Break] (losing that
       race would turn the user's interrupt into a mere tactic
       failure). *)
    if find `Interrupted <> None then
      raise Sys.Break
    else
      match find `Succeeded with
      | Some (pid, _) -> Some (Hhlib.index pid pids)
      | None ->
         match List.filter (fun (_, r) -> r = `Running) polled with
         | [] -> None
         | running ->
            let left = deadline -. Unix.gettimeofday () in
            if left <= 0. then
              None
            else
              begin
                Unix.sleepf (Float.min interval left);
                poll (List.map fst running)
                  (Float.min (2. *. interval) max_poll_interval)
              end
  in
  poll pids min_poll_interval

(* Run the tactics [lst0] in parallel worker processes, for at most
   [time] seconds when [time > 0].  [cont i tac] continues with the
   [i]-th tactic [tac] of the first worker to succeed, or with [i = -1]
   and a timeout failure when none succeeds. *)
let partac time lst0 cont =
  let unreaped = ref [] in
  let rec fork_workers lst =
    match lst with
    | [] ->
       let res = await time unreaped (List.rev !unreaped) in
       kill_children unreaped;
       `Done res
    | tac :: t ->
       (* With signals blocked, a Ctrl-C or an enclosing [Timeout]
          arriving during the fork is delivered to the child only once
          [worker] has detached it from the toplevel, and to the parent
          only once the pid is recorded. *)
       match
         with_signals_blocked
           (fun () ->
             match Unix.fork () with
             | 0 -> Some (worker time tac)
             | pid -> unreaped := pid :: !unreaped; None)
       with
       | Some w -> `Worker w
       | None -> fork_workers t
  in
  (* An interrupt ([Sys.Break]) or an enclosing [Timeout] can stop the
     parent anywhere outside [with_signals_blocked]; the workers must be
     killed and reaped before the exception propagates, or they are
     leaked. *)
  match
    try fork_workers lst0
    with e ->
      let e = Exninfo.capture e in
      kill_children unreaped;
      Exninfo.iraise e
  with
  | `Worker w -> w
  | `Done (Some i) -> cont i (List.nth lst0 i)
  | `Done None -> cont (-1) (Proofview.tclZERO Logic_monad.Tac_Timeout)

(* [tac], failing with a timeout unless it succeeds within [time]
   seconds.  The tactic is first run in a worker process, which can be
   killed whatever it does (see [await] for why Rocq's own timeout is
   not used); on success it is replayed in the calling process.  A
   non-positive [time] leaves no time to run [tac], so it fails at
   once, whereas [partac] would take it as the absence of a limit. *)
let ptimeout time tac =
  if time <= 0 then
    Proofview.tclZERO Logic_monad.Tac_Timeout
  else
    partac time [tac] (fun _ tac -> tac)
