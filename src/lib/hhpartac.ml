(* Parallel invocation of tactics *)

(* Runs the tactics of [lst0] in forked workers, for at most [time] seconds
   unless [time] is 0, and continues with the first one that succeeds.  Each
   worker holds the only write end of a pipe of its own, so the parent sleeps
   in [Unix.select] until a worker exits and closes it, and then reaps that
   worker by its pid: [Unix.wait] would also reap the process's other
   children, such as prover jobs still running while their proof is
   reconstructed.  A process the worker forked may keep the pipe open after
   the worker exits, so every second without an end of file the workers are
   also polled.

   Only the parent bounds the workers, so an exception that stops it, such as
   Ctrl-C or an enclosing [Timeout], stops them too. *)
let partac time lst0 cont =
  (* The workers not yet reaped: position in [lst0], pid and pipe. *)
  let running = ref [] in
  let reaped ((_, _, fd) as worker) =
    running := List.filter (fun w -> w != worker) !running;
    Unix.close fd
  in
  let clean () =
    List.iter
      (fun (_, pid, _) ->
         try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> ())
      !running;
    List.iter
      (fun ((_, pid, _) as worker) ->
         (try ignore (Unix.waitpid [] pid) with Unix.Unix_error _ -> ());
         reaped worker)
      !running
  in
  let exited ((_, pid, _) as worker) =
    match Unix.waitpid [Unix.WNOHANG] pid with
    | (0, _) -> None
    | (_, status) -> Some (worker, status)
  in
  (* The position of the first worker to succeed. *)
  let rec wait deadline =
    let remaining = deadline -. Unix.gettimeofday () in
    if !running = [] || (time > 0 && remaining <= 0.) then
      None
    else
      let finished =
        match
          Unix.select (List.map (fun (_, _, fd) -> fd) !running) [] []
            (if time > 0 then Float.min remaining 1. else 1.)
        with
        | (fd :: _, _, _) ->
           let (_, pid, _) as worker =
             List.find (fun (_, _, fd') -> fd' = fd) !running
           in
           Some (worker, snd (Unix.waitpid [] pid))
        | ([], _, _) -> List.find_map exited !running
        | exception Unix.Unix_error (Unix.EINTR, _, _) -> None
      in
      match finished with
      | None -> wait deadline
      | Some ((i, _, _) as worker, status) ->
         reaped worker;
         if status = Unix.WEXITED 0 then Some i else wait deadline
  in
  let rec pom i lst =
    match lst with
    | [] ->
       let first = wait (Unix.gettimeofday () +. float_of_int time) in
       clean ();
       `Parent first
    | tac :: t ->
       let (r, w) = Unix.pipe ~cloexec:true () in
       (* The signals that raise an exception wait until the worker is in
          [running]. *)
       let mask = Unix.sigprocmask Unix.SIG_BLOCK [Sys.sigint; Sys.sigalrm] in
       let unblock () = ignore (Unix.sigprocmask Unix.SIG_SETMASK mask) in
       match Unix.fork () with
       | 0 ->
          (* Ctrl-C reaches the worker too.  [Proofview.tclOR] does not catch
             the exception it would raise, which would return the worker to
             the toplevel. *)
          Sys.set_signal Sys.sigint Sys.Signal_default;
          unblock ();
          `Worker
            (Proofview.tclOR
               (Proofview.tclBIND tac (fun _ -> Unix._exit 0))
               (fun _ -> Unix._exit 1))
       | pid ->
          running := (i, pid, r) :: !running;
          Unix.close w;
          unblock ();
          pom (i + 1) t
       | exception e -> unblock (); raise e
  in
  match
    try pom 0 lst0 with e ->
      let e = Exninfo.capture e in
      clean ();
      Exninfo.iraise e
  with
  | `Worker tac -> tac
  | `Parent (Some i) -> cont i (List.nth lst0 i)
  | `Parent None -> cont (-1) (Proofview.tclZERO Logic_monad.Tac_Timeout)
