(* Parallel function invocation (for Unix) *)

open Hammer_lib

type ('a, 'b) sum = Inl of 'a | Inr of 'b

(* Jobs running in forked children: the pid of each with the read end of its
   pipe.  A child is the only writer of its pipe, since a message too long for
   the pipe is written in parts, between which other children could write. *)
type ('a, 'b) t = {
  progress_fn : 'a -> unit;
  deadline : float;
  mutable jobs : (int * in_channel) list;
}

let pipe_of (_, ic) = Unix.descr_of_in_channel ic

(* Stops the remaining jobs, with the commands they run, and reaps them; an
   interrupt waits until it is done.  A shell blocks signals while it starts a
   command, which may then miss the signal to the group, so the groups that
   still exist are signalled again for a moment. *)
let stop p =
  Hhlib.with_signals_blocked @@ fun () ->
  let kill pid =
    try Unix.kill pid Sys.sigterm; true with Unix.Unix_error _ -> false
  in
  let rec kill_groups tries pids =
    let left = List.filter (fun pid -> kill (- pid)) pids in
    if left <> [] && tries > 1 then
      begin
        Unix.sleepf 0.001;
        kill_groups (tries - 1) left
      end
  in
  let pids = List.map fst p.jobs in
  List.iter (fun pid -> ignore (kill (- pid)); ignore (kill pid)) pids;
  List.iter
    (fun (pid, ic) ->
       close_in_noerr ic;
       try ignore (Unix.waitpid [] pid) with Unix.Unix_error _ -> ())
    p.jobs;
  p.jobs <- [];
  kill_groups 10 pids

(* No jobs yet; those that [start] adds may run for [time] seconds from now.
   An interrupt may arrive as soon as a job runs, so what is to call [stop] on
   it has to be in place before [start]. *)
let create (progress_fn : 'a -> unit) time =
  { progress_fn; deadline = Unix.gettimeofday () +. time; jobs = [] }

(* Starts the jobs of [lst], each in a forked child.  The parent holds only the
   read ends of the pipes, so the children it forks later cannot keep a job's
   pipe open, and it reaps each job by its pid.  Each child is the leader of a
   process group of its own, so that [stop] reaches the commands it runs. *)
let start p (lst : (('a -> unit) -> 'b) list) =
  let run f r w =
    try
      Unix.close r;
      let oc = Unix.out_channel_of_descr w in
      let send msg = output_value oc msg; flush oc in
      send (Inr (f (fun a -> send (Inl a))));
      Unix._exit 0
    with _ -> Unix._exit 1
  in
  let start f =
    (* Signals are blocked until the job is recorded, and in the child until
       an interrupt kills it.  Nor can the child keep a handler of the parent
       for the signal of [stop], which waits for it. *)
    let child =
      Hhlib.with_signals_blocked @@ fun () ->
      let (r, w) = Unix.pipe ~cloexec:true () in
      match Unix.fork () with
      | 0 ->
         List.iter (fun s -> Sys.set_signal s Sys.Signal_default)
           [Sys.sigint; Sys.sigterm];
         ignore (Unix.setsid ());
         Some (r, w)
      | pid ->
         p.jobs <- p.jobs @ [(pid, Unix.in_channel_of_descr r)];
         Unix.close w;
         None
      | exception e -> Unix.close r; Unix.close w; raise e
    in
    Option.iter (fun (r, w) -> run f r w) child
  in
  List.iter start lst

(* Waits until the next result arrives, every job has finished or [deadline]
   passes, and returns the result if any.  A user interface may interrupt Rocq
   with a flag instead of a signal, so the flag is checked at intervals. *)
let rec receive p deadline =
  Control.check_for_interrupt ();
  if p.jobs = [] then None else
    let remaining = Float.max 0. (deadline -. Unix.gettimeofday ()) in
    let interval = Float.min remaining 0.1 in
    match Unix.select (List.map pipe_of p.jobs) [] [] interval with
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> receive p deadline
    | ([], _, _) -> if interval < remaining then receive p deadline else None
    | (fd :: _, _, _) ->
       let (pid, ic) as job = List.find (fun job -> pipe_of job = fd) p.jobs in
       match input_value ic with
       | Inl pr -> p.progress_fn pr; receive p deadline
       | Inr value -> Some value
       | exception (End_of_file | Failure _) ->
          (* the job has exited, or was killed while writing *)
          Hhlib.with_signals_blocked (fun () ->
            p.jobs <- List.filter (fun job' -> job' != job) p.jobs;
            close_in_noerr ic;
            ignore (Unix.waitpid [] pid));
          receive p deadline

(* The next result, waiting for it within the jobs' time limit. *)
let next p = receive p p.deadline

(* The results that have already arrived, without waiting. *)
let ready p =
  let rec drain acc =
    match receive p neg_infinity with
    | Some value -> drain (value :: acc)
    | None -> List.rev acc
  in
  drain []

(* Runs the jobs and returns the first result. *)
let run_parallel time lst =
  let p = create ignore time in
  Hhlib.protect (fun () -> stop p) (fun () -> start p lst; next p)

(* [Sys.command cmd] in a child, which an interrupt stops: [Sys.command] itself
   ignores Ctrl-C until [cmd] ends.  Not for use in a job, whose own [stop]
   would not reach the child. *)
let command cmd =
  match run_parallel infinity [fun _ -> Sys.command cmd] with
  | Some status -> status
  | None -> 255
