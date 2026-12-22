(* Parallel function invocation (for Unix) *)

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

(* Stops the remaining jobs, with the commands they run, and reaps them. *)
let stop p =
  let kill pid = try Unix.kill pid Sys.sigterm with Unix.Unix_error _ -> () in
  (* The group does not exist yet if the job has only just been forked. *)
  List.iter (fun (pid, _) -> kill (- pid); kill pid) p.jobs;
  List.iter
    (fun (pid, ic) ->
       close_in_noerr ic;
       try ignore (Unix.waitpid [] pid) with Unix.Unix_error _ -> ())
    p.jobs

(* Starts the jobs of [lst], each in a forked child, to run for at most
   [time] seconds.  The parent holds only the read ends of the pipes, so the
   children it forks later cannot keep a job's pipe open, and it reaps each
   job by its pid.  Each child is the leader of a process group of its own, so
   that [stop] reaches the commands it runs.  When a job cannot be started, or
   an interrupt arrives, those started before it are stopped. *)
let start (progress_fn : 'a -> unit) time (lst : (('a -> unit) -> 'b) list) =
  let p =
    { progress_fn; deadline = Unix.gettimeofday () +. time; jobs = [] }
  in
  let start f =
    let (r, w) = Unix.pipe ~cloexec:true () in
    let pid =
      try Unix.fork () with e -> Unix.close r; Unix.close w; raise e
    in
    if pid = 0 then
      begin
        try
          ignore (Unix.setsid ());
          Unix.close r;
          let oc = Unix.out_channel_of_descr w in
          let send msg = output_value oc msg; flush oc in
          send (Inr (f (fun a -> send (Inl a))));
          Unix._exit 0
        with _ -> Unix._exit 1
      end;
    p.jobs <- p.jobs @ [(pid, Unix.in_channel_of_descr r)];
    Unix.close w
  in
  try List.iter start lst; p with e -> stop p; raise e

(* Waits until the next result arrives, every job has finished or [deadline]
   passes, and returns the result if any. *)
let rec receive p deadline =
  if p.jobs = [] then None else
    let remaining = Float.max 0. (deadline -. Unix.gettimeofday ()) in
    match Unix.select (List.map pipe_of p.jobs) [] [] remaining with
    | exception Unix.Unix_error (Unix.EINTR, _, _) -> receive p deadline
    | ([], _, _) -> None
    | (fd :: _, _, _) ->
       let (pid, ic) as job = List.find (fun job -> pipe_of job = fd) p.jobs in
       match input_value ic with
       | Inl pr -> p.progress_fn pr; receive p deadline
       | Inr value -> Some value
       | exception (End_of_file | Failure _) ->
          (* the job has exited, or was killed while writing *)
          p.jobs <- List.filter (fun job' -> job' != job) p.jobs;
          close_in_noerr ic;
          ignore (Unix.waitpid [] pid);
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
  let p = start ignore time lst in
  Fun.protect ~finally:(fun () -> stop p) (fun () -> next p)
