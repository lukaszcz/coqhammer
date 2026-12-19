(* Parallel function invocation (for Unix) *)

type ('a, 'b) sum = Inl of 'a | Inr of 'b | Err of int

(* Jobs running in forked children, whose results the parent receives in
   arrival order. *)
type ('a, 'b) t = {
  progress_fn : 'a -> unit;
  piper : Unix.file_descr;
  inc : in_channel;
  deadline : float;
  (* An over-approximation: a child which reported failure or returned a
     result and exited remains here until [stop] unless its [Err] message
     was also received.  Callers must give explicit failure reports and
     results precedence over membership in this list. *)
  mutable subprocesses : (int * int) list;
}

(* Starts the jobs of [lst], each in a forked child, to run for at most
   [time] seconds.  The parent holds only the read end of the pipe, so the
   children it forks later cannot keep the jobs' channel open, and it reaps
   each job by its pid. *)
let start (progress_fn : 'a -> unit) time (lst : (('a -> unit) -> 'b) list) =
  let piper, pipew = Unix.pipe () in
  let start f =
    let pid = Unix.fork () in
    if pid = 0 then
      begin
        let oc = Unix.out_channel_of_descr pipew in
        try
          Unix.close piper;
          let progress_sub_fn a =
            output_value oc (Inl a); flush oc
          in
          let ret = f progress_sub_fn in
          output_value oc (Inr ret);
          flush oc;
          Unix._exit 0
        with _ ->
          try output_value oc (Err (Unix.getpid ())); flush oc; Unix._exit 0
          with _ -> Unix._exit 0
      end;
    pid
  in
  let deadline = Unix.gettimeofday () +. time in
  let subprocesses = List.mapi (fun pos f -> (start f, pos)) lst in
  Unix.close pipew;
  Unix.set_nonblock piper;
  { progress_fn; piper; inc = Unix.in_channel_of_descr piper; deadline;
    subprocesses }

(* Waits until the next result arrives, every job has finished or [deadline]
   passes, and returns the result if any. *)
let rec receive p deadline =
  if p.subprocesses = [] then None else
    match input_value p.inc with
    | Inl pr -> p.progress_fn pr; receive p deadline
    | Inr value -> Some value
    | Err pid ->
       p.subprocesses <-
         List.filter (fun (child_pid, _) -> child_pid <> pid) p.subprocesses;
       ignore (Unix.waitpid [] pid);
       receive p deadline
    | exception End_of_file -> None
    | exception (Sys_blocked_io | Unix.Unix_error _) ->
       let remaining = deadline -. Unix.gettimeofday () in
       if remaining > 0. then
         begin
           ignore (Unix.select [p.piper] [] [] remaining);
           receive p deadline
         end
       else
         None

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

(* The positions of the jobs not reported finished. *)
let unfinished p = List.map snd p.subprocesses

(* Stops the remaining jobs and reaps them. *)
let stop p =
  List.iter (fun (pid, _) -> try Unix.kill pid Sys.sigterm with _ -> ()) p.subprocesses;
  Unix.close p.piper;
  List.iter (fun (pid, _) -> try ignore (Unix.waitpid [] pid) with _ -> ()) p.subprocesses;
  List.iter (fun (pid, _) -> try Unix.kill pid Sys.sigkill with _ -> ()) p.subprocesses

(* Runs the jobs and returns the first result together with the positions of
   the jobs not reported finished. *)
let run_parallel progress_fn time lst =
  let p = start progress_fn time lst in
  Fun.protect ~finally:(fun () -> stop p)
    (fun () -> let ret = next p in (ret, unfinished p))
