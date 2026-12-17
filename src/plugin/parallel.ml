(* Parallel function invocation (for Unix) *)

type ('a, 'b) sum = Inl of 'a | Inr of 'b | Err of int

(* Runs the jobs of [lst] in parallel, each in a forked child, for at most
   [time] seconds, and returns the results received, in arrival order,
   together with the positions of the jobs not reported finished.  When the
   first result arrives after [t] seconds, the results arriving within
   [window t] seconds more are collected too, within [time]; the remaining
   jobs are then stopped. *)
let gather_parallel window (progress_fn : 'a -> unit) time
    (lst : (('a -> unit) -> 'b) list) =
  let piper, pipew = Unix.pipe () in
  let start f =
    let pid = Unix.fork () in
    let oc = Unix.out_channel_of_descr pipew in
    if pid = 0 then
      begin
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
  let start_time = Unix.gettimeofday () in
  let subprocesses = ref (List.mapi (fun pos f -> (start f, pos)) lst) in
  let clean () =
    List.iter (fun (pid, _) -> try Unix.kill pid Sys.sigterm with _ -> ()) !subprocesses;
    Unix.close piper;
    List.iter (fun (pid, _) -> try ignore (Unix.waitpid [] pid) with _ -> ()) !subprocesses;
    List.iter (fun (pid, _) -> try Unix.kill pid Sys.sigkill with _ -> ()) !subprocesses;
  in
  (* This is an over-approximation: a child which reported failure or
     returned a result and exited remains here until [clean] unless its [Err]
     message was also received.  Callers must give explicit failure reports
     and results precedence over membership in this list. *)
  let unfinished () = List.map snd !subprocesses in
  try
    Unix.close pipew;
    Unix.set_nonblock piper;
    let inc = Unix.in_channel_of_descr piper in
    let remove pid =
      subprocesses := List.filter (fun (child_pid, _) -> child_pid <> pid) !subprocesses;
      ignore (Unix.waitpid [] pid)
    in
    let deadline = ref (start_time +. time) in
    let results = ref [] in
    let rec collect () =
      if !subprocesses <> [] then
        match input_value inc with
        | Inl pr -> progress_fn pr; collect ()
        | Inr value ->
           if !results = [] then
             begin
               let now = Unix.gettimeofday () in
               deadline := Float.min !deadline (now +. window (now -. start_time))
             end;
           results := value :: !results;
           collect ()
        | Err pid -> remove pid; collect ()
        | exception (Sys_blocked_io | Unix.Unix_error _) ->
           let remaining = !deadline -. Unix.gettimeofday () in
           if remaining > 0. then
             begin
               ignore (Unix.select [piper] [] [] remaining);
               collect ()
             end
    in
    (try collect () with End_of_file -> ());
    let unfinished = unfinished () in
    clean ();
    (List.rev !results, unfinished)
  with e ->
    clean (); raise e

(* Returns the first result only. *)
let run_parallel progress_fn time lst =
  match gather_parallel (fun _ -> 0.) progress_fn time lst with
  | (x :: _, unfinished) -> (Some x, unfinished)
  | ([], unfinished) -> (None, unfinished)
