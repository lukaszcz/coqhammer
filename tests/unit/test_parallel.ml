let start progress time jobs =
  let p = Parallel.create progress time in
  Parallel.start p jobs;
  p

let read_all p =
  let rec go acc =
    match Parallel.next p with
    | Some value -> go (value :: acc)
    | None -> List.sort compare acc
  in
  go []

(* Results longer than a pipe holds, written while the parent does not read *)
let test_long_results () =
  let result i = (i, String.make 100_000 'x') in
  let positions = List.init 8 Fun.id in
  let p = start ignore 30. (List.map (fun i _ -> result i) positions) in
  Unix.sleepf 0.2;
  let results = read_all p in
  Parallel.stop p;
  assert (results = List.map result positions)

(* A job without a result does not keep the parent waiting *)
let test_failed_jobs () =
  let failed = ref [] in
  let jobs =
    [(fun report -> report 0; Unix._exit 1); (fun _ -> failwith "job"); (fun _ -> 2)]
  in
  let p = start (fun i -> failed := i :: !failed) 30. jobs in
  assert (read_all p = [2]);
  Parallel.stop p;
  assert (!failed = [0])

(* [stop] also stops the command a job runs, which holds the pipe open *)
let test_stop_command () =
  let (r, w) = Unix.pipe () in
  let job _ = Unix.dup2 w Unix.stdout; Sys.command "echo; sleep 30" in
  let p = start ignore 30. [job] in
  Unix.close w;
  let ic = Unix.in_channel_of_descr r in
  assert (input_line ic = "");
  Parallel.stop p;
  assert (Unix.select [r] [] [] 10. <> ([], [], []));
  assert (match input_char ic with _ -> false | exception End_of_file -> true)

(* [stop] does not wait for a job because this process ignores its signal *)
let test_stop_ignored_signal () =
  let previous = Sys.signal Sys.sigterm Sys.Signal_ignore in
  let time = Unix.gettimeofday () in
  let p = start ignore 30. [fun _ -> Unix.sleep 30] in
  Unix.sleepf 0.2;
  Parallel.stop p;
  Sys.set_signal Sys.sigterm previous;
  assert (Unix.gettimeofday () -. time < 10.)

(* An interrupt sent only to this process stops the command of [command], which
   holds the pipe open *)
let test_command () =
  assert (Parallel.command "exit 3" = 3);
  let (r, w) = Unix.pipe () in
  Sys.catch_break true;
  let interrupt = "kill -INT " ^ string_of_int (Unix.getpid ()) in
  let fd : int = Obj.magic w in
  let cmd = interrupt ^ "; sleep 30 >&" ^ string_of_int fd in
  assert (match Parallel.command cmd with _ -> false | exception Sys.Break -> true);
  Sys.catch_break false;
  Unix.close w;
  assert (Unix.select [r] [] [] 10. <> ([], [], []))

(* An interrupt that arrives while [run_parallel] stops the other jobs is
   raised as itself.  The job stopped sends it. *)
let test_interrupted_stop () =
  let parent = Unix.getpid () in
  let interrupt _ = Unix.kill parent Sys.sigint; Unix._exit 1 in
  let (r, w) = Unix.pipe () in
  let stopped _ =
    Sys.set_signal Sys.sigterm (Sys.Signal_handle interrupt);
    assert (Unix.write_substring w "r" 0 1 = 1);
    Unix.sleep 30
  in
  let first _ = ignore (Unix.read r (Bytes.create 1) 0 1) in
  Sys.catch_break true;
  assert (match Parallel.run_parallel 30. [stopped; first] with
          | _ -> false
          | exception Sys.Break -> true);
  Sys.catch_break false

let () =
  test_long_results ();
  test_failed_jobs ();
  test_stop_command ();
  test_stop_ignored_signal ();
  test_command ();
  test_interrupted_stop ()
