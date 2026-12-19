(* Parallel invocation of tactics *)

(* Runs the tactics of [lst0] in forked workers, for at most [time] seconds
   unless [time] is 0, and continues with the first one that succeeds.  Each
   worker holds the only write end of a pipe of its own, so the parent sleeps
   in [Unix.select] until a worker exits and closes it, and then reaps that
   worker by its pid: [Unix.wait] would also reap the process's other
   children, such as prover jobs still running while their proof is
   reconstructed.  A process the worker forked may keep the pipe open after
   the worker exits, so every second without an end of file the workers are
   also polled. *)
let partac time lst0 cont =
  let rec pom i lst workers =
    match lst with
    | [] ->
       let clean running =
         List.iter
           (fun (_, pid, fd) ->
              Unix.close fd;
              try Unix.kill pid Sys.sigterm with _ -> ())
           running;
         List.iter
           (fun (_, pid, _) -> try ignore (Unix.waitpid [] pid) with _ -> ())
           running
       in
       let deadline = Unix.gettimeofday () +. float_of_int time in
       let exited (_, pid, _) =
         match Unix.waitpid [Unix.WNOHANG] pid with
         | (0, _) -> None
         | (_, status) -> Some (pid, status)
       in
       let rec wait running =
         let remaining = deadline -. Unix.gettimeofday () in
         if running = [] || (time > 0 && remaining <= 0.) then
           begin
             clean running;
             cont (-1) (Proofview.tclZERO Logic_monad.Tac_Timeout)
           end
         else
           let finished =
             match
               Unix.select (List.map (fun (_, _, fd) -> fd) running) [] []
                 (if time > 0 then Float.min remaining 1. else 1.)
             with
             | (fd :: _, _, _) ->
                let (_, pid, _) =
                  List.find (fun (_, _, fd') -> fd' = fd) running
                in
                Some (Unix.waitpid [] pid)
             | ([], _, _) -> List.find_map exited running
             | exception Unix.Unix_error (Unix.EINTR, _, _) -> None
           in
           match finished with
           | None -> wait running
           | Some (pid, status) ->
              let (ended, rest) =
                List.partition (fun (_, pid', _) -> pid' = pid) running
              in
              List.iter (fun (_, _, fd) -> Unix.close fd) ended;
              match ended, status with
              | [(i, _, _)], Unix.WEXITED 0 ->
                 clean rest;
                 cont i (List.nth lst0 i)
              | _ -> wait rest
       in
       wait workers
    | tac :: t ->
       let (r, w) = Unix.pipe ~cloexec:true () in
       let pid = Unix.fork () in
       if pid = 0 then
         begin (* a worker *)
           Proofview.tclOR
             (Proofview.tclBIND tac (fun _ -> Unix._exit 0))
             (fun _ -> Unix._exit 1)
         end
       else
         begin
           Unix.close w;
           pom (i + 1) t ((i, pid, r) :: workers)
         end
  in
  pom 0 lst0 []
