(* Parallel invocation of tactics *)

(* Runs the tactics of [lst0] in forked workers, for at most [time] seconds
   unless [time] is 0, and continues with the first one that succeeds.  The
   workers are polled by pid rather than with [Unix.wait], which would also
   reap the process's other children, such as prover jobs still running while
   their proof is reconstructed. *)
let partac time lst0 cont =
  let rec pom lst pids =
    match lst with
    | [] ->
       let clean running =
         List.iter (fun i -> try Unix.kill i Sys.sigterm with _ -> ()) running;
         List.iter (fun i -> try ignore (Unix.waitpid [] i) with _ -> ()) running
       in
       let n = List.length lst0 in
       let deadline = Unix.gettimeofday () +. float_of_int time in
       let exited pid =
         match Unix.waitpid [Unix.WNOHANG] pid with
         | (0, _) -> None
         | r -> Some r
       in
       let rec wait running =
         if running = [] || (time > 0 && Unix.gettimeofday () >= deadline) then
           begin
             clean running;
             cont (-1) (Proofview.tclZERO Logic_monad.Tac_Timeout)
           end
         else
           match List.find_map exited running with
           | Some (pid, Unix.WEXITED 0) ->
              clean (List.filter (fun i -> i <> pid) running);
              let i = n - Hhlib.index pid pids - 1 in
              cont i (List.nth lst0 i)
           | Some (pid, _) ->
              wait (List.filter (fun i -> i <> pid) running)
           | None ->
              Unix.sleepf 0.001;
              wait running
       in
       wait pids
    | tac :: t ->
       let pid = Unix.fork () in
       if pid = 0 then
         begin (* a worker *)
           Proofview.tclOR
             (Proofview.tclBIND tac (fun _ -> Unix._exit 0))
             (fun _ -> Unix._exit 1)
         end
       else
         pom t (pid :: pids)
  in
  pom lst0 []
