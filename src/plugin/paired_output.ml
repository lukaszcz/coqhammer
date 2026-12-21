type file_id = int * int

type temporary = {
  path : string;
  id : file_id;
  channel : out_channel;
}

let id_of_stats stats = stats.Unix.st_dev, stats.Unix.st_ino

let file_id path =
  try Some (id_of_stats (Unix.lstat path)) with
  | Unix.Unix_error (Unix.ENOENT, _, _) -> None

let unlink_if_owned path ids =
  match file_id path with
  | Some id when List.mem id ids -> Unix.unlink path
  | _ -> ()

(* Cleanup runs with an exception already propagating, so one leftover that
   cannot be removed must neither replace that exception nor stop the removals
   that follow it. *)
let ignore_errors f = try f () with _ -> ()

let make_temporary target =
  let dir = Filename.dirname target in
  let path, channel =
    Filename.open_temp_file ~perms:0o666 ~temp_dir:dir
      ".coqhammer-pair-" ".tmp"
  in
  try
    let id = id_of_stats (Unix.fstat (Unix.descr_of_out_channel channel)) in
    { path; id; channel }
  with e ->
    close_out_noerr channel;
    (try Unix.unlink path with _ -> ());
    raise e

let ensure_absent path =
  match file_id path with
  | None -> ()
  | Some _ -> failwith ("paired output target appeared during publication: " ^ path)

let write ~commit_path ~write_commit ~companions =
  (* [Stdlib.] because Rocq's own [Option] shadows the standard one here. *)
  let targets =
    List.map
      (fun (path, write) -> (path, write, ref (Stdlib.Option.to_list (file_id path))))
      ((commit_path, write_commit) :: companions)
  in
  let temporaries = ref [] in
  let cleanup () =
    (* Close every channel before unlinking any of them, so no removal races a
       still-open handle on platforms that refuse one. *)
    List.iter (fun temporary -> close_out_noerr temporary.channel) !temporaries;
    List.iter
      (fun temporary ->
         ignore_errors (fun () -> unlink_if_owned temporary.path [temporary.id]))
      !temporaries;
    List.iter
      (fun (path, _, ids) -> ignore_errors (fun () -> unlink_if_owned path !ids))
      targets
  in
  try
    (* A retry must not leave an old set looking like the result of this run
       if creating or writing its replacement subsequently fails.  Should a
       removal raise, [cleanup] reattempts the others. *)
    List.iter (fun (path, _, ids) -> unlink_if_owned path !ids) targets;
    List.iter (fun (path, _, _) -> ensure_absent path) targets;
    let written =
      List.map
        (fun (path, write, ids) ->
           let temporary = make_temporary path in
           temporaries := temporary :: !temporaries;
           (path, write, ids, temporary))
        targets
    in
    List.iter
      (fun (_, write, _, temporary) ->
         write temporary.channel;
         close_out temporary.channel)
      written;
    (* The problem/commit file is the publication marker, so it is renamed
       last. The pre-rename absence checks avoid silently replacing a
       concurrently published file; gen-atp's per-goal paths exclude a
       same-target race between the checks and renames.  [written] keeps the
       order of [targets], whose head is the commit file, so reversing it
       renames the commit file last. *)
    List.iter
      (fun (path, _, ids, temporary) ->
         ensure_absent path;
         ids := temporary.id :: !ids;
         Unix.rename temporary.path path)
      (List.rev written)
  with e ->
    cleanup ();
    raise e
