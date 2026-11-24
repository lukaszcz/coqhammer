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
  (* A target and the ids it may be removed under: that of a stale file found
     now, then that of the temporary renamed onto it.  [Stdlib.] because
     Rocq's own [Option] shadows the standard one here. *)
  let target path = (path, ref (Stdlib.Option.to_list (file_id path))) in
  let commit_target = target commit_path in
  let companion_targets = List.map (fun (path, _) -> target path) companions in
  let targets = commit_target :: companion_targets in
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
      (fun (path, ids) -> ignore_errors (fun () -> unlink_if_owned path !ids))
      targets
  in
  let create (path, _) =
    let temporary = make_temporary path in
    temporaries := temporary :: !temporaries;
    temporary
  in
  let publish (path, ids) temporary =
    ensure_absent path;
    ids := temporary.id :: !ids;
    Unix.rename temporary.path path
  in
  try
    (* A retry must not leave an old output looking like the result of this
       run if creating or writing its replacement subsequently fails.  Should
       one removal raise, [cleanup] reattempts the others. *)
    List.iter (fun (path, ids) -> unlink_if_owned path !ids) targets;
    List.iter (fun (path, _) -> ensure_absent path) targets;
    let commit = create commit_target in
    let companion_files = List.map create companion_targets in
    let result = write_commit commit.channel in
    close_out commit.channel;
    List.iter2
      (fun (_, write_companion) temporary ->
         write_companion result temporary.channel;
         close_out temporary.channel)
      companions companion_files;
    (* The problem/commit file is the publication marker. The pre-rename
       absence checks avoid silently replacing a concurrently published file;
       gen-atp's per-goal paths exclude a same-target race between the checks
       and renames. *)
    List.iter2 publish companion_targets companion_files;
    publish commit_target commit
  with e ->
    cleanup ();
    raise e
