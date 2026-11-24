(* Publish a commit file and its companions as one logical output.
   Every writer receives a unique temporary file in its target's directory.
   The commit file is written first, and what its writer returns is passed to
   every companion's writer, which runs after it in list order.  The
   companions are renamed first, in list order, and the commit file last, so
   consumers may treat the commit file's appearance as indicating a complete
   output.  When a step fails, the files found at the targets at the start
   and every file this call created are removed.

   Targets are assumed to have one writer, as gen-atp guarantees by assigning
   each goal and predictor/budget configuration its own paths. Identity checks
   prevent cleanup from removing a target replaced by a different writer. *)
val write :
  commit_path:string ->
  write_commit:(out_channel -> 'a) ->
  companions:(string (* path *) * ('a -> out_channel -> unit)) list ->
  unit
