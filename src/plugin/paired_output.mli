(* Publish a commit file and its companions as one logical output set.
   All writers receive unique temporary files in their targets' directories.
   The companions are renamed first and the commit file last, so
   consumers may treat the commit file's appearance as indicating a complete
   set.

   Targets are assumed to have one writer, as gen-atp guarantees by assigning
   each goal and predictor/budget configuration its own paths. Identity checks
   prevent cleanup from removing a target replaced by a different writer. *)
val write :
  commit_path:string ->
  write_commit:(out_channel -> unit) ->
  companions:(string (* path *) * (out_channel -> unit)) list ->
  unit
