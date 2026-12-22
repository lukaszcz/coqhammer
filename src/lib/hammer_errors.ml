exception HammerError of string
exception HammerFailure of string
exception HammerTacticError of string

let catch_errors (f : unit -> 'a) (g : exn -> 'a) =
  try
    f ()
  with
  | (Sys.Break | Control.Timeout) as e ->
     raise e
  | e ->
     g e

let try_bind_fun (x : 'a) (f : 'a -> 'b) (g : Pp.t -> 'b) =
  try
    f x
  with
  | HammerError(msg) ->
     g (Pp.str @@ "Hammer error: " ^ msg)
  | HammerFailure(msg) ->
     g (Pp.str @@ "Hammer failed: " ^ msg)
  | HammerTacticError(msg) ->
     g (Pp.str msg)
  | Failure s ->
     g (Pp.str @@ "CoqHammer bug: please report: " ^ s)
  | (Sys.Break | Control.Timeout) as e ->
     raise e
  | CErrors.UserError p ->
     g p
  | e ->
     g (Pp.str @@ "CoqHammer bug: please report: " ^ Printexc.to_string e)

let try_fun f g = try_bind_fun () f g

let try_tactic (f : unit -> unit Proofview.tactic) : unit Proofview.tactic =
  try_fun f (fun p -> Tacticals.tclZEROMSG p)

let try_goal_tactic f =
  Proofview.Goal.enter
    begin fun gl ->
      try_tactic (fun () -> f gl)
    end

let try_goal_tactic_nofail f =
  Proofview.Goal.enter
    begin fun gl ->
      try_fun (fun () -> f gl)
        (fun p -> Feedback.msg_notice p; Proofview.tclUNIT ())
    end
