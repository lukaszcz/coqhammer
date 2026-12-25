exception HammerError of string
exception HammerFailure of string
exception HammerTacticError of string

(* Whether a handler may turn [e] into a default: whether it is no interrupt or
   timeout.  Unlike [CErrors.noncritical], this holds of a stack overflow or an
   anomaly, which should cost only the part of a problem that raises it. *)
let recoverable = function
  | Sys.Break | Control.Timeout -> false
  | _ -> not (Memprof_coq.is_interrupted ())

let catch_errors (f : unit -> 'a) (g : exn -> 'a) =
  try f () with e when recoverable e -> g e

let try_bind_fun (x : 'a) (f : 'a -> 'b) (g : Pp.t -> 'b) =
  try
    f x
  with e when recoverable e ->
    g (match e with
       | HammerError(msg) -> Pp.str @@ "Hammer error: " ^ msg
       | HammerFailure(msg) -> Pp.str @@ "Hammer failed: " ^ msg
       | HammerTacticError(msg) -> Pp.str msg
       | Failure s -> Pp.str @@ "CoqHammer bug: please report: " ^ s
       | CErrors.UserError p -> p
       | Stack_overflow -> Pp.str "Hammer failed: stack overflow"
       | e -> Pp.str @@ "CoqHammer bug: please report: " ^ Printexc.to_string e)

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
