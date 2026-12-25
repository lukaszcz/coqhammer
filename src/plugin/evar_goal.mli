(** Goals with existential variables, closed so that they can be translated. *)

open Names

(** The hypotheses, innermost first, that mention an existential variable or
    another such hypothesis. *)
val evar_hyps : Environ.env -> Evd.evar_map -> EConstr.named_context -> Id.Set.t

(** [quantify env sigma hyps concl] is the statement that [concl] holds under
    the hypotheses [hyps], innermost first, for some values of the existential
    variables in them: [T -> exists m : T, A m -> G m] for a hypothesis [A ?m]
    and the goal [G ?m].  The premise [T] says that [?m] has a value, which must
    be given in the end anyway; it is there when [T] does not depend on another
    existential variable.

    An existential variable [?m] is a term over the variables of its context,
    and each of its occurrences gives values to them.  It is quantified inside
    the variables that these values mention, as [forall y, exists m, Q y m] for
    [forall y, Q y ?m@{x:=y}].  A variable that has different values, or one
    that a binder inside the goal binds, becomes an argument: [exists m, Q (m 0)
    (m 1)] for [Q ?m@{x:=0} ?m@{x:=1}].

    The statement is an approximation.  It holds in cases where the goal has no
    proof: [?m] may depend on a hypothesis that is not in its context, and some
    value of it may refute [A ?m].  And it may be unprovable for the provers
    where the goal has a proof: they find an [m] that takes arguments only among
    the functions that the problem has and the constant ones, whose existence is
    a premise if the arguments come from the context, so not one that needs
    another definition. *)
val quantify :
  Environ.env -> Evd.evar_map -> EConstr.named_context -> EConstr.t -> EConstr.t

(** Defines each existential variable [?f] applied to variables in the hypotheses
    or the conclusion, if it is not a predicate, as [fun x => ?g], and gives the
    tactics that do the same.  The reconstruction tactics do not unify [?f x] with
    a term.  This restricts nothing, since [?g] may depend on [x]. *)
val expand_applied_evars :
  Environ.env -> Evd.evar_map -> EConstr.named_context -> EConstr.t ->
  Evd.evar_map * string list

(** The hypotheses [ids], those that the conclusion needs, and all that these
    depend on.  An existential variable that is not a proof needs, of its
    context, only what is not a proof: the provers use the hypotheses that a
    proof in its value comes from.  One that is a proof needs its whole context,
    since it is a goal of its own. *)
val needed_hyps :
  Environ.env -> Evd.evar_map -> Id.Set.t -> EConstr.t -> Id.Set.t
