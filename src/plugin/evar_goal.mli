(** Goals with existential variables, closed so that they can be translated. *)

open Names

(** The hypotheses, innermost first, that mention an existential variable or
    another such hypothesis. *)
val evar_hyps : Environ.env -> Evd.evar_map -> EConstr.named_context -> Id.Set.t

(** Those of [evar_hyps] that are linked to the conclusion: it mentions them, or
    they share an existential variable or a mention with it or with another
    linked one, the types of existential variables included. *)
val linked_hyps :
  Environ.env -> Evd.evar_map -> EConstr.named_context -> EConstr.t -> Id.Set.t

(** The other open goals that an instance chosen for a goal can spoil, since they
    mention one of its existential variables in their conclusion or in a
    hypothesis that they do not have in common, or one of another such goal.
    Only propositions count: an open goal such as [nat] is a value still to be
    given. *)
type siblings = {
  statements : EConstr.t list;
      (** in the context of the goal, closed over the hypotheses of the sibling
          that are not in [context] *)
  shared : Evar.Set.t; (** the existential variables of the goal that they mention *)
  context : Id.Set.t; (** the variables in the contexts of those of the goal *)
}

(** The siblings of a goal with the hypotheses [hyps] put in it and the given
    conclusion. *)
val siblings :
  Environ.env -> Evd.evar_map -> Evar.t -> EConstr.named_context -> EConstr.t -> siblings

(** Whether [solved], an extension of the evar map, gives a value to an existential
    variable other than the goal: a cheap test that is needed for [sets_shared]. *)
val sets_evar : Evd.evar_map -> Evd.evar_map -> Evar.t -> bool

(** Whether [solved], an extension of the evar map, gives a value to a shared
    existential variable, or to one in the value that it has already. *)
val sets_shared : Evd.evar_map -> Evd.evar_map -> siblings -> bool

(** [quantify env sigma hyps siblings concl] is the statement that [concl] holds
    under the hypotheses [hyps], innermost first, for some values of the
    existential variables in them, for which the [siblings] hold too:
    [T -> exists m : T, S m /\ (A m -> G m)] for a hypothesis [A ?m], the
    sibling [S ?m] and the goal [G ?m].  The premise [T] says that [?m] has a
    value, which must be given in the end anyway; it is there when [T] does not
    depend on another existential variable.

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
  Environ.env -> Evd.evar_map -> EConstr.named_context -> EConstr.t list -> EConstr.t ->
  EConstr.t

(** A new goal, the conjunction of the siblings and the goal with the conclusion
    [concl], without the hypotheses in the list.  The hypotheses that are not in
    the contexts of the existential variables are premises of the latter, since
    the siblings do not have them. *)
val joint_goal :
  Environ.env -> Evd.evar_map -> Id.t list -> siblings -> EConstr.t ->
  Evd.evar_map * Evar.t

(** [instantiate env sigma solved hyps concl] defines the existential variables
    in [hyps] and [concl] as they are in [solved], an extension of [sigma], and
    gives the tactics that do the same.  It leaves out a value with an existential
    variable that is new or has no name, which a tactic could not mention. *)
val instantiate :
  Environ.env -> Evd.evar_map -> Evd.evar_map -> EConstr.named_context -> EConstr.t ->
  Evd.evar_map * string list

(** Defines each existential variable [?f] applied to variables in the hypotheses
    or the conclusion, if it is not a predicate, as [fun x => ?g], and gives the
    tactics that do the same.  The reconstruction tactics do not unify [?f x] with
    a term.  This restricts nothing, since [?g] may depend on [x]. *)
val expand_applied_evars :
  Environ.env -> Evd.evar_map -> EConstr.named_context -> EConstr.t ->
  Evd.evar_map * string list

(** The hypotheses [ids], those that the given goals need, and all that these
    depend on.  An existential variable that is not a proof needs, of its
    context, only what is not a proof: the provers use the hypotheses that a
    proof in its value comes from.  One that is a proof needs its whole context,
    since it is a goal of its own. *)
val needed_hyps :
  Environ.env -> Evd.evar_map -> Id.Set.t -> EConstr.t list -> Id.Set.t
