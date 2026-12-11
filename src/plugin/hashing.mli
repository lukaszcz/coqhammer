open Coqterms

type namesubst = (string (* new name *) * string (* old name *)) list

(* takes a context and term and returns them in canonical form, along
   with a list of free variable substitutions made. *)
val canonical : coqcontext -> coqterm -> coqcontext * coqterm * namesubst

(* [match_instance cctx_s ctm_s cctx_i ctm_i] treats the canonical variables
   bound by [cctx_s] as pattern variables and returns their images, in the
   canonical order [v_CANONICAL_0 .. v_CANONICAL_(k-1)] with
   [k = List.length cctx_s], such that substituting them into [ctm_s] yields
   [ctm_i] syntactically.  The match is capture-free: every image is
   well-scoped in [cctx_i], which is enforced rather than assumed -- a match
   whose images would not be is reported as no match, so a caller may close the
   link equation over [cctx_i] without checking.  A schema term which is a bare
   pattern variable is rejected. *)
val match_instance : coqcontext -> coqterm -> coqcontext -> coqterm ->
  coqterm list option

(* A link between a newly minted lift and an already registered one.  With
   [ll_new_is_schema = false] the partner is the schema: [ll_subst] has length
   [List.length ll_ctx] and its terms live in the new canonical context, so the
   caller may emit, closed over the new context's variables,
   [new_symbol(new_vars) = ll_name(ll_subst)].  With [ll_new_is_schema = true]
   the new lift is the schema: [ll_subst] has the length of the new context and
   its terms live in [ll_ctx], so the caller may emit, closed over [ll_ctx]'s
   variables, [ll_name(vars of ll_ctx) = new_symbol(ll_subst)].

   [ll_tm] is the partner's canonical term.  Matching is syntactic on unerased
   [coqterm]s while the translated arity of a lift depends on which of its
   binders erase, so the caller must compare the two terms' binder erasure
   before emitting anything -- see [add_link_axiom]. *)
type lift_link = {
  ll_name : string;
  ll_ctx : coqcontext;
  ll_tm : coqterm;
  ll_new_is_schema : bool;
  ll_subst : coqterm list;
}

(* [register_lift kind symbol cctx ctm] records a minted lift.  Lifts
   registered under different kinds ("type", "lam", "case", "fix") are never
   linked. *)
val register_lift : string -> string -> coqcontext -> coqterm -> unit

(* [find_lift_link kind cctx ctm] looks for a registered lift of the same kind
   related to [(cctx, ctm)] by instantiation, preferring the direction in which
   the partner is the more general term.  At most one link is returned. *)
val find_lift_link : string -> coqcontext -> coqterm -> lift_link option

(* [without_registrations make] is [make ()] with the lifts it registers
   unregistered when it returns or raises: those of a translation whose
   axioms are dropped, which no later lift may be linked to, since the link
   equation would name a symbol whose definition the problem does not
   state.  The entries it adds to a table stay: a later translation of one
   of its terms is served its lift, and no later lift is linked to that
   lift. *)
val without_registrations : (unit -> 'a) -> 'a

(* [tentative_lifts make] is [make ()] with the lifts it registers kept
   registered and the entries it adds to a table ([find_or_insert_key],
   [insert_key], [bind_tentatively]) kept, and the function that retracts
   both: it unregisters the lifts and gives every entry it bound the
   binding it had before, the latest first.  The caller keeps them where it
   keeps the translation, and calls the function where it drops the
   translation's axioms, so that the dropped translation leaves neither a
   lift that a later lift may be linked to nor an entry that a later
   translation may deliver: a later translation of one of its terms mints
   the lifts again, as if the dropped translation had not been made.  Where
   [make] raises, both are retracted before the exception is passed on.
   Within an enclosing [tentative_lifts], the lifts and the entries kept
   are the enclosing scope's too, which retracts them where it drops its
   own, and within an enclosing [without_registrations] the lifts are;
   retracting twice is retracting once.

   The retraction assumes that no key the scope bound is bound again
   outside the scope between the return of [make] and the retraction,
   except within scopes retracted before it: the binding it gives back is
   the one the key had before the scope, and a binding made in that
   interval would be lost. *)
val tentative_lifts : (unit -> 'a) -> 'a * (unit -> unit)

(* [bind_tentatively table key value] binds [key] to [value] in [table], in
   place of the binding it has; within [tentative_lifts], the retraction of
   the scope gives [key] that binding back, or removes it where it had
   none. *)
val bind_tentatively : ('k, 'v) Hashtbl.t -> 'k -> 'v -> unit

(* empties every registry; does not touch the counters *)
val clear_lifts : unit -> unit

type lift_counters = {
  lc_registered : int;      (* register_lift calls *)
  lc_queried : int;         (* find_lift_link calls *)
  lc_linked_fwd : int;      (* links found with the partner as schema *)
  lc_linked_rev : int;      (* links found with the new lift as schema *)
  lc_attempts : int;        (* candidate match attempts *)
  lc_filtered : int;        (* examined entries rejected by the constant/size pre-filters *)
  lc_truncated : int;       (* find_lift_link calls that stopped at a cap,
                               leaving entries unexamined *)
  lc_noconst_dropped : int; (* entries dropped from the capped constant-free list *)
}

val counters : string -> lift_counters
val all_counters : unit -> (string * lift_counters) list
val reset_counters : unit -> unit

type 'a lift_fun = (coqterm -> coqterm) -> ('a -> 'a)

(* a hash table for coqterms which hashes up to alpha-equivalence; 'a
   = f coqterm for some functor f; the second element of the pair is
   the functor lifting function (fmap) *)
type 'a coqterms_hash

(* A checked, alpha-canonical hash key.  [canonical_key ctx tm] rejects every
   free variable of [tm] which is not bound by [ctx] before canonicalization;
   all direct cache lookup goes through this abstract type. *)
type canonical_key
val canonical_key : coqcontext -> coqterm -> canonical_key
(* Wraps a pair already produced by [canonical_key]/[canonical] without
   canonicalizing it a second time, but still enforces the escaped-variable
   invariant before it can be used for a direct hit. *)
val canonical_pair_key : coqcontext -> coqterm -> canonical_key
val key_context : canonical_key -> coqcontext
val key_term : canonical_key -> coqterm

(* [compact] is applied once before a newly created value enters the table.
   It may replace an extensionally equal but expensive representation (such as
   a composed difference list) by a bounded reusable one. *)
val create : ?compact:('a -> 'a) -> 'a lift_fun -> 'a coqterms_hash
(* clears the table and, with it, the lift registry *)
val clear : 'a coqterms_hash -> unit
(* find_or_insert h ctx tm mk *)
val find_or_insert : 'a coqterms_hash -> coqcontext -> coqterm ->
  (coqcontext -> coqterm -> 'a) (* function creating new value, called if tm not found *) ->
  'a
(* [find_or_insert_keyed key ...] additionally separates otherwise
   alpha-equivalent entries by an occurrence-identity key. *)
val find_or_insert_keyed : string -> 'a coqterms_hash -> coqcontext -> coqterm ->
  (coqcontext -> coqterm -> 'a) ->
  'a

(* Operations for callers which need to inspect a key before deciding whether
   to insert.  [find_key] returns the canonical cached value; [lift_key] renames
   such a value back to the key's original context; and [find_or_insert_key]
   avoids canonicalizing the same checked key again on fallback. *)
val find_key : string -> 'a coqterms_hash -> canonical_key -> 'a option
val lift_key : 'a coqterms_hash -> canonical_key -> 'a -> 'a
val find_or_insert_key : string -> 'a coqterms_hash -> canonical_key ->
  (coqcontext -> coqterm -> 'a) -> 'a
(* [insert_key name tbl key value] stores [value] under [key]'s canonical
   triple, applying the table's [compact] exactly as [find_or_insert_key]
   does.  For callers which obtained a value outside the table (by replaying
   and extending another entry) and want later occurrences of the same term to
   be exact hits.  [value] must already be expressed in the key's canonical
   frame -- that is, built over [key_context key] -- and must NOT have been
   [lift_key]-renamed back to any occurrence's context. *)
val insert_key : string -> 'a coqterms_hash -> canonical_key -> 'a -> unit
