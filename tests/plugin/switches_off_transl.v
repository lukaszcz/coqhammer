(* Translation-shape harness for Hammer InversionGuardOmission, Hammer
   MembershipBridge, Hammer AppliedTyping, Hammer MutualFixpoints, Hammer
   IndexTerms and Hammer InversionSimplification unset together.  The
   Makefile redirects this file's output to switches_off_transl.out;
   check-switches-off-transl.sh asserts on it.

   Three library declarations are printed by default and with the six
   switches unset: list, whose inversion axiom has the typing guard of its
   parameter with the switches unset; andb, whose type mentions bool as a
   term and has erasable content; and the constructor S.  The bundle of each
   declaration is printed after a line "switches_off: <part> <declaration>",
   which the checker splits the output at.  Hammer_transl keeps its caches
   across calls, so the flip of the options is followed by Hammer_cleanup.

   The part "pinned" is the translation of the declarations below with the
   six switches unset, after a Hammer_cleanup, which restarts the fresh
   identifiers; the checker compares it byte for byte with
   switches_off_transl.expected.  The type of the second argument of dec_all
   is guarded by the expansion of the guard at {P x} + {~ P x}, whose context
   has the binder of the type of P, and pick matches on a term of that type.
   The constructor of pkt has a bare index field, a field whose type depends
   on it and a payload, and rpt repeats its index: the fields that the index
   solves by default keep their witnesses and equations in their inverses. *)

From Hammer Require Import Hammer.

Parameter dec_all :
  forall P : nat -> Prop, (forall x, {P x} + {~ P x}) -> list nat -> bool.

Definition pick (P : nat -> Prop) (d : forall x, {P x} + {~ P x}) (n : nat) :=
  if d n then n else 0.

Parameter PB : nat -> Set.
Parameter PQ : forall n, PB n -> Prop.
Inductive pkt : nat -> Set :=
| pk : forall n (b : PB n), nat -> PQ n b -> pkt n.
Inductive rpt : nat -> nat -> Prop := rp : forall n, PB n -> rpt n n.

Goal True.
  idtac "switches_off: default list". Hammer_transl "list".
  idtac "switches_off: default andb". Hammer_transl "andb".
  idtac "switches_off: default S". Hammer_transl "S".
  exact I.
Qed.

Unset Hammer InversionGuardOmission.
Unset Hammer MembershipBridge.
Unset Hammer AppliedTyping.
Unset Hammer MutualFixpoints.
Unset Hammer IndexTerms.
Unset Hammer InversionSimplification.
Hammer_cleanup.
Goal True.
  idtac "switches_off: off list". Hammer_transl "list".
  idtac "switches_off: off andb". Hammer_transl "andb".
  idtac "switches_off: off S". Hammer_transl "S".
  exact I.
Qed.

Hammer_cleanup.
Goal True.
  idtac "switches_off: pinned dec_all". Hammer_transl "dec_all".
  idtac "switches_off: pinned pick". Hammer_transl "pick".
  idtac "switches_off: pinned pkt". Hammer_transl "pkt".
  idtac "switches_off: pinned rpt". Hammer_transl "rpt".
  exact I.
Qed.
