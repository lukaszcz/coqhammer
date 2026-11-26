(* Translation-shape harness for Hammer InversionGuardOmission, Hammer
   MembershipBridge and Hammer AppliedTyping unset together.  The Makefile
   redirects this file's output to switches_off_transl.out;
   check-switches-off-transl.sh asserts on it.

   Three library declarations are printed by default and with the three
   switches unset: list, whose inversion axiom has the typing guard of its
   parameter with the switches unset; andb, whose type mentions bool as a
   term and has erasable content; and the constructor S.  The bundle of each
   declaration is printed after a line "switches_off: <part> <declaration>",
   which the checker splits the output at.  Hammer_transl keeps its caches
   across calls, so the flip of the options is followed by Hammer_cleanup. *)

From Hammer Require Import Hammer.

Goal True.
  idtac "switches_off: default list". Hammer_transl "list".
  idtac "switches_off: default andb". Hammer_transl "andb".
  idtac "switches_off: default S". Hammer_transl "S".
  exact I.
Qed.

Unset Hammer InversionGuardOmission.
Unset Hammer MembershipBridge.
Unset Hammer AppliedTyping.
Hammer_cleanup.
Goal True.
  idtac "switches_off: off list". Hammer_transl "list".
  idtac "switches_off: off andb". Hammer_transl "andb".
  idtac "switches_off: off S". Hammer_transl "S".
  exact I.
Qed.
