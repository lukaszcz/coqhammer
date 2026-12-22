(* A declaration too deep for the stack does not cost the rest of the problem.
   The Makefile compiles this file with a small stack (which OCaml 4 ignores)
   and checks that the problem has the other premises. *)

From Hammer Require Import Hammer.
Require Import deep_lib.

Goal P 3 -> Q 3.
Proof. intro h. hammer_dump "deep_premise.p". Abort.
