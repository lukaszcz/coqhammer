From Hammer Require Import Hammer.

Inductive blkt_box : Set :=
| BlktHidden : nat -> blkt_box
| BlktVisible : blkt_box.

Definition blkt_id (x : blkt_box) : blkt_box := x.

(* Drop the ConstructRef from the search results while the IndRef passes:
   Defhash then holds blkt_box's IndType (listing BlktHidden) without the
   constructor's entry.  The translation must go without it and not abort; the
   Makefile checks that the constructor is not in the problem. *)
Add Search Blacklist "BlktHidden".
Hammer_dump_transl "blkt_id" "erasure_blacklist.p".
Remove Search Blacklist "BlktHidden".
