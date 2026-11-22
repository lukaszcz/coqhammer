From Hammer Require Import Hammer.

Inductive blkt_box : Set :=
| BlktHidden : nat -> blkt_box
| BlktVisible : blkt_box.

Definition blkt_id (x : blkt_box) : blkt_box := x.
Definition blkt_digit (x : blkt_box) : nat :=
  match x with BlktHidden n => n | BlktVisible => 0 end.
Definition blkt_prop (x : blkt_box) : Prop :=
  match x with BlktHidden _ => True | BlktVisible => False end.
Definition blkt_sample := BlktVisible.

Inductive blkt_mark : nat -> Prop :=
| BlktVisibleZero : blkt_mark 0
| BlktHiddenOne : blkt_mark 1.
Lemma blkt_one : blkt_mark 1. Proof. exact BlktHiddenOne. Qed.

(* Drop the ConstructRef from the search results while the IndRef passes:
   Defhash then holds blkt_box's IndType (listing BlktHidden) without the
   constructor's entry.  Translation must degrade (classify -> CRegular,
   injection/discrim/inversion skipped), not abort. *)
Add Search Blacklist "BlktHidden".
Hammer_transl "blkt_id".
Hammer_transl "blkt_box".
Hammer_transl "blkt_digit".
Hammer_transl "blkt_prop".
Hammer_transl "blkt_mark".
Hammer_transl "blkt_one".

(* Hiding every constructor must not make this inhabited datatype empty. *)
Add Search Blacklist "BlktVisible".
Hammer_cleanup.
Hammer_transl "blkt_sample".
Remove Search Blacklist "BlktVisible".
Remove Search Blacklist "BlktHidden".

Hammer_cleanup.
Hammer_transl "blkt_mark".
