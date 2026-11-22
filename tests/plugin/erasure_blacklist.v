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

Inductive blkt_three := BlktFirst | BlktHiddenMiddle | BlktLast.

Inductive blkt_codes : Set :=
| BlktCodeZero : blkt_codes
| BlktHiddenCode : blkt_codes
| BlktCodeData : forall n : nat, blkt_mark n -> blkt_codes
| BlktCodeImpossible : False -> blkt_codes
| BlktCodeFour : blkt_codes
| BlktCodeFive : blkt_codes
| BlktCodeSix : blkt_codes
| BlktCodeSeven : blkt_codes
| BlktCodeEight : blkt_codes
| BlktCodeNine : blkt_codes
| BlktCodeTen : blkt_codes.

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
Hammer_transl "blkt_three".

(* Hiding every constructor must not make this inhabited datatype empty. *)
Add Search Blacklist "BlktVisible".
Hammer_cleanup.
Hammer_transl "blkt_sample".
Remove Search Blacklist "BlktVisible".
Remove Search Blacklist "BlktHidden".

Hammer_cleanup.
Hammer_transl "blkt_mark".
Hammer_transl "blkt_three".

(* Both runs have enough visible constructors to use the compact encoding. *)
Hammer_transl "blkt_codes".
Hammer_dump_transl "blkt_codes" "constructor-codes.p".
Add Search Blacklist "BlktHiddenCode".
Set Hammer ClosureGuards.
Hammer_cleanup.
Hammer_transl "blkt_codes".
Unset Hammer ClosureGuards.
Remove Search Blacklist "BlktHiddenCode".
