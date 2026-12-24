(* Proofs for piece base-typeside-ext. Statements: Spec/base_typeside_ext.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Every proof is complete and closed under the global context. *)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_typeside_ext.

Lemma val_eqb_distinct_proof : val_eqb_distinct.
Proof.
  unfold val_eqb_distinct.
  intros Ty vs a b. split.
  - intros Hne. destruct (val_eqb vs a b) eqn:E; [| reflexivity].
    pose proof (val_eqb_spec vs a b) as R. rewrite E in R.
    inversion R as [H | H].
    exfalso. exact (Hne H).
  - destruct (val_eqb vs a a) eqn:E; [reflexivity |].
    pose proof (val_eqb_spec vs a a) as R. rewrite E in R.
    inversion R as [H | H].
    exfalso. exact (H eq_refl).
Qed.

Lemma val_term_eqb_iff_proof : val_term_eqb_iff.
Proof.
  unfold val_term_eqb_iff.
  intros V Ty Sym Fk Att Gen Sk vs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec Gen_eq_dec Sk_eq_dec o p ty ty'.
  cbn [term_eqb].
  destruct (Ty_eq_dec ty ty') as [Hty | Hty];
    destruct (val_eq_dec vs o p) as [Ho | Ho].
  - subst. split.
    + intros _. split; reflexivity.
    + intros _. reflexivity.
  - split; [intros H; discriminate H | intros [H1 _]; exfalso; exact (Ho H1)].
  - split; [intros H; discriminate H | intros [_ H2]; exfalso; exact (Hty H2)].
  - split; [intros H; discriminate H | intros [_ H2]; exfalso; exact (Hty H2)].
Qed.

Lemma vs_none_enum_ok_proof : vs_none_enum_ok.
Proof.
  unfold vs_none_enum_ok, val_enum_ok.
  intros Ty ty l H.
  simpl in H.
  injection H as <-.
  intros v.
  destruct v.
Qed.
