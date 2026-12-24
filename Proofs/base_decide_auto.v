(* Proofs for piece base-decide-auto. Statements: Spec/base_decide_auto.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Proved here: auto_choose_spec, auto_decider_builds_chosen,
   auto_refuses_iff, and auto_decider_right (which uses
   monoidal_decider_right_proof of Proofs/base_decide_monoidal.v). *)

From Stdlib Require Import List String Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_monoidal.
From CqlCoq Require Import Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_auto.
From CqlCoq Require Import Proofs.base_decide_sound.
From CqlCoq Require Import Proofs.base_decide_free.
From CqlCoq Require Import Proofs.base_decide_cong.
From CqlCoq Require Import Proofs.base_decide_monoidal.

(* An empty list of equations is ground (the test on the equations is
   vacuous). *)
Lemma auto_cong_ground_of_nil :
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    kb_eqs th = [] -> cong_ground th = true.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj th H.
  unfold cong_ground. rewrite H. reflexivity.
Qed.

(* Closes one case of the four-way choice: either the goal holds by
   computation, or a hypothesis is contradictory (distinct constructors,
   or a list that is not empty, or a `x <> x` hypothesis). *)
Ltac auto_close_case :=
  first [ reflexivity
        | congruence
        | discriminate
        | (exfalso; congruence)
        | (exfalso; match goal with H : _ <> _ |- _ => apply H; reflexivity end)
        | (exfalso; match goal with H : ?x <> ?x |- _ => exact (H eq_refl) end)
        | (exfalso; match goal with
             | He : kb_eqs ?t = [] |- _ =>
                 pose proof (auto_cong_ground_of_nil _ _ _ _ _ _ _ _ _ _ He) as Hc;
                 congruence
             end) ].

Lemma auto_choose_spec_proof : auto_choose_spec.
Proof.
  unfold auto_choose_spec.
  intros V Ty En Sym Fk Att Gen Sk Obj th.
  unfold auto_choose.
  destruct (cong_ground th) eqn:Hg;
  destruct (mn_theory_monoidal th) eqn:Hm;
  destruct (kb_eqs th) as [| e es] eqn:He;
  cbn.
  all: repeat split.
  all: intros.
  all: repeat match goal with H : _ /\ _ |- _ => destruct H end.
  all: auto_close_case.
Qed.

Lemma auto_decider_builds_chosen_proof : auto_decider_builds_chosen.
Proof.
  unfold auto_decider_builds_chosen.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th.
  split.
  - intros ch Hch.
    unfold auto_decider. cbn beta. rewrite Hch. reflexivity.
  - intros Hn.
    unfold auto_decider. cbn beta. rewrite Hn. reflexivity.
Qed.

Lemma auto_refuses_iff_proof : auto_refuses_iff.
Proof.
  unfold auto_refuses_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th.
  pose proof (free_refuses_iff_eqs_proof V Ty En Sym Fk Att Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec fuel th) as HF.
  pose proof (cong_refuses_iff_proof V Ty En Sym Fk Att Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec fuel th) as HC.
  pose proof (monoidal_refuses_iff_proof V Ty En Sym Fk Att Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec fuel th) as HM.
  pose proof (auto_choose_spec_proof V Ty En Sym Fk Att Gen Sk Obj th)
    as [Hfree [Hcong [Hmon Hnone]]].
  unfold auto_decider.
  cbn beta.
  destruct (auto_choose th) as [ch |] eqn:Hch.
  - destruct ch.
    + (* free: no equations *)
      cbn [auto_chosen_decider].
      rewrite HF.
      assert (Hnil : kb_eqs th = []) by (apply Hfree; reflexivity).
      rewrite Hnil.
      rewrite (auto_cong_ground_of_nil V Ty En Sym Fk Att Gen Sk Obj th Hnil).
      split.
      * intros H. exfalso. apply H. reflexivity.
      * intros [[H _] | [H _]].
        -- exfalso. apply H. reflexivity.
        -- discriminate.
    + (* congruence: ground, equations nonempty *)
      cbn [auto_chosen_decider].
      rewrite HC.
      destruct (proj1 Hcong eq_refl) as [Hne Hgt].
      rewrite Hgt.
      split.
      * intros [H | H].
        -- left. split; assumption.
        -- discriminate.
      * intros [[_ H] | [H _]].
        -- left. exact H.
        -- discriminate.
    + (* monoidal: not ground, monoidal test accepts *)
      cbn [auto_chosen_decider].
      rewrite HM.
      destruct (proj1 Hmon eq_refl) as [Hgf Hmt].
      rewrite Hmt.
      assert (Hne : kb_eqs th <> []).
      { intro He. rewrite (auto_cong_ground_of_nil V Ty En Sym Fk Att Gen Sk Obj th He)
          in Hgf. discriminate. }
      split.
      * intros [H | H].
        -- left. split; assumption.
        -- discriminate.
      * intros [[_ H] | [_ H]].
        -- left. exact H.
        -- discriminate.
  - (* no choice: refused with CQL's message *)
    destruct (proj1 Hnone eq_refl) as [Hgf Hmf].
    rewrite Hmf.
    split.
    + intros _. right. split; first [ assumption | reflexivity ].
    + intros _. exists (dr_cannot auto_refusal_msg). reflexivity.
Qed.

Lemma auto_decider_right_proof : auto_decider_right.
Proof.
  unfold auto_decider_right, decider_right.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th q Hb.
  unfold auto_decider in Hb. cbn beta in Hb.
  destruct (auto_choose th) as [ch |] eqn:Hch; [|discriminate Hb].
  destruct ch; cbn [auto_chosen_decider] in Hb.
  - exact (free_decider_right_proof V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
             Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
             Obj_eq_dec En_eq_dec fuel th q Hb).
  - exact (cong_decider_right_proof V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
             Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
             Obj_eq_dec En_eq_dec fuel th q Hb).
  - exact (monoidal_decider_right_proof V Ty En Sym Fk Att Gen Sk Obj V_eq_dec
             Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
             Obj_eq_dec En_eq_dec fuel th q Hb).
Qed.

