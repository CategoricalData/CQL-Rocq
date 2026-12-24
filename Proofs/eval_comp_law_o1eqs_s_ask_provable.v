(* Piece eval-comp-law: proof of ecl_oe_ask_provable. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.rel_query
  Spec.eval_comp_law Spec.base_schema_check.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require Spec.sd_natural Spec.base_decide_sound
  Spec.base_saturate_correct.

Set Warnings "-register-all".

Theorem ecl_oe_ask_provable_proof : ecl_oe_ask_provable.
Proof.
  unfold ecl_oe_ask_provable.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q
    o o1 T2 A2 o12 Hctx en be l r' en1 Hbe Hsl Hsr Hask.
  cbv zeta.
  unfold ecl_pth_ctx in Hctx.
  destruct Hctx as (_ & _ & Hq1 & _).
  unfold ecl_query_ok in Hq1.
  destruct Hq1 as (_ & _ & _ & Hdr & _).
  pose proof (Hdr en) as Hright.
  unfold Spec.sd_natural.sdn_decider_right in Hright.
  unfold Spec.base_decide.ask in Hask.
  destruct (d_of1 en qfuel (inst_collage (qb_frozen (q_src Q1) be)))
    as [qq | why] eqn:Hb.
  - pose proof (Hright qfuel _ qq Hb) as Hans.
    unfold Spec.base_decide_sound.answers_right in Hans.
    assert (Hqok : Spec.base_decide_sound.question_ok
                     V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                     V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec
                     (Spec.base_saturate_correct.col_theory
                        (inst_collage (qb_frozen (q_src Q1) be)))
                     [] l r').
    { split.
      - intros x s Hin. inversion Hin.
      - exists (inr en1). split; assumption. }
    destruct (Hans [] l r' Hqok) as (Hp & _).
    exact (Hp Hask).
  - discriminate Hask.
Qed.

Print Assumptions ecl_oe_ask_provable_proof.
