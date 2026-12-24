(* Piece eval-comp-law: proof of ecl_oe_teq. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.rel_query
  Spec.eval_comp_law Spec.base_schema_check.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require Proofs.eval_query_check Proofs.base_term_type
  Spec.eval_query_check Spec.base_term_type.

Set Warnings "-register-all".

Theorem ecl_oe_teq_proof : ecl_oe_teq.
Proof.
  unfold ecl_oe_teq.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q
    o o1 T2 A2 o12 Hctx eq b Heq Hsort.
  destruct Hctx as (_ & _ & Hok1 & _).
  pose proof Hok1 as (_ & _ & _ & _ & Hchk & _).
  destruct (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym Fk1
       Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of1 qfuel fk_dv1 Q1 Hchk) as (_ & Hteq & _).
  pose proof (Hteq eq Heq) as Hres.
  destruct Hres as [(ty & Hty & _) | (rn & br & Hrn & Hbr & Hall)].
  - exfalso.
    unfold Spec.eval_query_check.q_dst_type in Hty.
    apply (Proofs.base_term_type.term_type_correct_proof) in Hty.
    pose proof (Proofs.base_term_type.has_sort_unique_proof _ _ _ _ _ _ _ _ _ _
      obj_test _ _ _ _ _ _ Hty Hsort) as Hu.
    discriminate Hu.
  - unfold Spec.eval_query_check.q_dst_type in Hrn.
    apply (Proofs.base_term_type.term_type_correct_proof) in Hrn.
    pose proof (Proofs.base_term_type.has_sort_unique_proof _ _ _ _ _ _ _ _ _ _
      obj_test _ _ _ _ _ _ Hrn Hsort) as Hu.
    injection Hu as <-.
    exists br. split; [exact Hbr|].
    intros u en1 Hin.
    destruct (Hall u en1 Hin) as (l & r' & Hl & Hr & be & Hbe & Hask).
    exists be, l, r'.
    repeat split; try assumption.
Qed.

Print Assumptions ecl_oe_teq_proof.
