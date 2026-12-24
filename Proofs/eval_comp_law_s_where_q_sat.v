(* Helper for ecl_s_where_q: from ecl_inst_ok, the
   saturation tables present the instance (sat_presents).  Done:
   unfolding saturate_inst and using sdn_decider_right. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.eval_comp_law.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sd_natural Spec.base_instance_check.
From CqlCoq Require Proofs.base_saturate_correct.
Set Warnings "-register-all".

Lemma ecl_where_q_sat_presents {V Ty Sym En Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    d fuel I T A :
  ecl_inst_ok java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec d fuel I T A ->
  Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I T.
Proof.
  intros (_ & Hdr & Hsat0 & _).
  assert (Hsat := Hsat0).
  unfold saturate_inst, saturate in Hsat.
  revert Hsat.
  destruct (sat_en_collage (inst_sch I) (inst_collage I)) as [Z|w] eqn:HZ;
    [|intro H; discriminate H].
  cbv iota.
  destruct (d fuel Z) as [qz|why] eqn:Hd; [|intro H; discriminate H].
  intros _.
  exact (Proofs.base_saturate_correct.saturate_correct_proof
    V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec d fuel I Z qz T HZ Hd
    (Hdr fuel Z qz Hd) Hsat0).
Qed.

Print Assumptions ecl_where_q_sat_presents.
