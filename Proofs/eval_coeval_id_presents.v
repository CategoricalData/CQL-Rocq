(* Proofs for piece eval-coeval-id-presents.
   Statement: Spec/eval_coeval_id_presents.v.

   Status: PROVED (eval_coeval_id_presents_proof; Print Assumptions below).
   Method: coeval_tables_ok_iff_proof and coeval_checked give
   coeval_pres... = ce_ok P for the output presentation P.
   Conjunct (2): idp_two (eval_coeval_id_presents_two.v), its foreign key
   side condition from one_fkrow (J's saturation presents IJ).
   Conjunct (1): one_sound (eval_coeval_id_presents_one.v), the model
   argument of eval_coeval_id_presents_core.v (sound_of_model) with
   part 2 for schema and typeside equations taken from
   inst_model_is_model_proof for IJ. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.eval_coeval_pres.
From CqlCoq Require Import Spec.eval_coeval_id_presents.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_check Spec.eval_coeval_pres
  Spec.base_schema_check Spec.eval_query_id.
From CqlCoq Require Proofs.eval_coeval Proofs.base_saturate_correct
  Proofs.base_inst_model_sound Proofs.eval_coeval_id_presents_two
  Proofs.eval_coeval_id_presents_one.

Lemma eval_coeval_id_presents_proof : eval_coeval_id_presents.
Proof.
  unfold eval_coeval_id_presents. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ ZJ qz JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HZ Hq Har HT HA Hcv.
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (inst_sch IJ) JT JA
    (Spec.eval_query_id.query_id v (inst_sch IJ)) out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P & C & T & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres].
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
    Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec dJ fuelJ IJ ZJ qz JT HZ Hq Har HT) as Hsat.
  assert (Hatt_en : forall a en ty,
    In (a, (en, ty)) (Spec.base_schema.sch_atts (inst_sch IJ)) ->
    In en (Spec.base_schema.sch_ens (inst_sch IJ))).
  { intros a en ty H. destruct HwfS as [_ [_ [_ [Hat _]]]].
    exact (proj2 (Hat a en ty H)). }
  pose proof (Proofs.eval_coeval_id_presents_one.one_fkrow _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ IJ JT JA [] Hsat) as Hfkrow.
  split.
  - intros js ms c l r s rho rho' Hms Hpv Hso Hv.
    pose proof (Proofs.base_inst_model_sound.inst_model_is_model_proof V Ty En
      Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec dJ fuelJ
      IJ ZJ qz JT JA js ms HwfS HwfI HZ Hq Har HT HA Hms) as Hm.
    cbv zeta in Hm. destruct Hm as [_ HP2].
    eapply Proofs.eval_coeval_id_presents_one.one_sound; eassumption.
  - intros en t Het.
    eapply Proofs.eval_coeval_id_presents_two.idp_two; eassumption.
Qed.

Print Assumptions eval_coeval_id_presents_proof.
