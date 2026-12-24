(* Helpers for rdec_sh_p_fkgen: facts about Delta_F(y(t)) = DO.
   pf_do_fk: a foreign key of S sends a row of DO to a row of DO, and
   delta_fk succeeds on it. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.delta_inst.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_schema_check
  Spec.base_mapping_check Spec.base_term_type.
From CqlCoq Require Proofs.delta_inst_valid Proofs.delta_comp_nested_finishes
  Proofs.base_saturate Proofs.base_saturate_roundtrip Proofs.base_saturate_correct.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section PFDO.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable fk_var : V.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Hypothesis Hsw : Spec.base_schema_check.sch_wf java_tys obj_test
                   (Spec.base_mapping.map_src M).
Hypothesis Hmw : Spec.base_mapping_check.map_wf java_tys obj_test fk_var M.

Lemma pf_do_fk dd fuel C (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj) out r en e2 fk :
  saturate En2_eq_dec Fk2_eq_dec Gen_eq_dec dd fuel
    (Spec.base_mapping.map_dst M) C = run_ok J ->
  talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec (Spec.base_mapping.map_dst M) C J = ta_ok A ->
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
    = dl_ok out ->
  In (r, en) (dlo_rows out) ->
  In (fk, e2) (fks_from En1_eq_dec Fk1_eq_dec (Spec.base_mapping.map_src M) en) ->
  exists r', delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
               Fk1_eq_dec Fk2_eq_dec M J fk r = dl_ok r'
             /\ In (r', e2) (dlo_rows out).
Proof.
  intros HS0 HA HD Hin Hfk.
  assert (HW := Hmw). destruct HW as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  assert (HSs := Hsw). destruct HSs as (_ & _ & _ & _ & D5 & _).
  assert (W2 : forall k0 e e',
            In (k0, (e, e')) (first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    exact (proj1 (D5 k0 e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0))). }
  assert (F : forall k0 e e',
            In (k0, (e, e')) (first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            exists f f' q p,
              Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
              /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
              /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k0 = Some (q, p)
              /\ Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) f p = Some f').
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    assert (Hhk : Spec.base_term_type.has_key
                   (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M)) k0)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1_eq_dec _ k0
                (W9 k0 Hhk)) as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M Hmw
      (Spec.base_mapping.map_dst M)
      (fun _ _ => iff_refl _) k0 e e' q p Hk0 Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe]. }
  destruct (Proofs.delta_inst_valid.delta_inst_fks_land_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M dd fuel C J A out r en e2 fk HS0 HA HD W2 F Hin Hfk)
    as (fl & r'' & Hfl & Hr'' & Hin'').
  destruct (Proofs.delta_inst_valid.delta_inst_inv _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out HD) as [rows [data [Hr [HF [Erows [Efks _]]]]]].
  rewrite Erows in Hin.
  destruct (Proofs.delta_inst_valid.kl_combine (delta_row_eq_dec En1_eq_dec) _ fst
    (fun d => fst (fst d)) rows data HF (r, en) Hin)
    as [[r' en'] [d' [Hp' [E1 [Hd' Hl]]]]].
  cbn in E1. subst r'.
  pose proof (Hr r en) as Hr1. destruct (proj1 Hr1 Hin) as [_ [en2 [x [_ [_ Er]]]]].
  destruct (proj1 (Hr _ _) Hp') as [_ [en3 [x3 [_ [_ Er']]]]].
  rewrite Er in Er'. injection Er' as E3 _. subst en'. cbn in Hd'. cbn in Hl.
  pose proof (Proofs.delta_inst_valid.row_data_fks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A _ _ _ Hd') as Hm.
  destruct (Proofs.delta_inst_valid.dl_map_key Fk1_eq_dec
    (fun k => delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Fk1_eq_dec Fk2_eq_dec M J k r) _ _ Hm (fk, e2) Hfk)
    as [y [Hy Hly]].
  cbn in Hy, Hly.
  rewrite Efks in Hfl. 
  assert (Efl : Some fl = Some (fst (fst d'))) by (rewrite <- Hfl, <- Hl; reflexivity).
  injection Efl as Efl'. rewrite Efl' in Hr''.
  rewrite Hly in Hr''. injection Hr'' as <-.
  exists y. split; [exact Hy | exact Hin''].
Qed.
End PFDO.
