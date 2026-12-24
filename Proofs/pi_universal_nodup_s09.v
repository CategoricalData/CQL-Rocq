(* Proofs for pi-universal-nodup, step pun_step_onto_HRA.
   Route: the null x.att of Delta_M(J) is at a row x of entity en with
   (att, ty) an attribute of en (delta_null_types_gen, clause 4); x's
   representative r is a pun_path to en (lemma a), so the row a of the
   invariant is at en (lemma b). Pi's attribute entry at a is alpha's
   image of the null xg.att, xg the generator row of y(en) (pfs_row_entries,
   lemma e); xg.att is a null of Delta_M(y en) (pun_tf_sk_keys), and the
   invariant's null clause there, with xg's representative the generator
   itself (lemma c) and J's rows unique up to pu_eq_with (lemma d), gives
   f(x.att). Helper lemmas: Proofs/pi_universal_nodup_s09_lemmas.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Proofs.pi_universal_nodup_iface.
From CqlCoq Require Proofs.pi_universal_nodup_s09_lemmas Proofs.pi_universal_nodup_s04
  Proofs.pi_universal_nodup_base Proofs.pi_fk_sound Proofs.pi_inst
  Proofs.pi_fk_path_comp_reduce Proofs.delta_null_types Proofs.base_term_type
  Spec.pi_universal Spec.pi_inst Spec.base_saturate.
Set Warnings "-register-all,-notation-for-abbreviation".

Lemma pun_step_onto_HRA_proof : Proofs.pi_universal_nodup_iface.pun_step_onto_HRA.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f x att ty _ Hset HS HD HJ _ Hsk.
  destruct Hset as (_&_&_&_&_&_&_&HdR&_&Hpi).
  destruct HJ as (Hsch & _ & HdJ & HsatJ & Hta & Hdl).
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ
    SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdJ HsatJ) as HPJ.
  (* Step 1: the row x and its entity. *)
  destruct (Proofs.delta_null_types.delta_null_types_gen_proof V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec Obj_eq_dec M _ _ JT JA DJ Hta Hdl) as (_ & _ & _ & H4 & _).
  pose proof Hsk as Hin. apply Proofs.base_term_type.maps_to_in in Hin.
  destruct (H4 _ _ Hin) as [(s & Es & _)|(en & x0 & att0 & Eg & Hen & Hx & Hatt)];
    [discriminate Es|].
  injection Eg as <- <-.
  assert (RP : exists r, Spec.base_saturate.sat_repr JT x = Some r /\
    Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP r en).
  { eapply Proofs.pi_universal_nodup_s09_lemmas.pun_s09_row_path; eassumption. }
  destruct RP as (r & Hr & Hpath).
  exists r, en. split; [exact Hr|]. split; [exact Hpath|].
  intros h' a (Hpa & HI) Hev.
  assert (Ea : fst a = en).
  { eapply Proofs.pi_universal_nodup_s09_lemmas.pun_s09_path_det; eassumption. }
  destruct HI as (P & alpha & HPart & Hnth & _ & Hnull).
  destruct a as [t j]. cbn [fst snd] in Ea, HPart, Hnth. subst t.
  (* Step 2: Pi's attribute entry at (en, j). *)
  assert (Hrow : Spec.pi_universal.pu_row En2_eq_dec o (en, j) = Some alpha).
  { unfold Spec.pi_universal.pu_row. cbn [fst snd]. rewrite HPart. exact Hnth. }
  destruct (Proofs.pi_fk_sound.pfs_row_entries V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o en j alpha Hpi HD Hrow)
    as (P' & fs & vs & HP' & Hen' & Hnth' & _ & _ & Hvs & Hmap).
  pose proof HPart as HPart'. unfold Spec.pi_universal.pu_part in HPart'.
  assert (EP : P' = P).
  { assert (Hnd : NoDup (map Spec.pi_inst.pp_en (Spec.pi_inst.po_parts o))).
    { rewrite (Proofs.pi_inst.pi_parts_are_entities_proof _ _ _ _ _ _ _ _ _ _ _ _ _
                 java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi).
      exact HD. }
    pose proof HPart' as HK.
    rewrite (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_kl_nodup En2_eq_dec _ en P')
      in HK.
    - injection HK as E. exact E.
    - rewrite map_map. exact Hnd.
    - apply in_map_iff. exists P'. rewrite Hen'. split; [reflexivity|exact HP']. }
  subst P'.
  destruct (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_att_lookup V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Cls Fk2_eq_dec Att2_eq_dec P j alpha _ vs att ty
              Hmap Hatt) as (xg & v & Hxg & Hv & Hkl).
  (* Step 3: xg.att is a null of Delta_M(y en). *)
  assert (HK : map fst (Spec.base_transform.tf_sks (Spec.pi_inst.pe_tf alpha))
    = map fst (Spec.base_instance.inst_sks
                 (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))).
  { eapply Proofs.pi_universal_nodup_base.pun_tf_sk_keys;
      [exact Hpi|exact HP'|exact (nth_error_In _ _ Hnth)]. }
  destruct (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_maps_of_keys _ _ _ _ _ HK Hv)
    as (ty' & Hmt).
  destruct (Hnull xg att ty' Hmt)
    as (w & u' & x1 & rx & u1 & u2 & Hw & Hgr & Hrx & Heq & Hu1 & Hu2 & Hpic).
  (* Step 4: xg's representative is the generator, so u' = r and x1 = x. *)
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o en P Hpi HPart')
    as (_ & _ & Hyt & _).
  rewrite (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_gen_repr En2_eq_dec Fk2_eq_dec
             dY fuel _ en _ xg Hyt Hxg) in Hw.
  injection Hw as <-. cbn [pun_graft] in Hgr. injection Hgr as <-.
  assert (Ex : x = x1).
  { eapply Proofs.pi_universal_nodup_s09_lemmas.pun_s09_rows_eq; eassumption. }
  subst x1.
  rewrite Hv in Hu1. injection Hu1 as <-.
  exists v, u2. split; [|split; [exact Hu2|exact Hpic]].
  unfold Spec.pi_universal.pu_flat_sk. rewrite Hev.
  cbn [Spec.pi_universal.pu_bind]. rewrite Hvs. rewrite Hkl. reflexivity.
Qed.

Print Assumptions pun_step_onto_HRA_proof.
