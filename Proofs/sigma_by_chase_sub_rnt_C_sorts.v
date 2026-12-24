(* Piece rnt_C_sorts of Proofs/sigma_by_chase_rnt_iface.v (row
   sigma-by-chase): in the theory of a
   presentation Q on the one schema C, a source key, a link and a source
   attribute applied to a term of the right entity have the sort C
   gives them. C's keys and attributes agree (sch_check of C), so the
   first entry of the symbol table for each is C's entry. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.sigma_by_chase
  Proofs.sigma_by_chase_rnt_iface.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_decide_free Proofs.dlt_h_ax_ent_core
  Proofs.sigma_by_chase_sub_read_r2 Proofs.sigma_by_chase_sub_read_r3.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.

Section AttSort.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation SOc Cl c t := (Spec.base_decide_sound.sort_of V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory Cl) c t).

  Lemma rntc_syms_att_in (Cl : col) a ss r :
    In (h_att a, (ss, r)) (kb_syms_of Cl) ->
    exists e ty, In (a, (e, ty)) (col_atts Cl) /\ ss = [inr e] /\ r = inl ty.
  Proof.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries.
    rewrite !in_app_iff, !in_map_iff.
    intros [(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & Hin)|[(p & Hp & _)|(p & Hp & _)]]]]];
      try discriminate Hp.
    destruct p as [a' [e ty]]. cbn in Hp. injection Hp as -> <- <-.
    exists e, ty. split; [exact Hin|split; reflexivity].
  Qed.

  Lemma rntc_att_sort_c (Cl : col) c a (u : term V Ty Sym Fk Att Gen Sk Obj) e ty :
    keys_agree (col_atts Cl) ->
    In (a, (e, ty)) (col_atts Cl) ->
    SOc Cl c u = Some (inr e) ->
    SOc Cl c (t_att a u) = Some (inl ty).
  Proof.
    intros HK Hin Hu.
    assert (Hk : In (h_att a, ([@inr Ty En e], @inl Ty En ty)) (kb_syms_of Cl)).
    { unfold kb_syms_of, kb_att_entries. rewrite !in_app_iff.
      right; right; right; left.
      apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|exact Hin]. }
    destruct (Proofs.sigma_by_chase_sub_read_r3.r3_look_some Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ Hk)
      as (e' & He' & Hin').
    destruct e' as [ss r].
    destruct (rntc_syms_att_in Cl a ss r Hin') as (e2 & ty2 & Hin2 & -> & ->).
    pose proof (HK a (e, ty) (e2, ty2) Hin Hin2) as Heq. injection Heq as <- <-.
    unfold Spec.base_decide_sound.sort_of in *. cbn [Spec.base_decide_cong.kb_sort].
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl).
    rewrite He'.
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl) in Hu.
    rewrite Hu, (Proofs.sigma_by_chase_sub_read_r3.r3_srt_eqb_refl Ty_eq_dec En_eq_dec).
    reflexivity.
  Qed.
End AttSort.

Theorem rnt_C_sorts_proof : rnt_C_sorts.
Proof.
  unfold rnt_C_sorts.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec
    S_eq_dec Obj_eq_dec M C Q.
  cbv zeta. intros HC HQC HKF HKA c u.
  assert (HKF' : keys_agree (col_fks (inst_collage Q))).
  { change (keys_agree (sch_fks (inst_sch Q))). rewrite HQC. exact HKF. }
  assert (HKA' : keys_agree (col_atts (inst_collage Q))).
  { change (keys_agree (sch_atts (inst_sch Q))). rewrite HQC. exact HKA. }
  assert (HCf : forall p, In p (sch_fks C) -> In p (col_fks (inst_collage Q))).
  { intros p Hp. change (In p (sch_fks (inst_sch Q))). rewrite HQC. exact Hp. }
  assert (HCa : forall p, In p (sch_atts C) -> In p (col_atts (inst_collage Q))).
  { intros p Hp. change (In p (sch_atts (inst_sch Q))). rewrite HQC. exact Hp. }
  split; [|split].
  - intros k e e' Hin Hu.
    apply (Proofs.sigma_by_chase_sub_read_r3.r3_fk_sort_c V_eq_dec Ty_eq_dec
             Sym_eq_dec _ _ G_eq_dec S_eq_dec Obj_eq_dec _ _ c _ u (inl e) (inl e')
             HKF'); [|exact Hu].
    apply HCf. unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err]; [|discriminate].
    injection HC as <-. cbn [sch_fks]. apply in_or_app. left.
    apply in_map_iff. exists (k, (e, e')). split; [reflexivity|exact Hin].
  - intros e e2 He Hm Hu.
    apply (Proofs.sigma_by_chase_sub_read_r3.r3_fk_sort_c V_eq_dec Ty_eq_dec
             Sym_eq_dec _ _ G_eq_dec S_eq_dec Obj_eq_dec _ _ c _ u (inl e) (inr e2)
             HKF'); [|exact Hu].
    apply HCf.
    exact (Proofs.sigma_by_chase_sub_read_r2.rr_C_link En1_eq_dec M C e e2 HC He Hm).
  - intros a e ty Hin Hu.
    apply (rntc_att_sort_c V_eq_dec Ty_eq_dec Sym_eq_dec _ _ G_eq_dec S_eq_dec
             Obj_eq_dec _ _ c _ u (inl e) ty HKA'); [|exact Hu].
    apply HCa. unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err]; [|discriminate].
    injection HC as <-. cbn [sch_atts]. apply in_or_app. left.
    apply in_map_iff. exists (a, (e, ty)). split; [reflexivity|exact Hin].
Qed.

Print Assumptions rnt_C_sorts_proof.
