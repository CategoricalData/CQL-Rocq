(* Proofs for pi-universal-nodup, step pun_step_onto_HE, type case.
   Nothing admitted. Rows of provably equal paths agree
   under pun_onto_h hg f (s10c_rows_eq); the attribute leaf
   (s10c_att_leaf); the labelled-null leaf (s10c_sk_leaf); the
   reduction s10c_HE_of_core; s10c_core itself (s10c_core_proof, by
   induction on the term with a strengthened claim s10c_P that keeps
   the sorts: cases obj, sk, att, sym); then s10_HE_ty_proof and
   pun_step_onto_HE_proof:= pun_step_onto_HE_of_ty s10_HE_ty_proof. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal
  Spec.pi_inst_complete Spec.pi_inst Spec.base_term Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.base_decide
  Spec.base_collage Spec.base_term_type Spec.base_talg Spec.base_transform
  Spec.delta_inst
  Proofs.pi_universal Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_iface
  Proofs.pi_universal_nodup_s07 Proofs.pi_universal_nodup_s09_lemmas Proofs.pi_universal_nodup_s04
  Proofs.pi_universal_nodup_s09 Proofs.pi_universal_nodup_s14 Proofs.sigma_pointwise
  Proofs.sd_tri_gap_dt_gens
  Proofs.pi_universal_nodup_claims Proofs.base_term_type Proofs.eval_id_law Proofs.base_saturate
  Proofs.pu_eq_with_trans Proofs.ent_conserv_lits Proofs.declare_monotone
  Proofs.pi_universal_nodup_yon2 Proofs.base_decide_sound
  Proofs.pi_universal_nodup_s10 Proofs.pi_universal_nodup_s10_ty Proofs.sd_valid_uresp_tmtalg
  Proofs.pi_universal_nodup_evalsound Proofs.delta_null_types Proofs.pi_universal_nodup_s08
  Proofs.base_term
  Spec.base_transform_check Spec.pi_universal_nodup
  Spec.base_instance_check Spec.base_decide_sound Spec.base_decide_cong Spec.base_saturate_correct.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* s10_same_row with a provable equality instead of an equation of J. *)
(* ------------------------------------------------------------------ *)
Section J10c.
  Variables V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En Fk Att Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Local Abbreviation TH := (Spec.base_saturate_correct.col_theory
                              (Spec.base_collage.inst_collage JP)).
  Local Abbreviation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec TH []).
  Local Abbreviation PR := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec TH []).

  Lemma s10c_same_row_pr JT l r t0 w u' v' x x2 rx rx2 :
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP JT ->
    PR l r ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP l t0 ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP r t0 ->
    Proofs.pi_universal_nodup_iface.pun_graft l w = Some u' ->
    Proofs.pi_universal_nodup_iface.pun_graft r w = Some v' ->
    Spec.base_saturate.sat_repr JT x = Some rx ->
    Spec.base_saturate.sat_repr JT x2 = Some rx2 ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] u' rx ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] v' rx2 ->
    x = x2.
  Proof.
    intros Hsch HPr Plr Pl Pr Hg1 Hg2 Hx Hx2 E1 E2.
    destruct (Proofs.pi_universal_nodup_s10.s10_pres_of_eqJ V Ty Sym En Fk Att Gen Sk Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec En_eq_dec JP JT x rx u' HPr Hx E1) as (P1 & _).
    destruct (Proofs.pi_universal_nodup_s10.s10_pres_of_eqJ V Ty Sym En Fk Att Gen Sk Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec En_eq_dec JP JT x2 rx2 v' HPr Hx2 E2) as (P2 & _).
    pose proof (Proofs.pi_universal_nodup_s10.s10_path_sort V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En_eq_dec M JP _ _ Hsch Pl) as Sl.
    pose proof (Proofs.pi_universal_nodup_s10.s10_path_sort V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En_eq_dec M JP _ _ Hsch Pr) as Sr.
    assert (Hs : exists s, SO u' = Some s).
    { destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En_eq_dec _ _ _ _ P1) as (_ & s & _ & Hs).
      exists s. exact Hs. }
    assert (Puv : PR u' v').
    { refine (Proofs.pi_universal_nodup_s10.s10_graft_prov V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP
                w _ _ u' v' Plr _ Hg1 Hg2 Hs).
      rewrite Sl, Sr. reflexivity. }
    apply (Proofs.pi_universal_nodup_s10.s10_rows_eq_pres V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP
             JT x x2 rx rx2 HPr Hx Hx2).
    eapply Spec.base_decide_sound.pv_trans; [exact P1|].
    eapply Spec.base_decide_sound.pv_trans; [exact Puv|].
    apply Spec.base_decide_sound.pv_symm. exact P2.
  Qed.
End J10c.

(* ------------------------------------------------------------------ *)
(* The setting of s10_HE_ty as section hypotheses.                     *)
(* ------------------------------------------------------------------ *)
Section Core.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable fk_var : V.
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
Variable dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Variable fuelJ : nat.
Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
Variable DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj.
Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
               (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
               Gen Sk Obj.
Variable hg : list (GenJ * (En2 * nat)).

Local Abbreviation INVE :=
  (Proofs.pi_universal_nodup_iface.pun_inv_e java_tys obj_test V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
     Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT f).
Local Abbreviation PATH := (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP).
Local Abbreviation h := (Proofs.pi_universal_nodup_onto.pun_onto_h hg f).
Local Abbreviation PEV := (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                             GenJ_eq_dec SkJ_eq_dec o h).
Local Abbreviation THJ := (Spec.base_saturate_correct.col_theory
                             (Spec.base_collage.inst_collage JP)).
Local Abbreviation PRJ := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
                             Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                             En2_eq_dec THJ []).
Local Abbreviation PIC := (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec
                             Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                             Obj_eq_dec En1_eq_dec IP).

Hypothesis Henum : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum.
Hypothesis Hpi : Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
  Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o.
Hypothesis Hn1 : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
Hypothesis Hn2 : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
Hypothesis HJ : Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec
  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
  SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ.
Hypothesis Hf : Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec
  Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
  SkJ_eq_dec Obj_eq_dec IP (Spec.delta_inst.dlo_pres DJ) f.
Hypothesis HB : forall g t,
  Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
  exists j alpha,
    Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
    /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
    /\ INVE (Spec.base_term.t_gen g) (t, j).

Lemma s10c_paths u t : PATH u t ->
  exists a, PEV u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a) /\ INVE u a.
Proof.
  assert (HB' : forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j, Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
       /\ INVE (Spec.base_term.t_gen g) (t, j)).
  { intros g t0 Hm. destruct (HB g t0 Hm) as (j & alpha & H1 & _ & H3).
    exists j. split; [exact H1|exact H3]. }
  pose proof (fun fk u t t' a =>
    Proofs.pi_universal_nodup_s07.pun_step_onto_HS_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
      JP JT JA DJ f fk u t t' a Henum Hpi Hn1 Hn2 HJ Hf) as HS.
  intro Pu.
  exact (Proofs.pi_universal_nodup_s10.pun_HE_paths java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M IP o JP JT f hg HB' HS u t Pu).
Qed.

(* Two provably equal paths of one entity evaluate to one row. *)
Lemma s10c_rows_eq l r t0 a b :
  PRJ l r -> PATH l t0 -> PATH r t0 ->
  PEV l = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a) -> INVE l a ->
  PEV r = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row b) -> INVE r b ->
  a = b.
Proof.
  intros Plr Pl Pr Ea Ia Eb Ib.
  pose proof HJ as (Hsch & Hwf & HdJ & HsatJ & _).
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ
    SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdJ HsatJ) as HPJ.
  destruct Ia as (Pa & Ia). destruct Ib as (Pb & Ib).
  pose proof (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_path_det V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec En2_eq_dec M JP _ _ _ Pl Pa) as Ea0.
  pose proof (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_path_det V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec En2_eq_dec M JP _ _ _ Pr Pb) as Eb0.
  destruct a as [ta ja], b as [tb jb]. cbn [fst] in Ea0, Eb0. subst ta tb.
  destruct Ia as (P & alpha & HP & Hna & Hga & Hsa).
  destruct Ib as (P' & beta & HP' & Hnb & Hgb & Hsb).
  cbn [fst snd] in HP, HP', Hna, Hnb.
  rewrite HP in HP'. injection HP' as <-.
  f_equal.
  apply (Proofs.pi_universal_nodup_s04.pun_step_rows_unique_pic_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
    dJ fuelJ JP JT JA DJ t0 P ja jb alpha beta Henum Hpi Hn1 Hn2 HJ HP Hna Hnb).
  split.
  - intros [s x'] en Hm.
    destruct (Hga s x' en Hm) as (w & u' & x & rx & u1 & u2 & Hw & Hg1 & Hrx & Heq & Hu1 & Hu2 & Hpic).
    destruct (Hgb s x' en Hm) as (w2 & v' & x2 & rx2 & v1 & v2 & Hw2 & Hg2 & Hrx2 & Heq2 & Hv1 & Hv2 & Hpic2).
    rewrite Hw in Hw2. injection Hw2 as <-.
    assert (Ex : x = x2).
    { exact (s10c_same_row_pr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec M JP JT l r t0 w u' v' x x2 rx rx2 Hsch HPJ Plr Pl Pr Hg1 Hg2 Hrx Hrx2 Heq Heq2). }
    subst x2. rewrite Hu2 in Hv2. injection Hv2 as <-.
    exists u1, v1. split; [exact Hu1|]. split; [exact Hv1|].
    eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Hpic|].
    apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact Hpic2.
  - intros [z|[x' att]] ty Hm; [destruct z|].
    destruct (Hsa x' att ty Hm) as (w & u' & x & rx & u1 & u2 & Hw & Hg1 & Hrx & Heq & Hu1 & Hu2 & Hpic).
    destruct (Hsb x' att ty Hm) as (w2 & v' & x2 & rx2 & v1 & v2 & Hw2 & Hg2 & Hrx2 & Heq2 & Hv1 & Hv2 & Hpic2).
    rewrite Hw in Hw2. injection Hw2 as <-.
    assert (Ex : x = x2).
    { exact (s10c_same_row_pr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec M JP JT l r t0 w u' v' x x2 rx rx2 Hsch HPJ Plr Pl Pr Hg1 Hg2 Hrx Hrx2 Heq Heq2). }
    subst x2. rewrite Hu2 in Hv2. injection Hv2 as <-.
    exists u1, v1. split; [exact Hu1|]. split; [exact Hv1|].
    eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Hpic|].
    apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact Hpic2.
Qed.

(* The attribute leaf: x.att is sent by f where h sends arg.att. *)
Lemma s10c_att_leaf att (arg : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) en x tyJ :
  PATH arg en ->
  Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT arg = Some x ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inr (x, att)) tyJ ->
  exists u1 u2,
    PEV (Spec.base_term.t_att att arg) = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm u1)
    /\ Spec.base_transform.tf_sk_img (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
         f (inr (x, att)) = Some u2
    /\ PIC u1 u2.
Proof.
  intros Parg Hx Hm.
  pose proof HJ as (Hsch & Hwf & HdJ & HsatJ & _).
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ
    SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdJ HsatJ) as HPJ.
  destruct (Proofs.pi_universal_nodup_s09.pun_step_onto_HRA_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
    dJ fuelJ JP JT JA DJ f x att tyJ Henum Hpi Hn1 Hn2 HJ Hf Hm)
    as (u & t & Hrep & Pu & H').
  pose proof (Proofs.pi_universal_nodup_s10.s10_path_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec M JP _ _ Hsch Parg) as Sarg.
  pose proof (Proofs.pi_universal_nodup_s10.s10_path_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec En2_eq_dec M JP _ _ Hsch Pu) as Su.
  destruct HPJ as (HN & HR & HNf & _).
  destruct (HNf en arg Sarg) as (x'' & r & Hnf & Hrow & Hprov).
  rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hnf in Hx.
  injection Hx as Hx. subst x''.
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ HN Hrow) as Hrep'.
  rewrite Hrep in Hrep'. injection Hrep' as <-.
  pose proof (HR x en u Hrow) as Su'.
  unfold Spec.base_saturate_correct.pres_en_term in Su'.
  rewrite Su in Su'. injection Su' as <-.
  destruct (s10c_paths arg t Parg) as (a & Ea & Ia).
  destruct (s10c_paths u t Pu) as (b & Eb & Ib).
  pose proof (s10c_rows_eq arg u t a b Hprov Parg Pu Ea Ia Eb Ib) as <-.
  assert (Hrow' : Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                    SkJ_eq_dec o h JT x = Spec.pi_universal.pu_ok a).
  { unfold Spec.pi_universal.pu_eval_row. rewrite Hrep, Eb. reflexivity. }
  destruct (H' h a Ib Hrow') as (u1 & u2 & Hu1 & Hu2 & Hpic).
  exists u1, u2. split; [|split; [exact Hu2|exact Hpic]].
  cbn [Spec.pi_universal.pu_eval]. rewrite Ea.
  cbn [Spec.pi_universal.pu_flat_sk] in Hu1. rewrite Hrow' in Hu1.
  cbn [Spec.pi_universal.pu_bind] in Hu1.
  revert Hu1.
  repeat (match goal with |- context [match ?X with _ => _ end] => destruct X end);
    intro H1; try discriminate H1.
  injection H1 as <-. reflexivity.
Qed.

(* The labelled-null leaf: h and f send s and inl s to the same term. *)
Lemma s10c_sk_leaf s ty :
  Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
  exists A,
    PEV (@Spec.base_term.t_sk V Ty Sym Fk2 Att2 GenJ SkJ Obj s)
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm A)
    /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
         (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f
         (@Spec.base_term.t_sk _ _ _ _ _ _ _ _ (inl s)) = inl A
    /\ PIC A A.
Proof.
  intro Hm.
  assert (HmD : Spec.base_term_type.maps_to
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inl s) ty).
  { eapply Proofs.pi_universal_nodup_onto.pun_D_inl_maps; [exact HJ|exact Hm]. }
  pose proof Hf as (Hsrc & _ & _ & Hsk & _).
  destruct (Hsk _ _ HmD) as (u & Hu & Hsrt).
  exists u. split; [|split].
  - cbn [Spec.pi_universal.pu_eval].
    unfold Proofs.pi_universal_nodup_onto.pun_onto_h. cbn [Spec.pi_universal.ph_sks].
    rewrite (Proofs.pi_universal_nodup_onto.pun_sks_of_lookup Att2_eq_dec SkJ_eq_dec), Hu. reflexivity.
  - cbn [Spec.base_transform.tf_apply]. rewrite Hu. reflexivity.
  - eapply Proofs.pi_universal_nodup_onto.pun_pic_refl. exact Hsrt.
Qed.

(* The core claim, still open: every ground term of J of a type sort is
   sent by h and, through the type algebra and Delta_M(J), by f to
   pic_eq-equal terms of I. *)
Definition s10c_core : Prop :=
  forall (t : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) ty,
    Spec.base_instance_check.ic_has_sort java_tys obj_test JP t (Spec.base_term_type.s_ty ty) ->
    exists A y ey B,
      PEV t = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm A)
      /\ Spec.base_talg.trans_x Fk2_eq_dec GenJ_eq_dec JT t = Spec.base_talg.ta_ok y
      /\ Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj y
           = Spec.delta_inst.dl_ok ey
      /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
           (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f ey = inl B
      /\ PIC A B.

(* The type case of HE from the core claim. *)
Lemma s10c_HE_of_core : s10c_core ->
  forall e, In e (Spec.base_instance.inst_eqs JP) ->
  (exists ty, Spec.base_instance_check.ic_has_sort java_tys obj_test JP
                (Spec.base_instance.ieq_lhs e) (Spec.base_term_type.s_ty ty)
     /\ Spec.base_instance_check.ic_has_sort java_tys obj_test JP
                (Spec.base_instance.ieq_rhs e) (Spec.base_term_type.s_ty ty)) ->
  exists a b,
    PEV (Spec.base_instance.ieq_lhs e) = Spec.pi_universal.pu_ok a /\
    PEV (Spec.base_instance.ieq_rhs e) = Spec.pi_universal.pu_ok b /\
    Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP a b.
Proof.
  intros Hcore e He (ty & Hl & Hr).
  destruct (Hcore _ _ Hl) as (A & yl & el & Bl & EA & Tl & Ml & Fl & Pl).
  destruct (Hcore _ _ Hr) as (A' & yr & er & Br & EA' & Tr & Mr & Fr & Pr).
  exists (Spec.pi_universal.pv_tm A), (Spec.pi_universal.pv_tm A').
  split; [exact EA|]. split; [exact EA'|].
  cbn [Spec.pi_universal_nodup.pun_val_same].
  assert (Hmid : Bl = Br \/ PIC Bl Br).
  { pose proof HJ as (Hsch & Hwf & HdJ & HsatJ & HTA & HDJ).
    unfold Spec.base_talg.talg_of in HTA.
    match type of HTA with
    | match ?X with _ => _ end = _ => destruct X as [e1|w] eqn:E1; [|discriminate HTA]
    end.
    match type of HTA with
    | match ?X with _ => _ end = _ => destruct X as [e2|w] eqn:E2; [|discriminate HTA]
    end.
    injection HTA as HA.
    assert (Hin : In (Spec.base_collage.inst_eq_to_col e)
                    (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage JP))).
    { unfold Spec.base_collage.inst_collage. cbn [Spec.base_collage.col_eqs].
      apply in_or_app. right. apply in_map. exact He. }
    destruct (Proofs.sd_valid_uresp_tmtalg.sdvurtt_col_eqs_in _ _ _ _ _ _ _ _ _ _ _ _
                E1 Hin eq_refl
                ltac:(cbn; revert Hl; destruct (Spec.base_instance.ieq_lhs e); cbn;
                      intro Hl0; try discriminate; unfold Spec.base_instance_check.ic_has_sort in Hl0;
                      inversion Hl0))
      as (k0 & Hk0 & Hsub).
    cbn [Spec.base_collage.ceq_lhs Spec.base_collage.ceq_rhs Spec.base_collage.inst_eq_to_col] in Hk0.
    destruct (Proofs.sd_valid_uresp_tmtalg.sdvurtt_trans_eq_in _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Tl Tr Hk0) as [Ey|Hy].
    - subst yr. rewrite Ml in Mr. injection Mr as <-. rewrite Fl in Fr. injection Fr as <-.
      left. reflexivity.
    - assert (HinA : In (yl, yr) (Spec.base_talg.talg_eqs JA)).
      { rewrite <- HA. cbn [Spec.base_talg.talg_eqs]. apply in_or_app. left. exact (Hsub _ Hy). }
      destruct (Proofs.pi_universal_nodup_s10_ty.s10t_delta_talg_eq V_eq_dec Ty_eq_dec
                  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA DJ yl yr HDJ HinA)
        as (a & b & Ma & Mb & [Eab|Hab]).
      + rewrite Ml in Ma. injection Ma as <-. rewrite Mr in Mb. injection Mb as <-.
        subst er. rewrite Fl in Fr. injection Fr as <-. left. reflexivity.
      + rewrite Ml in Ma. injection Ma as <-. rewrite Mr in Mb. injection Mb as <-.
        destruct Hf as (Hsrc & _ & _ & _ & Hresp).
        assert (Hab' : In (Spec.base_instance.Build_inst_eq el er)
                          (Spec.base_instance.inst_eqs (Spec.base_transform.tf_src f))).
        { rewrite Hsrc. exact Hab. }
        destruct (Hresp _ Hab') as (l & r & (Il & Ir) & Hp).
        unfold Spec.base_transform_check.tfc_trans in Il, Ir.
        cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Il, Ir.
        rewrite Fl in Il. injection Il as <-. rewrite Fr in Ir. injection Ir as <-.
        right. exact Hp. }
  destruct Hmid as [<-|Hm].
  - eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Pl|].
    apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact Pr.
  - eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Pl|].
    eapply Proofs.pi_universal_nodup_claims.pun_pic_trans; [exact Hm|].
    apply Proofs.pi_universal_nodup_claims.pun_pic_symm. exact Pr.
Qed.

(* ------------------------------------------------------------------ *)
(* Proof of s10c_core.                                        *)
(* ------------------------------------------------------------------ *)

Local Abbreviation IC := (Spec.base_collage.inst_collage IP).
Local Abbreviation thD D := (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare IC D)).
Local Abbreviation SOD D := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thD D)).
Local Abbreviation PVD D := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thD D)).
Local Abbreviation PAD D := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thD D)).
Local Abbreviation ACC D := (forall p, In p D ->
  Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) p = true).
Local Abbreviation SMONO := (Proofs.pi_universal_nodup_evalsound.sod_mono V Ty Sym En1 Fk1 Att1
  Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec IP).
Local Abbreviation PMONO := (Proofs.pi_universal_nodup_evalsound.pvd_mono V Ty Sym En1 Fk1 Att1
  Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec IP).
Local Abbreviation AMONO := (Proofs.pi_universal_nodup_evalsound.pad_mono V Ty Sym En1 Fk1 Att1
  Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec IP).
Local Abbreviation INL := (Proofs.pi_universal_nodup_evalsound.incl_l Ty Obj).
Local Abbreviation INR := (Proofs.pi_universal_nodup_evalsound.incl_r Ty Obj).
Local Abbreviation PICS := (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP).
Local Abbreviation TX := (Spec.base_talg.trans_x Fk2_eq_dec GenJ_eq_dec JT).
Local Abbreviation DE := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation TF := (Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
  (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f).
Local Abbreviation HS t s := (Spec.base_instance_check.ic_has_sort java_tys obj_test JP t s).

Definition s10c_same ty (A B : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  exists D, ACC D /\ SOD D [] A = Some (inl ty) /\ SOD D [] B = Some (inl ty) /\ PVD D [] A B.

Lemma s10c_acc_app D1 D2 : ACC D1 -> ACC D2 -> ACC (D1 ++ D2).
Proof. intros H1 H2 p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp]; auto. Qed.

Lemma s10c_pic_of_same ty A B : s10c_same ty A B -> PIC A B.
Proof.
  intros (D & HA & S1 & S2 & P). unfold Spec.pi_inst_complete.pic_eq.
  exists D. split; [exact HA|].
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof).
  exact (PMONO _ _ _ _ _ (INL _ _) P).
Qed.

Lemma s10c_sod_of_pics B s : PICS B = Some s -> exists D, ACC D /\ SOD D [] B = Some s.
Proof.
  intro Hs.
  unfold Spec.pi_inst_complete.pic_sort, Spec.pi_universal.pu_sort_with,
    Spec.pi_universal.pu_th_with in Hs.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof) in Hs.
  eexists. split; [|exact Hs].
  intros p Hin. cbn [app] in Hin. unfold Spec.pi_universal.pu_term_values in Hin.
  apply filter_In in Hin. exact (proj2 Hin).
Qed.

Lemma s10c_same_of_pic ty A B : PIC A B -> PICS B = Some (inl ty) -> s10c_same ty A B.
Proof.
  intros (js & HAj & Hp) Hs.
  destruct (s10c_sod_of_pics B _ Hs) as (D0 & HA0 & S0).
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Hp.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof) in Hp.
  set (D1 := js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
               (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)) [A; B]) in *.
  assert (HA1 : ACC D1).
  { apply s10c_acc_app; [exact HAj|].
    intros p Hin. unfold Spec.pi_universal.pu_term_values in Hin.
    apply filter_In in Hin. exact (proj2 Hin). }
  destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec En1_eq_dec _ _ _ _ Hp) as (_ & s & SA & SB).
  pose proof (SMONO _ _ _ _ _ (INR D0 D1) SB) as SB'.
  pose proof (SMONO _ _ _ _ _ (INL D0 D1) S0) as S0'.
  rewrite S0' in SB'. injection SB' as <-.
  exists (D0 ++ D1). split; [exact (s10c_acc_app _ _ HA0 HA1)|].
  split; [exact (SMONO _ _ _ _ _ (INR D0 D1) SA)|].
  split; [exact S0'|].
  exact (PMONO _ _ _ _ _ (INR D0 D1) Hp).
Qed.

(* The signature of J is the one of I. *)
Lemma s10c_sorts ty :
  Spec.base_sig.sig_has_sort (Spec.base_term_type.td_sig
    (Spec.base_instance_check.ic_decls java_tys JP)) ty ->
  In ty (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig IC)).
Proof.
  intro H. pose proof HJ as (Hsch & _).
  pose proof Hpi as (_ & _ & Hts & _ & _ & HI & _).
  unfold Spec.base_sig.sig_has_sort, Spec.base_instance_check.ic_decls in H.
  cbn in H |- *. rewrite HI, Hts, <- Hsch. exact H.
Qed.

Lemma s10c_syms g v :
  Spec.base_term_type.maps_to (Spec.base_sig.sig_syms (Spec.base_term_type.td_sig
    (Spec.base_instance_check.ic_decls java_tys JP))) g v ->
  Spec.base_saturate.key_lookup Sym_eq_dec g
    (Spec.base_sig.sig_syms (Spec.base_collage.col_sig IC)) = Some v.
Proof.
  intro H. pose proof HJ as (Hsch & _).
  pose proof Hpi as (_ & _ & Hts & _ & _ & HI & _).
  apply (Proofs.base_term_type.maps_to_lookup Sym_eq_dec) in H.
  rewrite Proofs.eval_id_law.key_lookup_assoc.
  unfold Spec.base_instance_check.ic_decls in H.
  cbn in H |- *. rewrite HI, Hts, <- Hsch. exact H.
Qed.

Lemma s10c_en_declared (t : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) en :
  HS t (Spec.base_term_type.s_en en) ->
  In en (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch JP)).
Proof. intro H. unfold Spec.base_instance_check.ic_has_sort in H. inversion H; subst; assumption. Qed.

(* One step of each argument-wise fix. *)
Lemma s10c_pev_cons g u us A ws :
  PEV u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm A) ->
  PEV (Spec.base_term.t_sym g us)
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (Spec.base_term.t_sym g ws)) ->
  PEV (Spec.base_term.t_sym g (u :: us))
    = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (Spec.base_term.t_sym g (A :: ws))).
Proof.
  intros Eu Es. cbn [Spec.pi_universal.pu_eval] in Es |- *. rewrite Eu.
  revert Es. match goal with |- (match ?X with _ => _ end = _) -> _ => destruct X end;
    intro Es; try discriminate Es.
  injection Es as <-. reflexivity.
Qed.

Lemma s10c_tx_cons g u us y ys :
  TX u = Spec.base_talg.ta_ok y ->
  TX (Spec.base_term.t_sym g us) = Spec.base_talg.ta_ok (Spec.base_term.t_sym g ys) ->
  TX (Spec.base_term.t_sym g (u :: us)) = Spec.base_talg.ta_ok (Spec.base_term.t_sym g (y :: ys)).
Proof.
  intros Eu Es. cbn [Spec.base_talg.trans_x] in Es |- *. rewrite Eu.
  revert Es. match goal with |- (match ?X with _ => _ end = _) -> _ => destruct X end;
    intro Es; try discriminate Es.
  injection Es as <-. reflexivity.
Qed.

Lemma s10c_de_cons g y ys ey eys :
  DE y = Spec.delta_inst.dl_ok ey ->
  DE (Spec.base_term.t_sym g ys) = Spec.delta_inst.dl_ok (Spec.base_term.t_sym g eys) ->
  DE (Spec.base_term.t_sym g (y :: ys)) = Spec.delta_inst.dl_ok (Spec.base_term.t_sym g (ey :: eys)).
Proof.
  intros Eu Es. cbn [Spec.delta_inst.delta_embed] in Es |- *.
  unfold Spec.delta_inst.dl_bind in Es |- *. rewrite Eu.
  revert Es. match goal with |- (match ?X with _ => _ end = _) -> _ => destruct X end;
    intro Es; try discriminate Es.
  injection Es as <-. reflexivity.
Qed.

Lemma s10c_tf_cons g u us B ws :
  TF u = inl B ->
  TF (Spec.base_term.t_sym g us) = inl (Spec.base_term.t_sym g ws) ->
  TF (Spec.base_term.t_sym g (u :: us)) = inl (Spec.base_term.t_sym g (B :: ws)).
Proof.
  intros Eu Es. cbn [Spec.base_transform.tf_apply] in Es |- *. rewrite Eu.
  revert Es. match goal with |- (match ?X with _ => _ end = _) -> _ => destruct X end;
    intro Es; try discriminate Es.
  injection Es as <-. reflexivity.
Qed.

Definition s10c_P (t : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) : Prop :=
  forall ty, HS t (Spec.base_term_type.s_ty ty) ->
  exists A y ey B,
    PEV t = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm A)
    /\ TX t = Spec.base_talg.ta_ok y
    /\ DE y = Spec.delta_inst.dl_ok ey
    /\ TF ey = inl B
    /\ s10c_same ty A B.

Lemma s10c_list g : forall args dom,
  Forall s10c_P args ->
  Forall2 (fun u d => HS u (Spec.base_term_type.s_ty d)) args dom ->
  exists ws ys eys ws' D,
    PEV (Spec.base_term.t_sym g args)
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (Spec.base_term.t_sym g ws))
    /\ TX (Spec.base_term.t_sym g args) = Spec.base_talg.ta_ok (Spec.base_term.t_sym g ys)
    /\ DE (Spec.base_term.t_sym g ys) = Spec.delta_inst.dl_ok (Spec.base_term.t_sym g eys)
    /\ TF (Spec.base_term.t_sym g eys) = inl (Spec.base_term.t_sym g ws')
    /\ ACC D
    /\ Forall2 (fun w s0 => SOD D [] w = Some s0) ws (map inl dom)
    /\ Forall2 (fun w s0 => SOD D [] w = Some s0) ws' (map inl dom)
    /\ PAD D [] ws ws'.
Proof.
  intro args. induction args as [|u us IH]; intros dom HF H2.
  - inversion H2; subst. exists [], [], [], [], [].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros p []|].
    split; [constructor|]. split; [constructor|]. apply Spec.base_decide_sound.pa_nil.
  - inversion H2 as [|u0 d us0 dom' Hu Hus]; subst.
    inversion HF as [|u1 us1 Pu HF']; subst.
    destruct (Pu d Hu) as (A & y & ey & B & E1 & E2 & E3 & E4 & (D1 & HA1 & S1 & S1' & P1)).
    destruct (IH dom' HF' Hus)
      as (ws & ys & eys & ws' & D2 & F1 & F2 & F3 & F4 & HA2 & G1 & G2 & Q).
    exists (A :: ws), (y :: ys), (ey :: eys), (B :: ws'), (D1 ++ D2).
    split; [exact (s10c_pev_cons g u us A ws E1 F1)|].
    split; [exact (s10c_tx_cons g u us y ys E2 F2)|].
    split; [exact (s10c_de_cons g y ys ey eys E3 F3)|].
    split; [exact (s10c_tf_cons g ey eys B ws' E4 F4)|].
    split; [exact (s10c_acc_app _ _ HA1 HA2)|].
    split.
    { cbn [map]. constructor; [exact (SMONO _ _ _ _ _ (INL _ _) S1)|].
      eapply Forall2_impl; [|exact G1]. intros x s0 Hx.
      exact (SMONO _ _ _ _ _ (INR _ _) Hx). }
    split.
    { cbn [map]. constructor; [exact (SMONO _ _ _ _ _ (INL _ _) S1')|].
      eapply Forall2_impl; [|exact G2]. intros x s0 Hx.
      exact (SMONO _ _ _ _ _ (INR _ _) Hx). }
    apply Spec.base_decide_sound.pa_cons.
    + exact (PMONO _ _ _ _ _ (INL _ _) P1).
    + exact (AMONO _ _ _ _ _ (INR _ _) Q).
Qed.

Lemma s10c_core_same : forall t, s10c_P t.
Proof.
  pose proof HJ as (Hsch & Hwf & HdJ & HsatJ & HtaJ & HdlJ).
  pose proof Hf as (Hsrc & _ & _ & Hsk & _).
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 GenJ SkJ Obj s10c_P
            _ _ _ _ _ _ _); unfold s10c_P.
  - (* variable *)
    intros x ty H. unfold Spec.base_instance_check.ic_has_sort in H.
    inversion H; subst.
    match goal with Hm : Spec.base_term_type.maps_to [] _ _ |- _ =>
      destruct Hm as (l1 & l2 & E & _); destruct l1; discriminate E end.
  - (* function symbol *)
    intros g args HF ty H. unfold Spec.base_instance_check.ic_has_sort in H.
    inversion H as [| | |g0 args0 dom cod Hm H2 Hsd| | | |]; subst.
    destruct (s10c_list g args dom HF H2)
      as (ws & ys & eys & ws' & D & F1 & F2 & F3 & F4 & HA & G1 & G2 & Q).
    pose proof (s10c_syms _ _ Hm) as Hl.
    pose proof (Proofs.pi_universal_nodup_evalsound.sod_sym V Ty Sym En1 Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec IP D g dom ty ws Hl G1) as S1.
    pose proof (Proofs.pi_universal_nodup_evalsound.sod_sym V Ty Sym En1 Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec IP D g dom ty ws' Hl G2) as S2.
    exists (Spec.base_term.t_sym g ws), (Spec.base_term.t_sym g ys),
      (Spec.base_term.t_sym g eys), (Spec.base_term.t_sym g ws').
    split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|].
    exists D. split; [exact HA|]. split; [exact S1|]. split; [exact S2|].
    eapply Spec.base_decide_sound.pv_sym; [intros ? ? []|exact Q|exact S1|exact S2].
  - (* attribute *)
    intros a arg _ ty H. unfold Spec.base_instance_check.ic_has_sort in H.
    inversion H as [| | | |a0 arg0 en ty0 Hm Harg Hsd| | |]; subst.
    pose proof (Proofs.pi_universal_nodup_s10.s10_path_of_has_sort V Ty Sym En1 Fk1 Att1 En2
      Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test Fk2_eq_dec En2_eq_dec M JP arg Hsch en Harg)
      as Parg.
    pose proof (Proofs.pi_universal_nodup_s10.s10_path_sort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      Obj_eq_dec En2_eq_dec M JP _ _ Hsch Parg) as Sarg.
    pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ
      SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdJ HsatJ) as HPJ.
    destruct HPJ as (HN & HR & HNf & _).
    destruct (HNf en arg Sarg) as (x & r & Hnf & Hrow & _).
    assert (Hx : Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT arg = Some x).
    { rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf. exact Hnf. }
    assert (Hen : In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M))).
    { rewrite <- Hsch. exact (s10c_en_declared arg en Harg). }
    assert (Hatt : In (a, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                                 (Spec.base_mapping.map_dst M) en)).
    { unfold Spec.base_talg.atts_from. apply in_map_iff. exists (a, (en, ty)).
      split; [reflexivity|]. apply filter_In. split.
      - apply Proofs.base_term_type.maps_to_in.
        apply Proofs.pi_universal_nodup_onto.puo_maps_to_first_keys.
        rewrite <- Hsch. exact Hm.
      - cbn [fst snd]. destruct (En2_eq_dec en en) as [_|n]; [reflexivity|].
        exfalso. exact (n eq_refl). }
    destruct (Proofs.delta_null_types.delta_null_types_gen_proof V Ty Sym En1 Fk1 Att1
                En2 Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                SkJ_eq_dec Obj_eq_dec M _ _ JT JA DJ HtaJ HdlJ) as (_ & H2J & _).
    destruct (H2J en x a ty Hen
                (Proofs.pi_universal_nodup_s08.s08_in_sat_en En2_eq_dec _ _ _ _ Hrow) Hatt)
      as (HmJ & _).
    destruct (s10c_att_leaf a arg en x ty Parg Hx HmJ) as (u1 & u2 & E1 & Eimg & Hpic).
    destruct (Hsk _ _ HmJ) as (u & Hu & Hsrt).
    rewrite Hu in Eimg. injection Eimg as <-.
    exists u1, (Spec.base_term.t_sk (inr (x, a))), (Spec.base_term.t_sk (inr (x, a))), u.
    split; [exact E1|].
    split; [cbn [Spec.base_talg.trans_x]; rewrite Hx; reflexivity|].
    split; [reflexivity|].
    split; [cbn [Spec.base_transform.tf_apply]; rewrite Hu; reflexivity|].
    exact (s10c_same_of_pic ty u1 u Hpic Hsrt).
  - (* foreign key: not of a type sort *)
    intros k arg _ ty H. unfold Spec.base_instance_check.ic_has_sort in H. inversion H.
  - (* generator: not of a type sort *)
    intros g ty H. unfold Spec.base_instance_check.ic_has_sort in H. inversion H.
  - (* labelled null *)
    intros s ty H. unfold Spec.base_instance_check.ic_has_sort in H.
    inversion H as [| | | | | | |s0 ty0 Hm Hsd]; subst.
    destruct (s10c_sk_leaf s ty Hm) as (A & E1 & Etf & Hpic).
    assert (HmD : Spec.base_term_type.maps_to
      (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inl s) ty).
    { eapply Proofs.pi_universal_nodup_onto.pun_D_inl_maps; [exact HJ|exact Hm]. }
    destruct (Hsk _ _ HmD) as (u & Hu & Hsrt).
    cbn [Spec.base_transform.tf_apply] in Etf. rewrite Hu in Etf. injection Etf as <-.
    exists u, (Spec.base_term.t_sk (inl s)), (Spec.base_term.t_sk (inl s)), u.
    split; [exact E1|]. split; [reflexivity|]. split; [reflexivity|].
    split; [cbn [Spec.base_transform.tf_apply]; rewrite Hu; reflexivity|].
    exact (s10c_same_of_pic ty u u Hpic Hsrt).
  - (* external value *)
    intros c ty0 ty H. unfold Spec.base_instance_check.ic_has_sort in H.
    inversion H as [| |c0 ty1 cl Hc Ho Hsd| | | | |]; subst.
    exists (Spec.base_term.t_obj c ty), (Spec.base_term.t_obj c ty),
      (Spec.base_term.t_obj c ty), (Spec.base_term.t_obj c ty).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|].
    assert (HA : ACC [(c, ty)]).
    { intros p [<-|[]].
      eapply Proofs.pi_universal_nodup_evalsound.acc_of; [exact Hc|exact Ho|].
      exact (s10c_sorts ty Hsd). }
    pose proof (Proofs.pi_universal_nodup_evalsound.sod_obj V Ty Sym En1 Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec IP [(c, ty)] c ty (or_introl eq_refl)) as So.
    exists [(c, ty)]. split; [exact HA|]. split; [exact So|]. split; [exact So|].
    eapply Spec.base_decide_sound.pv_refl; [intros ? ? []|exact So].
Qed.

Lemma s10c_core_proof : s10c_core.
Proof.
  intros t ty H.
  destruct (s10c_core_same t ty H) as (A & y & ey & B & E1 & E2 & E3 & E4 & S).
  exists A, y, ey, B. split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
  split; [exact E4|]. exact (s10c_pic_of_same ty A B S).
Qed.

End Core.

(* ------------------------------------------------------------------ *)
(* s10_HE_ty and the step pun_step_onto_HE.                            *)
(* ------------------------------------------------------------------ *)
Lemma s10_HE_ty_proof : Proofs.pi_universal_nodup_s10.s10_HE_ty.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f hg e Henum Hpi Hn1 Hn2 HJ Hf HB He Hty.
  exact (s10c_HE_of_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec M IP o dJ fuelJ JP JT JA DJ f hg HJ Hf
    (s10c_core_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
       obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
       Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f hg Henum Hpi Hn1
       Hn2 HJ Hf HB)
    e He Hty).
Qed.

Definition pun_step_onto_HE_proof : Proofs.pi_universal_nodup_iface.pun_step_onto_HE :=
  Proofs.pi_universal_nodup_s10.pun_step_onto_HE_of_ty s10_HE_ty_proof.

Print Assumptions s10c_rows_eq.
Print Assumptions s10c_att_leaf.
Print Assumptions s10c_HE_of_core.
Print Assumptions s10c_sk_leaf.
Print Assumptions s10c_core_proof.
Print Assumptions s10_HE_ty_proof.
Print Assumptions pun_step_onto_HE_proof.
