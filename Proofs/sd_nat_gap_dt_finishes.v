(* Gap G1 of sd-natural: Delta_M of a valid transform
   finishes.  Proves Proofs.sd_gaps.sdg_dt_finishes.

   Helpers (prefix sdng1_):
     sdng1_dt_map      dt_map finishes when f finishes on every element;
     sdng1_sym_shape, sdng1_att_shape, sdng1_sk_shape, sdng1_fk_shape,
     sdng1_gen_shape   what an entry of a collage's symbol table for a
                       given head looks like;
     sdng1_dt_tf       dt_trans0 finishing agrees with tf_apply;
     sdng1_first_maps  an entry of first_keys is where the list maps;
     sdng1_intoY       delta_intoY finishes on every type-sorted ground
                       term of a collage, given that its nulls and
                       attribute values are generators of the type
                       algebra and its entity terms have rows. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform Spec.delta_inst.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.base_decide_cong Spec.sd_natural
  Spec.talg_gens_exact Spec.delta_trans Spec.base_schema_check
  Spec.sigma_tables Spec.base_decide_free.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.base_talg
  Proofs.delta_functor Proofs.delta_inst_valid Proofs.talg_gens_exact
  Proofs.sigma_pointwise Proofs.talg_nf_sorts
  Proofs.map_trans_respects_tables Proofs.sd_tri_gap_dt_gens
  Proofs.sd_gaps.

Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sdng1_dt_map
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj X Y : Type}
    (f : X -> Spec.delta_trans.delta_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen1 Sk1 Gen2 Sk2 Obj Y) (l : list X) :
  (forall a, In a l -> exists b, f a = Spec.delta_trans.dtr_ok b) ->
  exists bs, Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
               Gen1 Sk1 Gen2 Sk2 Obj f l = Spec.delta_trans.dtr_ok bs.
Proof.
  induction l as [|a l IH]; intros H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct IH as [bs Hbs].
    { intros a' Ha'. apply H. right. exact Ha'. }
    exists (b :: bs). cbn [Spec.delta_trans.dt_map]. rewrite Hb, Hbs.
    reflexivity.
Qed.

Section sdng1_Shapes.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.

  Lemma sdng1_sym_shape f ss r :
    In (h_sym Ty Sym Fk Att Gen Sk Obj f, (ss, r)) (Spec.base_decide_free.kb_syms (col_to_kb C)) ->
    exists d c, ss = map inl d /\ r = inl c.
  Proof.
    intros H.
    cbn [col_to_kb Spec.base_decide_free.kb_syms] in H; unfold kb_syms_of in H.
    rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq Hin]]; inversion Heq; subst.
    eexists; eexists; split; reflexivity.
  Qed.

  Lemma sdng1_att_shape a ss r :
    In (h_att Ty Sym Fk Att Gen Sk Obj a, (ss, r)) (Spec.base_decide_free.kb_syms (col_to_kb C)) ->
    exists en ty, ss = [inr en] /\ r = inl ty /\ In (a, (en, ty)) (col_atts C).
  Proof.
    intros H.
    cbn [col_to_kb Spec.base_decide_free.kb_syms] in H; unfold kb_syms_of in H.
    rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq Hin]]; inversion Heq; subst.
    destruct p as [a0 [e0 t0]]. cbn [fst snd].
    exists e0, t0. split; [reflexivity|split; [reflexivity|exact Hin]].
  Qed.

  Lemma sdng1_sk_shape s ss r :
    In (h_sk Ty Sym Fk Att Gen Sk Obj s, (ss, r)) (Spec.base_decide_free.kb_syms (col_to_kb C)) ->
    exists ty, r = inl ty /\ In (s, ty) (col_sks C).
  Proof.
    intros H.
    cbn [col_to_kb Spec.base_decide_free.kb_syms] in H; unfold kb_syms_of in H.
    rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq Hin]]; inversion Heq; subst.
    destruct p as [s0 t0]. cbn [fst snd].
    exists t0. split; [reflexivity|exact Hin].
  Qed.

  Lemma sdng1_fk_shape k ss r :
    In (h_fk Ty Sym Fk Att Gen Sk Obj k, (ss, r)) (Spec.base_decide_free.kb_syms (col_to_kb C)) ->
    exists e, r = inr e.
  Proof.
    intros H.
    cbn [col_to_kb Spec.base_decide_free.kb_syms] in H; unfold kb_syms_of in H.
    rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq Hin]]; inversion Heq; subst.
    eexists; reflexivity.
  Qed.

  Lemma sdng1_gen_shape g ss r :
    In (h_gen Ty Sym Fk Att Gen Sk Obj g, (ss, r)) (Spec.base_decide_free.kb_syms (col_to_kb C)) ->
    exists e, r = inr e.
  Proof.
    intros H.
    cbn [col_to_kb Spec.base_decide_free.kb_syms] in H; unfold kb_syms_of in H.
    rewrite !in_app_iff in H.
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
      kb_gen_entries, kb_sk_entries in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      apply in_map_iff in H; destruct H as [p [Heq Hin]]; inversion Heq; subst.
    eexists; reflexivity.
  Qed.
End sdng1_Shapes.

(* delta_intoY finishes on every type-sorted ground term of a collage C,
   when C's labelled nulls are generators of the type algebra A, its
   attribute values on rows are too, and its entity-sorted terms have
   rows in J. *)
Section sdng1_IntoY.
  Variables V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.
  Variable C : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable J : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.

  Local Abbreviation ksort :=
    (Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End
       (Spec.base_decide_free.kb_syms (col_to_kb C)) []).
  Local Abbreviation ITY :=
    (delta_intoY V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj
       Fkd Attd Gend Skd A J).
  Local Abbreviation GOY :=
    (Proofs.delta_inst_valid.goY V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj
       Fkd Attd Gend Skd J A).

  Variable Hsk : forall s ty, In (s, ty) (col_sks C) ->
    exists ty', In (inl s, ty') (talg_sks A).
  Variable Hatt : forall a en ty z, In (a, (en, ty)) (col_atts C) ->
    In z (sat_en End J en) -> exists ty', In (inr (z, a), ty') (talg_sks A).
  Variable Hnf : forall u en, ksort u = Some (inr en) ->
    exists z, talg_nf Fkd Gend J u = Some z /\ In z (sat_en End J en).

  Lemma sdng1_intoY : forall b ty, ksort b = Some (inl ty) ->
    exists v, ITY b = dl_ok v.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              _ _ _ _ _ _ _ _).
    - intros x ty H. cbn in H. discriminate H.
    - intros f args IH ty H.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [Hl HF]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (sdng1_sym_shape C f ss (inl ty) Hl) as [d [c [Ess _]]].
      subst ss.
      assert (G : forall d0,
        Forall2 (fun a x => ksort a = Some x) args (map inl d0) ->
        exists vs, GOY args = dl_ok vs).
      { clear H HF. induction IH as [|u us Hu IHus IHrec]; intros d0 HF0.
        - exists []. reflexivity.
        - destruct d0 as [|t0 d0]; cbn [map] in HF0;
            inversion HF0 as [|a0 b0 l0 l0' Hab Hrest]; subst.
          destruct (Hu t0 Hab) as [v Hv].
          destruct (IHrec d0 Hrest) as [vs Hvs].
          exists (v :: vs).
          rewrite Proofs.delta_inst_valid.goY_cons, Hv. cbn [dl_bind].
          rewrite Hvs. reflexivity. }
      destruct (G d HF) as [vs Hvs].
      exists (t_sym f vs).
      rewrite Proofs.delta_inst_valid.ITY_sym, Hvs. reflexivity.
    - intros a arg _ ty H.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s0 [Hl Hs0]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (sdng1_att_shape C a [s0] (inl ty) Hl)
        as [en [ty' [Es [_ Hin]]]].
      injection Es as ->.
      destruct (Hnf arg en Hs0) as [z [Hz Hzin]].
      destruct (Hatt a en ty' z Hin Hzin) as [ty2 Hmem].
      exists (t_sk (inr (z, a))).
      cbn [delta_intoY]. rewrite Hz. cbn [dl_of_option dl_bind].
      unfold talg_att_value.
      rewrite (proj2 (Proofs.base_talg.talg_gen_mem_iff Attd Skd _ _)
                 (ex_intro _ ty2 Hmem)).
      reflexivity.
    - intros k arg _ ty H.
      destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s0 [Hl _]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (sdng1_fk_shape C k _ _ Hl) as [e Ee]. discriminate Ee.
    - intros g ty H.
      cbn [Spec.base_decide_cong.kb_sort] in H.
      match type of H with
      | context [match ?m with _ => _ end] => destruct m as [[ss r]|] eqn:E
      end; [|discriminate H].
      destruct ss; [|discriminate H]. injection H as ->.
      apply Proofs.map_trans_respects_tables.lk_in in E.
      destruct (sdng1_gen_shape C g _ _ E) as [e Ee]. discriminate Ee.
    - intros s ty H.
      cbn [Spec.base_decide_cong.kb_sort] in H.
      match type of H with
      | context [match ?m with _ => _ end] => destruct m as [[ss r]|] eqn:E
      end; [|discriminate H].
      destruct ss; [|discriminate H]. injection H as ->.
      apply Proofs.map_trans_respects_tables.lk_in in E.
      destruct (sdng1_sk_shape C s _ _ E) as [ty' [Ety Hin]].
      destruct (Hsk s ty' Hin) as [ty2 Hmem].
      exists (t_sk (inl s)).
      cbn [delta_intoY]. unfold talg_sk_value.
      rewrite (proj2 (Proofs.base_talg.talg_gen_mem_iff Attd Skd _ _)
                 (ex_intro _ ty2 Hmem)).
      reflexivity.
    - intros o ty0 ty _. exists (t_obj o ty0). reflexivity.
  Qed.
End sdng1_IntoY.

(* dt_trans0 finishing gives tf_apply's answer. *)
Lemma sdng1_dt_tf (En1 Fk1 Att1 : Type)
    {V Ty Sym En Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1d : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1d : forall x y : Sk1, {x = y} + {x <> y})
    (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (a : term V Ty Sym Fk Att Gen1 Sk1 Obj) b :
  Spec.delta_trans.dt_trans0 V Ty Sym En1 Fk1 Att1 En Fk Att
    Gen1 Sk1 Gen2 Sk2 Obj Gen1d h a = Spec.delta_trans.dtr_ok b ->
  Spec.base_transform.tf_apply Gen1d Sk1d h a = inl b.
Proof.
  revert b. induction a as [v|f0 args|at0 u0 IHu0|kf u IHu|g|sk0|o0 ty0];
    intros b H; cbn [Spec.delta_trans.dt_trans0] in H; try discriminate H.
  - destruct (Spec.delta_trans.dt_trans0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h u)
      as [u'|w] eqn:Eu; cbn [Spec.delta_trans.dt_bind] in H; [|discriminate H].
    injection H as <-. cbn [Spec.base_transform.tf_apply].
    rewrite (IHu u' eq_refl). reflexivity.
  - cbn [Spec.base_transform.tf_apply].
    destruct (Spec.base_transform.tf_gen_img Gen1d h g) as [u|];
      [|discriminate H].
    injection H as <-. reflexivity.
Qed.

Lemma sdg_dt_finishes_proof : Proofs.sd_gaps.sdg_dt_finishes.
Proof.
  unfold Proofs.sd_gaps.sdg_dt_finishes.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec java_tys obj_test fk_var M t J1 A1 J2 A2 Z1 Z2
    o1 o2 HMok Hs1 Hs2 HJ1 HJ2 Hval HZ1 HZ2 HA1 HA2 Hd1 Hd2.
  destruct HMok as [_ [Hwf2 _]].
  destruct Hwf2 as [_ [_ [Hka [Hatts _]]]].
  destruct Hval as [[Htg Hts] [_ [Hgs [Hss _]]]].
  destruct HJ1 as [J1Nd [J1Row [J1Nf _]]].
  destruct HJ2 as [J2Nd [J2Row [J2Nf _]]].
  assert (EZ1 : col_sks Z1 = inst_sks (Spec.base_transform.tf_src t))
    by (destruct HZ1 as [E|E]; subst Z1; reflexivity).
  assert (EZ2 : col_sks Z2 = inst_sks (Spec.base_transform.tf_dst t))
    by (destruct HZ2 as [E|E]; subst Z2; reflexivity).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ Hd1)
    as [E1g E1s].
  (* the chain hypotheses *)
  assert (Hfks : col_fks (inst_collage (Spec.base_transform.tf_src t))
                 = col_fks (inst_collage (Spec.base_transform.tf_dst t))).
  { cbn [inst_collage col_fks sch_collage]. rewrite Hs1, Hs2. reflexivity. }
  assert (Hgen : forall g e,
      assoc_lookup Gen1_eq_dec g
        (col_gens (inst_collage (Spec.base_transform.tf_src t))) = Some e ->
      exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec t g = Some u /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
          Obj_eq_dec En2_eq_dec (Spec.base_transform.tf_dst t) e u).
  { intros g e Hge.
    cbn [inst_collage col_gens sch_collage app] in Hge.
    pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                         _ _ Gen1_eq_dec _ _ _) Hge) as Hm.
    destruct (Htg g (ex_intro _ e (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in
                                     _ _ _ _ Hge))) as [u Hu].
    exists u. split; [exact Hu|].
    exact (Hgs g e u Hm Hu). }
  pose proof (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
                _ _ t Hfks Hgen) as Chain.
  (* generators *)
  assert (Hgens : exists gs,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj
      (Spec.delta_trans.delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec t J1 J2)
      (inst_gens (Spec.delta_inst.dlo_pres o1))
    = Spec.delta_trans.dtr_ok gs).
  { apply sdng1_dt_map. intros [r en] Hp.
    rewrite E1g in Hp.
    destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ r en Hd1)
                Hp)
      as [_ [en2 [x [_ [Hx Er]]]]].
    subst r.
    apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hx.
    destruct Hx as [a Ha].
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ J1Nd Ha) as Hrepr.
    destruct (Chain a en2 (J1Row _ _ _ Ha)) as [b [Hb Hpb]].
    destruct (J2Nf en2 b Hpb) as [y [ry [Hy _]]].
    exists ((en, x), t_gen (en, y)).
    unfold Spec.delta_trans.delta_trans_gen. cbn [fst snd].
    rewrite Hrepr.
    cbn [Spec.delta_inst.dl_of_option Spec.delta_trans.dt_of_src
         Spec.delta_trans.dt_bind].
    rewrite Hb. cbn [Spec.delta_trans.dt_bind].
    rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hy. reflexivity. }
  (* labelled nulls *)
  assert (Hsks : exists ss,
    Spec.delta_trans.dt_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1
      Gen2 Sk2 Obj
      (Spec.delta_trans.delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
         Gen2_eq_dec Sk2_eq_dec t J1 J2 A2)
      (inst_sks (Spec.delta_inst.dlo_pres o1))
    = Spec.delta_trans.dtr_ok ss).
  { apply sdng1_dt_map. intros [y ty] Hp.
    rewrite E1s in Hp.
    destruct (Proofs.talg_gens_exact.talg_of_gens_exact_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA1) as [Hdecl _].
    pose proof (Hdecl _ _ Hp) as Hy.
    destruct y as [s|[x att]].
    - (* a labelled null of P1 *)
      destruct Hy as [_ Hkl]. rewrite EZ1 in Hkl.
      rewrite Proofs.talg_nf_sorts.tns_kl_al in Hkl.
      pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                           _ _ Sk1_eq_dec _ _ _) Hkl) as Hm.
      destruct (Hts s (ex_intro _ ty (Proofs.sd_tri_gap_dt_gens.sdg2_assoc_in
                                       _ _ _ _ Hkl))) as [v Hv].
      pose proof (Hss s ty v Hm Hv) as Hsv.
      unfold Spec.base_decide_sound.sort_of,
        Spec.base_saturate_correct.col_theory in Hsv.
      destruct (sdng1_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
                  (inst_collage (Spec.base_transform.tf_dst t)) J2 A2)
        with (b := v) (ty := ty) as [w Hw].
      + (* nulls of P2 *)
        intros s2 ty2 Hin.
        cbn [inst_collage col_sks sch_collage app] in Hin.
        destruct (Proofs.sigma_pointwise.pw_key_lookup_some Sk2_eq_dec _ _ _ Hin)
          as [ty3 Hk3].
        exists ty3.
        eapply Proofs.base_talg.talg_of_null_gens_proof; [exact HA2|].
        rewrite EZ2. exact (Proofs.talg_nf_sorts.tns_kl_first _ _ _ _ Hk3).
      + (* attribute values of P2 *)
        intros a en ty2 z Hin Hz.
        cbn [inst_collage col_atts sch_collage] in Hin. rewrite Hs2 in Hin.
        exists ty2.
        eapply Proofs.base_talg.talg_of_att_gens_proof; [exact HA2| | exact Hz |].
        * exact (proj2 (Hatts a en ty2 Hin)).
        * apply Proofs.talg_nf_sorts.tns_maps_first.
          exact (proj2 (Proofs.base_term_type.maps_to_iff_in_proof
                          _ _ Att2_eq_dec _ _ _ Hka) Hin).
      + (* entity terms of P2 *)
        intros u en Hu.
        destruct (J2Nf en u Hu) as [z [rz [Hz [Hzr _]]]].
        exists z. split.
        * rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf. exact Hz.
        * apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
          exists rz. exact Hzr.
      + exact Hsv.
      + eexists.
        unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
        cbn [Spec.delta_inst.delta_reprT Spec.delta_trans.dt_bind
             Spec.delta_trans.dt_of_src].
        cbn [Spec.base_transform.tf_apply]. rewrite Hv.
        rewrite Hw. cbn [Spec.delta_trans.dt_of_dst Spec.delta_trans.dt_bind].
        reflexivity.
    - (* an attribute value inr (x, att) of J1 *)
      destruct Hy as [en [Hen [Hx [Hatt _]]]].
      destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _) Hx)
        as [r Hrow].
      pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ J1Nd Hrow)
        as Hrepr.
      destruct (Chain r en (J1Row _ _ _ Hrow)) as [b [Hb Hpb]].
      pose proof (sdng1_dt_tf En1 Fk1 Att1 Gen1_eq_dec Sk1_eq_dec t r b Hb)
        as Hbt.
      destruct (J2Nf en b Hpb) as [z [rz [Hz [Hzr _]]]].
      assert (Hzin : In z (sat_en En2_eq_dec J2 en)).
      { apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
        exists rz. exact Hzr. }
      assert (Hz2 : In (inr (z, att), ty) (talg_sks A2)).
      { eapply Proofs.base_talg.talg_of_att_gens_proof;
          [exact HA2|exact Hen|exact Hzin|exact Hatt]. }
      assert (Hmem : talg_gen_mem Att2_eq_dec Sk2_eq_dec (inr (z, att))
                       (talg_sks A2) = true).
      { apply (proj2 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk2_eq_dec _ _)).
        exists ty. exact Hz2. }
      eexists.
      unfold Spec.delta_trans.delta_trans_sk. cbn [fst].
      cbn [Spec.delta_inst.delta_reprT]. rewrite Hrepr.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind
           Spec.delta_trans.dt_bind Spec.delta_trans.dt_of_src].
      cbn [Spec.base_transform.tf_apply]. rewrite Hbt.
      cbn [Spec.delta_inst.delta_intoY Spec.delta_inst.dl_of_option
           Spec.delta_inst.dl_bind].
      rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hz.
      cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind].
      unfold talg_att_value. rewrite Hmem.
      cbn. reflexivity. }
  destruct Hgens as [gs Hgs'].
  destruct Hsks as [ss Hss'].
  eexists.
  unfold Spec.delta_trans.delta_trans.
  rewrite Hd1, Hd2.
  cbn [Spec.delta_trans.dt_of_src Spec.delta_trans.dt_of_dst
       Spec.delta_trans.dt_bind].
  rewrite Hgs'. cbn [Spec.delta_trans.dt_bind].
  rewrite Hss'. cbn [Spec.delta_trans.dt_bind].
  reflexivity.
Qed.
