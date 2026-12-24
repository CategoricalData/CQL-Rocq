(* rdec_sh_n_att_of (piece rel-delta-eq-eval).
   The piece is proved from one explicit gap, rdec_nao_wsort: the value
   w that the att step returns has JA-sort ty. Everything else is done. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct.
From CqlCoq Require Spec.base_term_type Spec.base_schema_check
  Spec.base_instance_check Spec.base_mapping Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_query Spec.pi_coquery
  Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check Spec.pi_universal
  Spec.eval_id_law Spec.rel_delta_eq_eval Spec.declare_monotone.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface
  Proofs.rel_delta_eq_eval_cv_presents
  Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.eval_id_law_c4_onto Proofs.dpf_l_sort_a Proofs.declare_monotone
  Proofs.pu_eq_with_trans Proofs.base_saturate
  Proofs.eval_coeval_id_presents_two Proofs.base_decide_sound.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* The gap: w, the value of an attribute in the delta view, has the
   attribute's type as a JA term. *)
Definition rdec_nao_wsort : Prop :=
  forall (TE IM OK OV NM RT OX : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
         (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
         (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
         (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
         (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
         (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
         (OX_eq_dec : forall x y : OX, {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (F : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IJ : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : talg V Ty Sym Sk Att2 Obj)
         (gen_name sk_name : nat -> V)
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuelY : nat)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (o : diverge_opts)
         (d : decider V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj
                (collage V Ty En1 Sym Fk1 Att1
                   (Spec.eval_coeval_pres.ce_gen V En2)
                   (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (XJ XQ : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
         (out : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                  Att2 Sk Obj),
    let S := Spec.base_mapping.map_src F in
    let T := Spec.base_mapping.map_dst F in
    let GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec in
    let KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
                Att2_eq_dec in
    let P := Spec.eval_coeval.cv_out_pres out in
    let CT := Spec.eval_coeval.cv_out_tables out in
    (* S and T are well-formed schemas over one typeside *)
    Spec.base_schema_check.sch_wf java_tys obj_test S ->
    Spec.base_schema_check.sch_wf java_tys obj_test T ->
    Spec.base_schema.sch_ts S = Spec.base_schema.sch_ts T ->
    (* S lists each entity name once *)
    List.NoDup (Spec.base_schema.sch_ens S) ->
    (* F is a well-formed mapping that respects S's equations *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var F ->
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (col_to_kb (sch_collage T))
           c l2 r2)
      F ->
    (* J: a well-formed presentation on T, saturated with a decider that
       answers rightly, and its type algebra *)
    inst_sch IJ = T ->
    Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
    (exists Z qz,
       sat_en_collage T (inst_collage IJ) = run_ok Z
       /\ dJ fuelJ Z = built_ok qz
       /\ Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
            (Spec.base_saturate_correct.col_theory Z) qz) ->
    saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec dJ fuelJ IJ = run_ok JT ->
    talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T (inst_collage IJ) JT = ta_ok JA ->
    (* toCoQuery F: one-to-one names with disjoint ranges, a decider for
       the y(e) whose built answers are right *)
    (forall n m, gen_name n = gen_name m -> n = m) ->
    (forall n m, sk_name n = sk_name m -> n = m) ->
    (forall n m, gen_name n <> sk_name m) ->
    (forall Z qy,
       dY fuelY Z = built_ok qy ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec
         empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qy) ->
    Spec.pi_coquery.to_coquery V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      dY fuelY F
    = Spec.pi_coquery.cq_ok Q ->
    (* co-eval of Q on J finishes *)
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast
      XJ XQ T JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    (* co-eval's decider answers rightly on the collage it was built for *)
    (forall Z qc,
       sat_en_collage S (Spec.eval_coeval.cv_out_col out) = run_ok Z ->
       d fuel Z = built_ok qc ->
       Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec
         (Spec.base_saturate_correct.col_theory Z) qc) ->
    forall dl : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj,
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      F JT JA
    = Spec.delta_inst.dl_ok dl ->
    let v1 := Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl in
    let js := Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
                T JA P in
    let asort := Spec.eval_id_law.eil_talg_sort java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JA js in
    forall a e ty l r w,
      key_lookup Att1_eq_dec a (Spec.base_schema.sch_atts S) = Some (e, ty) ->
      Spec.eval_id_law.eil_rows v1 e = Some l -> In r l ->
      Spec.eval_id_law.eil_att v1 r a = Some w ->
      asort w = Some (inl ty).


(* Lemma A: an entity sort in the declared theory is one in the base. *)
Section EntDown.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Notation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma ent_down (X : collage V Ty En Sym Fk Att Gen Sk Obj)
      (L : list (Obj * Ty)) (t : term V Ty Sym Fk Att Gen Sk Obj) (e : En) :
    KS (kb_syms_of (Spec.pi_inst.pi_declare X L)) [] t = Some (inr e) ->
    KS (kb_syms_of X) [] t = Some (inr e).
  Proof.
    revert e. induction t as [x|f args|a u IH|k u IH|g|s|o ty]; intros e H.
    - cbn in H. discriminate H.
    - apply ks_sym_iff in H as [ss [Hs _]].
      rewrite sym_lk in Hs. destruct (key_lookup Sym_eq_dec f _) as [[a b]|];
        cbn in Hs; [|discriminate]. inversion Hs.
    - apply ks_att_inv in H as [s0 [Hs _]].
      rewrite att_lk in Hs. destruct (key_lookup Att_eq_dec a _) as [[a1 b]|];
        cbn in Hs; [|discriminate]. inversion Hs.
    - apply ks_fk_inv in H as [s0 [Hs Hu]].
      rewrite fk_lk in Hs. cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_fks] in Hs.
      destruct (key_lookup Fk_eq_dec k (col_fks X)) as [[e1 e2]|] eqn:Hk;
        cbn in Hs; [|discriminate].
      inversion Hs; subst.
      eapply ks_fk_intro; [|apply (IH e1); exact Hu].
      rewrite fk_lk, Hk. reflexivity.
    - apply ks_gen_iff in H. rewrite gen_lk in H.
      cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_gens] in H.
      apply ks_gen_iff. rewrite gen_lk.
      destruct (key_lookup Gen_eq_dec g (col_gens X)) as [e1|]; cbn in H |- *;
        [|discriminate]. exact H.
    - apply ks_sk_iff in H. rewrite sk_lk in H.
      destruct (key_lookup Sk_eq_dec s _) as [b|]; cbn in H; [|discriminate].
      inversion H.
    - apply ks_obj_iff in H.
      destruct (obj_lk_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [E _].
      injection E as E. discriminate E.
  Qed.

  Lemma att_sort_intro (X : collage V Ty En Sym Fk Att Gen Sk Obj)
      (a : Att) (u : term V Ty Sym Fk Att Gen Sk Obj) (e : En) (ty : Ty) :
    key_lookup Att_eq_dec a (col_atts X) = Some (e, ty) ->
    KS (kb_syms_of X) [] u = Some (inr e) ->
    KS (kb_syms_of X) [] (t_att a u) = Some (inl ty).
  Proof.
    intros Hk Hu. eapply ks_att_intro; [|exact Hu].
    rewrite att_lk, Hk. reflexivity.
  Qed.
End EntDown.

Theorem rdec_nao_wsort_imp :
  rdec_nao_wsort -> Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_att_of.
Proof.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_n_att_of.
  intros Gap Hdok Honto Hatt.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd.
  intros a t ty Hps.
  destruct (Hdok TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as [dl Hdl].
  destruct (rdec_step_presents_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA
    gen_name sk_name dY fuelY Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as [_ [HPS [_ Hends]]].
  specialize (Honto TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl) as Honto.
  specialize (Hatt TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl) as Hatt.
  specialize (Gap TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl) as Gap.
  cbv zeta in Honto, Hatt, Gap.
  unfold Spec.eval_id_law.eil_pres_sort, Spec.pi_universal.pu_sort_with in Hps.
  rewrite Proofs.declare_monotone.dm_pu_th in Hps.
  unfold Spec.base_decide_sound.sort_of in Hps.
  apply ks_att_inv in Hps.
  destruct Hps as [s0 [Hsl Hs0]].
  cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hsl, Hs0.
  rewrite att_lk in Hsl.
  change (col_atts (Spec.pi_inst.pi_declare _ _)) with (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out))) in Hsl.
  change (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out))) with (sch_atts (inst_sch (Spec.eval_coeval.cv_out_pres out))) in Hsl.
  rewrite HPS in Hsl.
  destruct (key_lookup Att1_eq_dec a (sch_atts (Spec.base_mapping.map_src F)))
    as [[e0 ty0]|] eqn:Hk; cbn in Hsl; [|discriminate Hsl].
  inversion Hsl; subst.
  assert (Hs0' := Hs0).
  apply ent_down in Hs0.
  pose proof (Hends a e0 ty (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ Hk))
    as He.
  destruct (Honto e0 t He Hs0) as [l [r [gg [Hl [Hr [Hg Hpp]]]]]].
  destruct (Hatt a e0 ty l r gg Hk Hl Hr Hg) as [w [Hw Hpeq]].
  exists w. split.
  - exact (Gap a e0 ty l r w Hk Hl Hr Hw).
  - assert (Hk' : key_lookup Att1_eq_dec a
        (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out)))
        = Some (e0, ty)).
    { change (col_atts (inst_collage (Spec.eval_coeval.cv_out_pres out)))
        with (sch_atts (inst_sch (Spec.eval_coeval.cv_out_pres out))).
      rewrite HPS. exact Hk. }
    pose proof (Proofs.base_decide_sound.provable_well_sorted_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpp) as [_ [s1 [Hs1 Hs2]]].
    assert (Hs3 : s1 = inr e0).
    { unfold Spec.base_decide_sound.sort_of in Hs1.
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hs1.
      rewrite Hs0 in Hs1. congruence. }
    subst s1.
    assert (H1 : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec)
      Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (t_att a t) (t_att a (t_gen gg))).
    { eapply pv_att with (s := inl ty); [exact Hpp| |].
      - eapply att_sort_intro; [exact Hk'|exact Hs0].
      - eapply att_sort_intro; [exact Hk'|exact Hs2]. }
    assert (H2 : Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec
         Att2_eq_dec)
      Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      (t_att a t) (t_att a (t_gen gg))).
    { unfold Spec.pi_universal.pu_eq_with.
      pose proof Proofs.declare_monotone.declare_monotone_th_with_provable_proof
        as D.
      unfold Spec.declare_monotone.declare_monotone_th_with_provable in D.
      eapply D with (js1 := []) (ts1 := []).
      - intros p Hp. unfold Spec.declare_monotone.dm_declared,
          Spec.pi_universal.pu_term_values in Hp. cbn in Hp. destruct Hp.
      - exact H1. }
    refine (Proofs.pu_eq_with_trans.pu_eq_with_trans_in_proof _ _ _ _ _ _ _ _ _ _
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      _ _ Obj_eq_dec En1_eq_dec (Spec.eval_coeval.cv_out_pres out)
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      (Spec.eval_id_law.eil_shared_values java_tys obj_test Ty_eq_dec
         (Spec.base_mapping.map_dst F) JA (Spec.eval_coeval.cv_out_pres out))
      [t_att a t; Spec.rel_delta_eq_eval.rde_up w] (t_att a t)
      (t_att a (t_gen gg)) (Spec.rel_delta_eq_eval.rde_up w) _ H2 Hpeq).
    intros p Hp. unfold Spec.declare_monotone.dm_declared,
      Spec.pi_universal.pu_term_values in *.
    apply in_app_or in Hp. apply in_or_app.
    destruct Hp as [Hp|Hp]; [left; exact Hp|right].
    apply filter_In in Hp. destruct Hp as [Hp Ha']. apply filter_In.
    split; [|exact Ha'].
    apply in_flat_map in Hp. destruct Hp as (t0 & Ht & Hpt).
    apply in_flat_map. exists t0. split; [|exact Hpt].
    cbn in Ht. destruct Ht as [<-|[<-|[<-|[]]]].
    + left. reflexivity.
    + cbn in Hpt. destruct Hpt.
    + right. left. reflexivity.
Qed.

Print Assumptions rdec_nao_wsort_imp.
