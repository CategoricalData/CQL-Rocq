(* Row rdec_sh_lits. Piece 1: the reduction to the literals
   of P's row equations (rdec_lits_rows, open). *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong
  Spec.base_typeside.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.rel_delta_eq_eval_cv_sh_iface Proofs.eval_id_law_c4_lits
  Proofs.eval_coeval_id_presents_one Proofs.eval_coeval Proofs.pi_coquery Proofs.eval_coeval_chain_pres.
Import Proofs.eval_id_law_c4_lits.
From CqlCoq Require Import Spec.base_schema_check Spec.base_instance_check.

Set Warnings "-register-all".

Definition rdec_lits_rows : Prop :=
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
    (* the let bindings *)
    forall (t : En2) (j : nat) (es : list (inst_eq V Ty Sym Fk1 Att1
               (Spec.eval_coeval_pres.ce_gen V En2)
               (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj)),
      Spec.eval_coeval_pres.ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
        Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec T JT JA Q t j
        = inl es ->
      forall e, In e es ->
      forall p, In p (term_objs (ieq_lhs e)) \/ In p (term_objs (ieq_rhs e)) ->
        Proofs.eval_id_law_c4_lits.accd Ty Obj Cls Ty_eq_dec java_tys obj_test
          (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts T))) p.

Lemma objs_ce_term_map {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Obj : Type}
    (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  term_objs (Spec.eval_coeval_pres.ce_term_map ff fa fg fs t) = term_objs t.
Proof.
  revert t.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    (fun t => term_objs (Spec.eval_coeval_pres.ce_term_map ff fa fg fs t)
              = term_objs t) _ _ _ _ _ _ _).
  - intros x. reflexivity.
  - intros f args HF. cbn [Spec.eval_coeval_pres.ce_term_map term_objs].
    induction args as [|u us IH]; [reflexivity|].
    inversion HF as [|u0 us0 Hu Hus]; subst. cbn [map flat_map].
    rewrite Hu. f_equal. exact (IH Hus).
  - intros a arg IH. cbn [Spec.eval_coeval_pres.ce_term_map term_objs]. exact IH.
  - intros k arg IH. cbn [Spec.eval_coeval_pres.ce_term_map term_objs]. exact IH.
  - intros g. reflexivity.
  - intros g. reflexivity.
  - intros o ty. reflexivity.
Qed.

Theorem rdec_sh_lits_cond :
  rdec_lits_rows -> Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_lits.
Proof.
  intros Hrows.
  unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_lits. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd.
  pose proof (Hrows TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out
    HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd)
    as Hrw.
  cbv zeta in Hrw.
  unfold Spec.pi_coquery.to_coquery in HQ.
  destruct (Proofs.pi_coquery.to_coquery_schemas_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
    Spec.pi_coquery.cq_max_term_size dY fuelY F java_tys obj_test Q
    (proj1 HwfS) (proj1 HwfT) HQ) as [Hqs _].
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Sk_eq_dec Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (Spec.base_mapping.map_dst F) JT JA Q out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcoe) as (P & C & T & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_tables] in *.
  pose proof (Proofs.eval_coeval_chain_pres.cep_sch V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ _ HP) as Hsch0.
  assert (Hsch : inst_sch P = Spec.base_mapping.map_src F)
    by (rewrite Hsch0; exact Hqs).
  assert (HwfT' := HwfT). rewrite <- HIS in HwfT'.
  assert (Hta : forall a b, In (a, b) (talg_eqs JA) ->
    forall p, In p (term_objs a) \/ In p (term_objs b) ->
      accd Ty Obj Cls Ty_eq_dec java_tys obj_test
        (sig_sorts (Spec.base_typeside.ts_sig
          (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst F)))) p).
  { rewrite <- HIS in HJA |- *.
    exact (talg_of_acc _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec JT _ _ _ _
      (fun e He _ p Hp => col_lits V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec
         java_tys obj_test IJ HwfT' HIwf e He p Hp)
      (sch_ok_wf V Ty En2 Sym Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Fk2_eq_dec
         Gen_eq_dec java_tys obj_test JT (inst_sch IJ) HwfT') HJA). }
  unfold Spec.eval_id_law.eil_shared_values. split.
  - intros p Hp. apply in_or_app. left.
    revert p Hp. apply incl_of_acc.
    intros e He p Hp.
    unfold inst_collage, sch_collage in He. simpl in He.
    apply in_app_or in He as [He|He].
    + apply in_map_iff in He as [e0 [<- He]].
      unfold ts_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      rewrite !ts_objs_lift in Hp.
      exact (ts_lits V Ty Sym Obj Cls Ty_eq_dec java_tys obj_test _ (proj1 HwfT) e0 He p Hp).
    + apply in_map_iff in He as [e0 [<- He]].
      apply in_map_iff in He as [[a b] [<- He]].
      exact (Hta a b He p Hp).
  - intros p Hp. apply in_or_app. right.
    revert p Hp. apply incl_of_acc.
    intros e He p Hp.
    assert (Hs : sig_sorts (col_sig (inst_collage P))
      = sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst F)))).
    { change (sig_sorts (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts (inst_sch P))) = sig_sorts (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst F)))).
      rewrite Hsch, HTS. reflexivity. }
    rewrite Hs.
    unfold inst_collage in He. cbn [col_eqs] in He.
    apply in_app_or in He as [He|He].
    + assert (HwfP : sch_wf java_tys obj_test (inst_sch P)) by (rewrite Hsch; exact HwfS).
      pose proof (sch_col_lits _ _ _ _ _ _ _ _ _ _ Ty_eq_dec java_tys obj_test
        (inst_sch P) HwfP e He p Hp) as H0.
      rewrite Hsch, HTS in H0. exact H0.
    + apply in_map_iff in He as [e0 [<- He]].
      unfold inst_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      destruct (Proofs.eval_coeval_chain_pres.cep_eqs_in V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec _ _ _ _ _ HP e0 He)
        as [Ht|(t & j & es & _ & _ & Hes & Hin)].
      * unfold Spec.eval_coeval_pres.ce_talg_eqs in Ht.
        apply in_flat_map in Ht as [[u w] [Huw He']].
        unfold Spec.eval_coeval_pres.ce_eq_if in He'.
        match type of He' with In _ (if ?b then _ else _) => destruct b end;
          [destruct He'|].
        destruct He' as [<-|[]].
        cbn [ieq_lhs ieq_rhs] in Hp.
        cbn [fst snd] in Hp. unfold Spec.eval_coeval_pres.ce_up in Hp. rewrite !objs_ce_term_map in Hp.
        exact (Hta u w Huw p Hp).
      * exact (Hrw t j es Hes e0 Hin p Hp).
Qed.

Print Assumptions rdec_sh_lits_cond.
