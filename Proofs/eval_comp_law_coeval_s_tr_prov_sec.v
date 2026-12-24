(* Helpers for ecl_cv_tr_prov.
   The binders of ecl_cv_tr_prov as section variables, with the context
   bundle and the premise ecl_cv_tr_sort as hypotheses.  Proved here:
   - cv_tr_prov_hfk: the foreign-key case of the induction;
   - cv_tr_prov_sec_main: the step's conclusion from the axiom case
     (cv_tr_prov_HAX: every ground instance of an equation of P2's
     collage, of an entity sort, is carried by TR to a provable equation
     of Pc). *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_transform
  Spec.base_transform_check Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural
  Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_chain
  Spec.eval_coeval_sat_presents Spec.prov_eq_transform_cong.
From CqlCoq Require Import Spec.base_decide_free Spec.base_decide_cong.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Proofs.eval_comp_law_coeval_s_sch
  Proofs.base_inst_model_sound_lookup
  Proofs.eval_comp_law_coeval_s_tr_prov_red
  Proofs.eval_comp_law_coeval_s_tr_prov_cong
  Proofs.eval_comp_law_coeval_s_tr_prov_fk.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma cv_tr_prov_key_assoc {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  key_lookup d k l = Spec.base_term_type.assoc_lookup d k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (d k k'); [reflexivity|exact IH].
Qed.

Section TRP.
  Context (TE IM OK OV NM RT OX : Type)
          (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
            : Type)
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
          (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
          (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
          (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
          (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
          (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
          (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
          (java_tys : list (Ty * Cls))
          (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
          (nm : nat -> V) (y : V)
          (ent1_cmp : V * En1 -> V * En1 -> comparison)
          (ent2_cmp : V * En2 -> V * En2 -> comparison)
          (entT_cmp : V * Ty -> V * Ty -> comparison)
          (hs_order : list V -> list V)
          (d_of1 : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                           (collage V Ty En1 Sym Fk1 Att1 V V Obj))
          (d_of2 : En3 -> decider V Ty En2 Sym Fk2 Att2 V V Obj
                           (collage V Ty En2 Sym Fk2 Att2 V V Obj))
          (qfuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
          (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
          (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
          (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
          (dJ : decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                 (collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
          (jfuel : nat)
          (IJ : inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
          (JT : sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
          (JA : talg V Ty Sym Sk Att3 Obj)
          (o : Spec.base_diverge_guard.diverge_opts) (fuel : nat)
          (reduction : Z) (require fast : bool)
          (dc : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
          (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
          (d1 : decider V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj
                 (collage V Ty En1 Sym Fk1 Att1
                    (Spec.eval_coeval_pres.ce_gen V En2)
                    (Spec.eval_coeval_pres.ce_sk V En2
                       (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj))
          (orderc order2 order1 : list nat)
          (XJc XQc XJ2 XQ2 XJ1 XQ1 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
          (oc : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En3
                 Att3 Sk Obj)
          (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
          (o1 : Spec.eval_coeval.coeval_tables_out V Ty Sym En1 Fk1 Att1 En2
                 Att2 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj).
  Hypothesis Hctx :
    ecl_cv_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1.
  Let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec.
  Let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec.
  Let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec.
  Let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec.
  Let Pc := Spec.eval_coeval.cv_out_pres oc.
  Let P2 := Spec.eval_coeval.cv_out_pres o2.
  Let P1 := Spec.eval_coeval.cv_out_pres o1.
  Let T2 := Spec.eval_coeval.cv_out_tables o2.
  Let F := ecl_cv_F Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2.
  Let TR := ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec
                En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2.
  Let B := ecl_cv_B Cls V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
               nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 T2.
  Let FH := Spec.base_transform.tf_apply G3D K3D
                (Spec.eval_coeval_chain.ccc_transform Pc P1 F).
  Let BH := Spec.base_transform.tf_apply G2D K2D
                (Spec.eval_coeval_chain.ccc_transform P1 Pc B).
  Let PROVc := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                   En1_eq_dec Pc.
  Let PROV1 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                   En1_eq_dec P1.
  Let PROV2 := Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                   En2_eq_dec P2.
  Let ENc := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec
                 En1_eq_dec Pc.
  Let EN1 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk1_eq_dec Att1_eq_dec G2D K2D Obj_eq_dec
                 En1_eq_dec P1.
  Let EN2 := Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                 Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec
                 En2_eq_dec P2.

  Hypothesis HTS : ecl_cv_tr_sort.

  Local Abbreviation GG := (Spec.eval_coeval_pres.ce_gen V En3).
  Local Abbreviation KK := (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3).
  Local Abbreviation th2 := (Spec.base_saturate_correct.col_theory (inst_collage P2)).
  Local Abbreviation thc := (Spec.base_saturate_correct.col_theory (inst_collage Pc)).
  Local Abbreviation SO2 := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec th2).
  Local Abbreviation SOc := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec thc).
  Local Abbreviation MORPH2 := (Spec.base_decide_sound.ctx_morphism V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec th2).

  Definition cv_tr_prov_Blk (e2 : En2) (u : V) (en : En1) : Prop :=
    exists b1, q_block_of En2_eq_dec Q1 e2 = Some b1 /\ In (u, inl en) (qb_from b1).

  Local Abbreviation Psi := (Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_Psi
    V Ty Sym Obj En2 Fk2 Att2 GG KK En1 Fk1 Att1 GG KK V_eq_dec Ty_eq_dec
    Sym_eq_dec Obj_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D En1_eq_dec thc TR
    cv_tr_prov_Blk).

  Lemma cv_tr_prov_sch2 : inst_sch P2 = q_dst Q1.
  Proof.
    exact (proj2 (proj2 (Proofs.eval_comp_law_coeval_s_sch.ecl_cv_sch_proof
      TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx))).
  Qed.

  Lemma cv_tr_prov_sec_sort : forall e2 r b1 u en,
    EN2 e2 r -> q_block_of En2_eq_dec Q1 e2 = Some b1 ->
    In (u, inl en) (qb_from b1) -> ENc en (TR r u).
  Proof.
    exact (HTS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx).
  Qed.

  Lemma cv_tr_prov_tr_fk k a u :
    TR (t_fk k a) u =
    match q_fk_of Fk2_eq_dec Q1 k with
    | Some c =>
        match Spec.base_term_type.assoc_lookup V_eq_dec u (qk_gens c) with
        | Some s => ecl_cv_subst (TR a) s
        | None => t_var u
        end
    | None => t_var u
    end.
  Proof. reflexivity. Qed.

  Lemma cv_tr_prov_hfk : forall k a a' s s0,
    SO2 [] (t_fk k a) = Some s -> SO2 [] (t_fk k a') = Some s ->
    SO2 [] a = Some s0 -> Psi s0 a a' -> Psi s (t_fk k a) (t_fk k a').
  Proof.
    intros k a a' s s0 H1 _ H3 HP.
    destruct s as [ty|e2]; [exact I|].
    unfold Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_Psi in HP |- *.
    intros u en (b2 & Hb2 & Hu).
    pose proof (cv_tr_prov_sec_sort e2 (t_fk k a) b2 u en H1 Hb2 Hu) as HS.
    unfold ENc, Spec.base_saturate_correct.pres_en_term in HS.
    pose proof H1 as H1'. unfold Spec.base_decide_sound.sort_of in H1'.
    edestruct Proofs.base_inst_model_sound_lookup.ks_fk_inv as (s0' & HSL & HKa);
      [exact H1'|].
    cbn [kb_syms Spec.base_saturate_correct.col_theory col_to_kb] in HSL.
    rewrite Proofs.base_inst_model_sound_lookup.fk_lk in HSL.
    destruct (key_lookup Fk2_eq_dec k (col_fks (inst_collage P2)))
      as [[e1 e2']|] eqn:EK; cbn in HSL; [|discriminate HSL].
    injection HSL as <- E2. subst e2'.
    unfold Spec.base_decide_sound.sort_of in H3.
    assert (Es0 : s0 = inr e1) by congruence. subst s0.
    cbn [col_fks inst_collage sch_collage] in EK.
    rewrite cv_tr_prov_sch2, cv_tr_prov_key_assoc in EK.
    rewrite (cv_tr_prov_tr_fk k a u) in HS |- *.
    rewrite (cv_tr_prov_tr_fk k a' u).
    destruct (q_fk_of Fk2_eq_dec Q1 k) as [c|] eqn:Ec;
      [|exfalso; erewrite Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_var_unsorted in HS; discriminate HS].
    destruct (Spec.base_term_type.assoc_lookup V_eq_dec u (qk_gens c)) as [sx|] eqn:Esx;
      [|exfalso; erewrite Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_var_unsorted in HS; discriminate HS].
    destruct Hctx as (_ & _ & Hqok1 & _ & _ & Hts1 & _).
    destruct (Proofs.eval_comp_law_coeval_s_tr_prov_fk.cv_tr_prov_fk_img
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec d_of1 qfuel
      fk_dv1 Q1 Hqok1 Hts1 k e1 e2 b2 c u en sx EK Hb2 Hu Ec Esx)
      as (b1 & Hb1 & Hgen).
    eapply Proofs.eval_comp_law_coeval_s_tr_prov_cong.cv_tr_prov_cong;
      [|exact HS].
    intros v Hv. destruct (Hgen v Hv) as (en' & Hen').
    exact (HP v en' (ex_intro _ b1 (conj Hb1 Hen'))).
  Qed.

  Definition cv_tr_prov_HAX : Prop :=
    forall c l r s sg,
      In (c, l, r) (kb_eqs th2) ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec th2 c l = Some s ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec G3D K3D Obj_eq_dec En2_eq_dec th2 c r = Some s ->
      MORPH2 [] c sg ->
      Psi s (Spec.base_decide_sound.tm_subst sg l) (Spec.base_decide_sound.tm_subst sg r).

  (* The axioms of P2's collage by family: equations of the schema
     q_dst Q1 (one variable of an entity), and P2's instance equations
     (ground); the typeside of q_dst Q1 has no equations. *)
  Lemma cv_tr_prov_HAX_split :
    (forall e s sg,
       In e (sch_eqs (q_dst Q1)) ->
       SO2 [(sch_eq_var e, inr (sch_eq_en e))] (col_sch_lift (sch_eq_lhs e)) = Some s ->
       SO2 [(sch_eq_var e, inr (sch_eq_en e))] (col_sch_lift (sch_eq_rhs e)) = Some s ->
       MORPH2 [] [(sch_eq_var e, inr (sch_eq_en e))] sg ->
       Psi s (Spec.base_decide_sound.tm_subst sg (col_sch_lift (sch_eq_lhs e)))
             (Spec.base_decide_sound.tm_subst sg (col_sch_lift (sch_eq_rhs e)))) ->
    (forall w s,
       In w (inst_eqs P2) ->
       SO2 [] (ieq_lhs w) = Some s -> SO2 [] (ieq_rhs w) = Some s ->
       Psi s (ieq_lhs w) (ieq_rhs w)) ->
    cv_tr_prov_HAX.
  Proof.
    intros HA HB c l r s sg Hin Hl Hr Hm.
    cbn [kb_eqs Spec.base_saturate_correct.col_theory col_to_kb] in Hin.
    apply in_map_iff in Hin as (ce & Ece & Hce).
    cbn [col_eqs inst_collage sch_collage] in Hce.
    rewrite cv_tr_prov_sch2 in Hce.
    apply in_app_or in Hce as [Hce|Hce]; [apply in_app_or in Hce as [Hce|Hce]|].
    - apply in_map_iff in Hce as (e & <- & He).
      cbn in Ece. injection Ece as <- <- <-.
      exact (HA e s sg He Hl Hr Hm).
    - exfalso. destruct Hctx as (_ & _ & _ & _ & _ & _ & [Hts2 _] & _).
      rewrite Hts2 in Hce. exact Hce.
    - apply in_map_iff in Hce as (w & <- & Hw).
      cbn in Ece. injection Ece as <- <- <-.
      erewrite Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_subst_ground
        by exact Hl.
      erewrite Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_subst_ground
        by exact Hr.
      exact (HB w s Hw Hl Hr).
  Qed.

  Lemma cv_tr_prov_sec_main : cv_tr_prov_HAX ->
    forall (e2 : En2)
           (r r' : term V Ty Sym Fk2 Att2 GG KK Obj)
           (b1 : q_block V Ty En1 Sym Fk1 Att1 Obj) (u : V) (en : En1),
      EN2 e2 r -> PROV2 r r' ->
      q_block_of En2_eq_dec Q1 e2 = Some b1 ->
      In (u, inl en) (qb_from b1) ->
      PROVc (TR r u) (TR r' u).
  Proof.
    intros HAX e2 r r' b1 u en H1 H2 H3 H4.
    unfold EN2, PROV2, PROVc, Spec.base_saturate_correct.pres_provable,
      Spec.base_saturate_correct.pres_en_term in *.
    refine (Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_reduce
      V Ty Sym Obj En2 Fk2 Att2 GG KK En1 Fk1 Att1 GG KK
      V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D
      En2_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D En1_eq_dec th2 thc TR
      cv_tr_prov_Blk _ _ _ cv_tr_prov_hfk HAX e2 r r' u en H1 H2
      (ex_intro _ b1 (conj H3 H4))).
    - intros e r0 u0 en0 Hs (b0 & Hb0 & Hu0).
      exact (cv_tr_prov_sec_sort e r0 b0 u0 en0 Hs Hb0 Hu0).
    - intros; reflexivity.
    - intros; reflexivity.
  Qed.
End TRP.

Print Assumptions cv_tr_prov_sec_main.
Print Assumptions cv_tr_prov_HAX_split.
