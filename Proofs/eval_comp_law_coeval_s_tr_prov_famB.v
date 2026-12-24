(* Family B of the axiom case of ecl_cv_tr_prov.  For an instance equation w of P2 (the
   co-eval of Q2 on J) whose sides have one sort s, TR carries the two
   sides to provably equal terms of Pc at every FROM variable u of
   Q1's block of s.  P2's equations are WHERE copies of Q2's blocks and
   foreign-key equations (J's type algebra has none, no attributes).
   - WHERE copy l = r at row j3 of t3: qc_q2_eq puts trans(u, l) =
     trans(u, r) in the WHERE of Q's block of t3; its copy at j3 is an
     equation of Pc, and by cv_qct_main the copied sides are TR of the
     copied Q2 sides at u.
   - foreign key equation (v0, j', tt) = image of v0 copied at (j3, t3):
     TR of the left side is the generator (w, j', tt), w the fresh name
     of (v0, u); Q's clause of the key sends w to trans(u, image of v0),
     whose copy is TR of the right side at u (cv_qct_main); that is the
     foreign-key equation of Pc for w. *)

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
  Spec.eval_coeval_sat_presents Spec.prov_eq_transform_cong Spec.base_sig.
From CqlCoq Require Import Spec.base_decide_free Spec.base_decide_cong.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_kit.
From CqlCoq Require Proofs.eval_comp_law_coeval_s_sch
  Proofs.eval_comp_law_coeval_s_tr_prov_red
  Proofs.eval_comp_law_coeval_s_tr_prov_sec
  Proofs.eval_comp_law_coeval_s_tr_prov_fk
  Proofs.eval_comp_law_coeval_s_F_sort
  Proofs.eval_comp_law_coeval_s_F_eqs_w1
  Proofs.eval_comp_law_coeval_s_tr_sort
  Proofs.eval_comp_law_coeval_s_ja
  Proofs.eval_comp_law_coeval_s_B_eqs
  Proofs.eval_comp_law_coeval_kit_qct
  Proofs.eval_coeval_chain_pres
  Proofs.eval_comp_law_s_where_q_w2
  Proofs.eval_comp_law_s_where_q_terms
  Proofs.eval_comp_law_s_split
  Proofs.eval_query_comp_core
  Proofs.eval_query_comp_decl
  Proofs.eval_query_check Proofs.base_term_type
  Proofs.eval_query_comp
  Proofs.eval_comp_law_path_s_fkc_o_fk
  Proofs.eval_comp_law_coeval_s_tr_where
  Proofs.eval_comp_law_coeval_s_B_eqs_fk.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma cv_tr_prov_famB_f2_in {A B : Type} (R : A -> B -> Prop) l r x :
  Forall2 R l r -> In x l -> exists z, R x z /\ In z r.
Proof.
  induction 1 as [|a b l' r' Hab H IH]; intros Hx; [destruct Hx|].
  destruct Hx as [<-|Hx].
  - exists b. split; [exact Hab|left; reflexivity].
  - destruct (IH Hx) as (z & Hz & Hin). exists z. split; [exact Hz|right; exact Hin].
Qed.


(* A copied entity image is the copy of the term. *)
Lemma cv_tr_prov_famB_ent_copy {V Ty Sym Fk Att En Sk Att' Obj : Type}
    (j : nat) (t : En) (u : term V Ty Sym Fk Att V V Obj)
    (rhs : term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
             (Spec.eval_coeval_pres.ce_sk V En Sk Att') Obj) :
  Spec.eval_coeval_pres.ce_ent_image
    (fun x => (x, j, t) : Spec.eval_coeval_pres.ce_gen V En) u = Some rhs ->
  rhs = Spec.eval_coeval_pres.ce_copy V Ty Sym Fk Att En Att' Sk Obj j t u.
Proof.
  revert rhs. induction u; intros rhs H; cbn in H; try discriminate H;
    try (injection H as <-; reflexivity).
  destruct (Spec.eval_coeval_pres.ce_ent_image _ u) as [a|] eqn:Ea;
    [|discriminate H].
  injection H as <-. rewrite (IHu a eq_refl). reflexivity.
Qed.

Section FamB.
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


  Local Abbreviation cv_tr_prov_Blk :=
    (Proofs.eval_comp_law_coeval_s_tr_prov_sec.cv_tr_prov_Blk
       V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q1).

  Local Abbreviation Psi := (Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_Psi
    V Ty Sym Obj En2 Fk2 Att2 GG KK En1 Fk1 Att1 GG KK V_eq_dec Ty_eq_dec
    Sym_eq_dec Obj_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D En1_eq_dec thc TR
    cv_tr_prov_Blk).

  Hypothesis HTW : ecl_cv_tr_where.
  Hypothesis HFI : ecl_cv_frozen_interp.

  Local Abbreviation CP2 := (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj).
  Local Abbreviation CPc := (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj).

  (* The WHERE case. *)
  Lemma cv_tr_prov_famB_where t3 j3 b2 q0 e2 b1 u en1 :
    In t3 (sch_ens (inst_sch IJ)) -> In j3 (sat_en En3_eq_dec JT t3) ->
    q_block_of En3_eq_dec Q2 t3 = Some b2 -> In q0 (qb_where b2) ->
    EN2 e2 (CP2 j3 t3 (ieq_lhs q0)) ->
    q_block_of En2_eq_dec Q1 e2 = Some b1 -> In (u, inl en1) (qb_from b1) ->
    PROVc (TR (CP2 j3 t3 (ieq_lhs q0)) u) (TR (CP2 j3 t3 (ieq_rhs q0)) u).
  Proof.
    intros Ht Hj Hb2 Hq0 Hel Hb1 Hu.
    pose proof Hctx as HC. unfold ecl_cv_ctx in HC. cbv zeta in HC.
    destruct HC as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
      & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
    destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hs1 & Hn1).
    destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
    pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o dc fuel
      orderc reduction require fast XJc XQc (inst_sch IJ) JT JA Q oc Hcoc) as HPc.
    pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o d2 fuel
      order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
    assert (Hts2' : sch_ts (q_src Q2) = ts_empty) by (rewrite Hsrc; exact (proj1 Hts2)).
    destruct (cv_kit_where_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
      fk_dv2 Q2 Hchk2 t3 b2 q0 Hts2' Hb2 Hq0) as (en & Hfl & Hfr).
    (* The copied sides are terms of en in P2, so en = e2. *)
    assert (HPET : forall t0,
      cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_src Q2))
        (qb_gens_of (qb_from b2)) t0 = Some en ->
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec
        (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
        (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
        Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) en
        (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 t3 t0)).
    { intros t0 Ht0.
      rewrite (Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_copy_subst _ j3 t3 _
        (cv_kit_fsort_shape _ _ _ _ _ _ _ Ht0)).
      apply (cv_kit_subst_sort _ _ _ _ _ _ _ _ _ _ _ (qb_gens_of (qb_from b2)) _ en).
      - rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2).
        exact Ht0.
      - intros x e' Hx.
        exact (cv_kit_cv_gen_of_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 Hn2 x j3 t3 b2 e'
          Ht Hj Hb2 (cv_kit_assoc_in _ _ _ _ Hx)). }
    pose proof (HPET _ Hfl) as Hel'.
    assert (Ee : e2 = en).
    { unfold EN2, G3D, K3D, P2, Spec.base_saturate_correct.pres_en_term in Hel.
      unfold Spec.base_saturate_correct.pres_en_term in Hel'.
      pose proof (eq_trans (eq_sym Hel) Hel') as E. injection E as E. exact E. }
    subst en.
    (* Q's block of t3. *)
    assert (Ht' : In t3 (sch_ens (q_dst Q2))) by (rewrite <- Hsch; exact Ht).
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_blk_ex java_tys obj_test
      nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc t3 Ht')
      as [b Hb].
    pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Q1 Q2 Q t3 b Hqc Hb) as Hd.
    unfold Spec.eval_query_comp.qc_block_decl, Spec.eval_query_comp.qc_q2_block in Hd.
    rewrite Hb2 in Hd.
    match type of Hd with
    | (match ?m with _ => _ end) = _ => destruct m as [ps|er3] eqn:Hbp; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ => destruct m as [w1|er4] eqn:G4; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ => destruct m as [w2|er5] eqn:G5; [|discriminate]
    end.
    injection Hd as Hd.
    (* The carried equations of q0. *)
    unfold Spec.eval_query_comp.qc_q2_eqs in G5.
    match type of G5 with
    | match ?m with _ => _ end = _ => destruct m as [ls|er] eqn:Els; [|discriminate G5]
    end.
    injection G5 as Ew2.
    destruct (cv_tr_prov_famB_f2_in _ _ _ q0
      (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Els) Hq0) as (L & E0 & HL).
    unfold Spec.eval_query_comp.qc_q2_eq in E0. cbv zeta in E0.
    pose proof (Proofs.eval_comp_law_s_where_q_w2.ecl_s_where_q_dedup_id V_eq_dec
      (qb_from b2) [] (Hn2 _ _ Hb2) (fun _ _ H => H)) as Hdd2.
    match type of E0 with
    | match ?m with _ => _ end = _ => destruct m as [s|w why] eqn:Ety; [|discriminate E0]
    end.
    unfold Spec.eval_query_comp.qc_q2_type in Ety. cbv zeta in Ety.
    rewrite Hdd2 in Ety.
    destruct s as [ty|enn].
    { exfalso.
      pose proof (fun H => cv_kit_term_type_en _ _ _ _ _ _ _ _ _ _ _ _ H Ety) as Hte.
      destruct (Hte ltac:(cbn [Spec.base_term_type.td_sig]; rewrite Hts2'; reflexivity))
        as [e' He'].
      discriminate He'. }
    pose proof (cv_kit_term_type_fsort _ _ _ _ _ _ _ _ _ _ _ _ Ety) as Hfl2.
    cbn [Spec.base_term_type.td_fks Spec.base_term_type.td_gens] in Hfl2.
    rewrite Hfl in Hfl2. injection Hfl2 as <-.
    cbv beta iota in E0.
    unfold Spec.eval_query_comp.qc_q1_block in E0. rewrite Hb1 in E0.
    assert (Hum : In u (map fst (qb_gens_of
                    (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b1)))
                  ++ map fst (qb_sks_of
                    (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b1))))).
    { rewrite (Proofs.eval_comp_law_s_where_q_w2.ecl_s_where_q_dedup_id V_eq_dec
        (qb_from b1) [] (Hn1 _ _ Hb1) (fun _ _ H => H)).
      apply in_or_app. left. apply in_map_iff. exists (u, en1). split; [reflexivity|].
      exact (proj2 (Proofs.eval_comp_law_s_split.ecs_gens_in _ _ _) Hu). }
    destruct (cv_tr_prov_famB_f2_in _ _ _ u
      (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ E0) Hum) as (eq & Eu & Heq).
    cbv beta in Eu.
    match type of Eu with
    | match ?m with _ => _ end = _ => destruct m as [xl|er] eqn:Exl; [|discriminate Eu]
    end.
    match type of Eu with
    | match ?m with _ => _ end = _ => destruct m as [xr|er] eqn:Exr; [|discriminate Eu]
    end.
    injection Eu as <-.
    (* The two sides as copies of the carried sides. *)
    assert (Hfl1 : cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1))
                     (qb_gens_of (qb_from b2)) (ieq_lhs q0) = Some e2)
      by (rewrite <- Hsrc; exact Hfl).
    assert (Hfr1 : cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1))
                     (qb_gens_of (qb_from b2)) (ieq_rhs q0) = Some e2)
      by (rewrite <- Hsrc; exact Hfr).
    assert (Ecl : Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 t3 xl
      = ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
          nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2
          (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 t3
             (ieq_lhs q0)) u).
    { eapply Proofs.eval_comp_law_coeval_kit_qct.cv_qct_main;
        [exact Hchk1 | exact Hs1 | exact Hbp | exact Hfl1 | exact Exl]. }
    assert (Ecr : Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 t3 xr
      = ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
          nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2
          (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 t3
             (ieq_rhs q0)) u).
    { eapply Proofs.eval_comp_law_coeval_kit_qct.cv_qct_main;
        [exact Hchk1 | exact Hs1 | exact Hbp | exact Hfr1 | exact Exr]. }
    (* Sorts in Pc, by TR_SORT. *)
    assert (Hel2 : EN2 e2 (CP2 j3 t3 (ieq_rhs q0))) by exact (HPET _ Hfr).
    pose proof (HTS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx e2 _ b1 u en1 Hel Hb1 Hu) as Sl.
    pose proof (HTS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx e2 _ b1 u en1 Hel2 Hb1 Hu) as Sr.
    cbv zeta in Sl, Sr.
    unfold TR. rewrite <- Ecl, <- Ecr. rewrite <- Ecl in Sl. rewrite <- Ecr in Sr.
    (* The copied carried equation is an equation of Pc. *)
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPc t3 j3 Ht Hj)
      as (es & Hres & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hres.
    rewrite Hb in Hres.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hres] end.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hres] end.
    injection Hres as <-.
    apply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_prov with (en := en1).
    - intros x Hx. apply Hes. apply in_or_app. left.
      unfold Spec.eval_coeval_pres.ce_where_eqs. apply in_flat_map.
      exists (Build_inst_eq xl xr). split; [|exact Hx].
      rewrite <- Hd. cbn [qb_where].
      apply in_or_app. right. apply in_or_app. right.
      rewrite <- Ew2. apply in_concat. exists L. split; [exact HL|exact Heq].
    - exact Sl.
    - exact Sr.
  Qed.

  Local Abbreviation BPf e :=
    (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
       Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
       En2_eq_dec En3_eq_dec Q1 Q2 e).

  (* The cell of Q's clause of a foreign key k: e -> e' at the fresh
     name w of (v, u): trans(u, image of v under Q2's clause), as in
     ecl_fkc_o_fk_proof. *)
  Lemma cv_tr_prov_famB_cell k e e' b2' h v e'' b1 u en0 img :
    Spec.base_term_type.assoc_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e') ->
    q_block_of En3_eq_dec Q2 e' = Some b2' ->
    In (v, inl e'') (qb_from b2') ->
    q_block_of En2_eq_dec Q1 e'' = Some b1 -> In (u, inl en0) (qb_from b1) ->
    q_fk_of Fk3_eq_dec Q2 k = Some h ->
    Spec.base_term_type.assoc_lookup V_eq_dec v (qk_gens h) = Some img ->
    exists c ps ps' w x,
      q_fk_of Fk3_eq_dec Q k = Some c /\
      BPf e = inl ps /\ BPf e' = inl ps' /\
      Spec.eval_query_comp.qc_iso_fwd V V_eq_dec
        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v u = Some w /\
      Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
        Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2 e
        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) u img = inl x /\
      Spec.base_term_type.assoc_lookup V_eq_dec w (qk_gens c) = Some x.
  Proof.
    intros Hk Hb2' Hv Hb1 Hu Hh Hgi.
    pose proof Hctx as HC. unfold ecl_cv_ctx in HC. cbv zeta in HC.
    destruct HC as (Hsrc & Hinj & Hqok1 & Hqok2 & Hqc & _).
    destruct Hqok1 as (_ & _ & _ & _ & _ & Hs1 & Hn1).
    destruct Hqok2 as (_ & _ & _ & _ & _ & Hs2 & Hn2).
    destruct (Proofs.eval_query_comp.query_comp_fks_proof V Ty En1 Sym Fk1 Att1
      En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q k e e' Hqc Hk)
      as [c [Hdecl Hqfk]].
    unfold Spec.eval_query_comp.qc_fk_decl in Hdecl.
    destruct (BPf e) as [ps|er] eqn:Hps; [|discriminate Hdecl].
    destruct (BPf e') as [ps'|er] eqn:Hps'; [|discriminate Hdecl].
    destruct (Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_struct V Ty En1 Sym Fk1
      Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec
      Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 e' b2' ps'
      (fun e0 b0 H => conj (Hn1 e0 b0 H) (Hs1 e0 b0 H)) Hb2' Hps'
      (Hn2 e' b2' Hb2') (Hs2 e' b2' Hb2')) as [Hpsnd HK].
    pose proof (proj2 (HK v e'' b1 Hv Hb1 u (inl en0)) Hu) as Hpi.
    destruct (Proofs.eval_comp_law_s_split.ecs_pos_fwd V Ty En1 nm V_eq_dec ps'
      Hpsnd v u (inl en0) Hpi) as [w [Hw Hfw]].
    assert (Hnames : NoDup (Spec.eval_query_comp.qc_names V nm (length ps'))).
    { unfold Spec.eval_query_comp.qc_names.
      apply Proofs.eval_comp_law_s_split.ecs_nodup_map_inj;
        [exact Hinj | apply seq_NoDup]. }
    assert (Hiso_nd : NoDup (map snd (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps'))).
    { unfold Spec.eval_query_comp.qc_iso_of. rewrite map_rev. apply NoDup_rev.
      rewrite Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_map_snd_combine; [exact Hnames|].
      unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_map, length_seq.
      reflexivity. }
    assert (Hbwd : Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
                     (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') w = Some (v, u)).
    { apply Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_bwd_in; [exact Hiso_nd|].
      exact (Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_fwd_in _ _ _ _ _ Hfw). }
    assert (Hpp : e = e' -> ps = ps').
    { intro E. subst e'. rewrite Hps in Hps'. injection Hps' as ->. reflexivity. }
    assert (Htabs : Spec.base_term_type.assoc_lookup En3_eq_dec e'
        [(e, Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps);
         (e', Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')]
        = Some (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')
      /\ Spec.base_term_type.assoc_lookup En3_eq_dec e
        [(e, Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps);
         (e', Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')]
        = Some (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps)).
    { split; simpl.
      - destruct (En3_eq_dec e' e) as [E|E].
        + rewrite (Hpp (eq_sym E)). reflexivity.
        + destruct (En3_eq_dec e' e') as [_|n]; [reflexivity | congruence].
      - destruct (En3_eq_dec e e) as [_|n]; [reflexivity | congruence]. }
    unfold Spec.eval_query_comp.qc_fk in Hdecl.
    rewrite Hh in Hdecl.
    rewrite (proj1 Htabs) in Hdecl.
    rewrite (proj2 Htabs) in Hdecl.
    unfold Spec.eval_query_comp.qc_q2_block in Hdecl. rewrite Hb2' in Hdecl.
    cbv beta iota zeta in Hdecl.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hdecl as [[gs ss] [Hfold Hc]].
    injection Hc as Hc.
    destruct (Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_fold3 Hfold
      ltac:(intros s0 [w0 srt] s1 H; revert H; cbv beta; cbn [fst snd];
            destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
            [|intro H; discriminate H];
            intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
            destruct srt as [a|a]; injection H as <-; cbn [fst snd];
            [exists ([(w0, x)], []) | exists ([], [(w0, x)])];
            (split; [rewrite Hx; reflexivity | split; cbn [fst snd]; rewrite ?app_nil_r; reflexivity])))
      as [bs [HF Hgs]].
    lazymatch type of HF with Forall2 ?R _ _ => set (RR := R) in HF end.
    assert (HR1 : forall ws b, RR ws b -> fst b = [] \/ exists xv, fst b = [(fst ws, xv)]).
    { intros [w0 srt] bq H; unfold RR in H; revert H; cbv beta; cbn [fst snd];
      destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
      [|intro H; discriminate H];
      intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
      destruct srt as [a|a]; injection H as <-; cbn [fst snd];
      [right; eexists; reflexivity | left; reflexivity]. }
    assert (HR2 : forall ws b en, RR ws b -> snd ws = inl en -> exists xv, fst b = [(fst ws, xv)]).
    { intros [w0 srt] bq en H Hs; unfold RR in H; revert H; cbv beta; cbn [fst snd] in *;
      destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
      [|intro H; discriminate H];
      intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
      destruct srt as [a|a]; [injection H as <-; cbn [fst snd]; eexists; reflexivity | discriminate Hs]. }
    destruct (Proofs.eval_comp_law_path_s_fkc_o_fk.fkcof_assoc_h V_eq_dec RR HR1 HR2 _ bs HF
      (Proofs.eval_comp_law_s_split.ecs_names_nodup V Ty En1 nm ps' Hinj) w en0 Hw)
      as [bw [x [HRb [Hfb Hasg]]]].
    assert (Hgx : Spec.base_term_type.assoc_lookup V_eq_dec w (qk_gens c) = Some x).
    { rewrite <- Hc. cbn [qk_gens]. cbn [fst] in Hgs. rewrite Hgs. exact Hasg. }
    assert (Ha2 : Spec.base_term_type.assoc_lookup V_eq_dec v (qb_from b2') = Some (inl e'')).
    { exact (Proofs.eval_comp_law_s_split.ecs_lookup_in V_eq_dec v (inl e'') (qb_from b2')
        (Hn2 e' b2' Hb2') Hv). }
    unfold RR in HRb. cbv beta in HRb. cbn [fst snd] in HRb.
    change (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) with (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') in HRb.
    rewrite Hbwd in HRb. rewrite Ha2, Hgi in HRb.
    lazymatch type of HRb with (match ?M with inl _ => _ | inr _ => _ end) = _ =>
      destruct M as [x1|er] eqn:Hqt end; [|discriminate HRb].
    injection HRb as <-. cbn [fst] in Hfb. inversion Hfb; subst x1. clear Hfb.
    exists c, ps, ps', w, x.
    split; [exact Hqfk|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hfw|]. split; [exact Hqt|exact Hgx].
  Qed.

  (* The foreign-key case. *)
  Lemma cv_tr_prov_famB_fk t3 j3 b2 f tt Tf v0 u0
      (rhs : term V Ty Sym Fk2 Att2 GG KK Obj) j' e2 b1 u en1 :
    In t3 (sch_ens (inst_sch IJ)) -> In j3 (sat_en En3_eq_dec JT t3) ->
    q_block_of En3_eq_dec Q2 t3 = Some b2 ->
    In (f, tt) (fks_from En3_eq_dec Fk3_eq_dec (inst_sch IJ) t3) ->
    q_fk_transform En3_eq_dec Fk3_eq_dec Q2 f = inl Tf ->
    Spec.base_transform.tf_gen_img V_eq_dec Tf v0 = Some u0 ->
    Spec.eval_coeval_pres.ce_ent_image (fun x => (x, j3, t3) : GG) u0 = Some rhs ->
    sat_fk Fk3_eq_dec JT f j3 = Some j' ->
    EN2 e2 (t_gen ((v0, j', tt) : GG)) -> EN2 e2 rhs ->
    q_block_of En2_eq_dec Q1 e2 = Some b1 -> In (u, inl en1) (qb_from b1) ->
    PROVc (TR (t_gen ((v0, j', tt) : GG)) u) (TR rhs u).
  Proof.
    intros Ht Hj Hb2 Hft HT2 Himg Hrhs Hjf Hel Hel2 Hb1 Hu.
    pose proof Hctx as HC. unfold ecl_cv_ctx in HC. cbv zeta in HC.
    destruct HC as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
      & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
    destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & Hs1 & Hn1).
    destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
    pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o dc fuel
      orderc reduction require fast XJc XQc (inst_sch IJ) JT JA Q oc Hcoc) as HPc.
    pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o d2 fuel
      order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
    assert (Hsd : q_src Q = q_src Q1 /\ q_dst Q = q_dst Q2).
    { pose proof Proofs.eval_query_comp_core.query_comp_src_dst_proof as Hsdp.
      unfold Spec.eval_query_comp.query_comp_src_dst in Hsdp.
      eapply Hsdp; exact Hqc. }
    pose proof (Proofs.eval_comp_law_coeval_s_B_eqs.cv_B_eqs_fks_from_key
      En3_eq_dec Fk3_eq_dec (inst_sch IJ) t3 tt f Hft) as Hkf.
    rewrite Proofs.eval_comp_law_coeval_s_tr_where.cv_tr_where_key_assoc in Hkf.
    assert (Hka : Spec.base_term_type.assoc_lookup Fk3_eq_dec f (sch_fks (q_dst Q2))
                  = Some (t3, tt)) by (rewrite <- Hsch; exact Hkf).
    (* the left side: a generator (v0, j', tt) of e2 *)
    destruct (cv_kit_cv_gen_inv V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ)
      JT JA Q2 _ HP2 _ e2 Hel) as (v2 & j4 & t4 & b2t & Eg & Htt & _ & Hb2t & Hv2).
    injection Eg as E1 E2 E3. subst v2 j4 t4.
    (* Q2's transform of f *)
    unfold q_fk_transform in HT2. rewrite Hka, Hb2t, Hb2 in HT2.
    destruct (q_fk_of Fk3_eq_dec Q2 f) as [h|] eqn:Hh; [|discriminate HT2].
    injection HT2 as <-.
    unfold Spec.base_transform.tf_gen_img in Himg.
    cbn [Spec.base_transform.tf_gens] in Himg.
    (* Q's blocks *)
    assert (Htt' : In tt (sch_ens (q_dst Q2))) by (rewrite <- Hsch; exact Htt).
    assert (Ht' : In t3 (sch_ens (q_dst Q2))) by (rewrite <- Hsch; exact Ht).
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_blk_ex java_tys obj_test
      nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc tt Htt')
      as [btt Hbtt].
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_blk_ex java_tys obj_test
      nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc t3 Ht')
      as [bt3 Hbt3].
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_struct java_tys obj_test
      nm y ent1_cmp ent2_cmp entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hqc Hs1 Hn1 Hs2
      Hn2 tt btt b2t v0 e2 b1 u en1 Hbtt Hb2t Hv2 Hb1 Hu) as (pst & w & Hbpt & Hfwd & Hw).
    destruct (cv_tr_prov_famB_cell f t3 tt b2t h v0 e2 b1 u en1 u0 Hka Hb2t
      (proj1 (Proofs.eval_comp_law_s_split.ecs_gens_in _ _ _) Hv2) Hb1 Hu Hh Himg)
      as (c & ps3 & ps' & w' & x & Hqfk & Hbp3 & Hbp' & Hfwd' & Hqt & Hgx).
    rewrite Hbpt in Hbp'. injection Hbp' as <-.
    rewrite Hfwd in Hfwd'. injection Hfwd' as <-.
    assert (EL : TR (t_gen ((v0, j', tt) : GG)) u = t_gen ((w, j', tt) : GG)).
    { unfold TR, ecl_cv_tr. cbn [Spec.base_term.term_fold]. rewrite Hbpt, Hfwd.
      reflexivity. }
    pose proof (cv_tr_prov_famB_ent_copy j3 t3 u0 rhs Hrhs) as Erhs. subst rhs.
    (* the sort of u0 in Q2's block of t3 *)
    destruct (cv_kit_fk_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
      fk_dv2 Q2 Hchk2 f t3 tt b2 b2t Hka Hb2 Hb2t) as (c2 & Hc2 & Hcg).
    rewrite Hh in Hc2. injection Hc2 as <-.
    destruct (Hcg v0 e2 Hv2) as (s0 & Hs0 & Hfs0).
    pose proof (eq_trans (eq_sym Hs0) Himg) as E0. injection E0 as ->.
    assert (Hfs1 : cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1))
                     (qb_gens_of (qb_from b2)) u0 = Some e2)
      by (rewrite <- Hsrc; exact Hfs0).
    assert (ER : Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 t3 x
      = ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
          nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2
          (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 t3 u0) u).
    { eapply Proofs.eval_comp_law_coeval_kit_qct.cv_qct_main;
        [exact Hchk1 | exact Hs1 | exact Hbp3 | exact Hfs1 | exact Hqt]. }
    (* sorts in Pc *)
    pose proof (HTS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx e2 _ b1 u en1 Hel Hb1 Hu) as Sl.
    pose proof (HTS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx e2 _ b1 u en1 Hel2 Hb1 Hu) as Sr.
    cbv zeta in Sl, Sr.
    change (ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
          nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 (t_gen ((v0, j', tt) : GG)) u)
      with (TR (t_gen ((v0, j', tt) : GG)) u) in Sl.
    rewrite EL in Sl. rewrite <- ER in Sr.
    rewrite EL. unfold TR. rewrite <- ER.
    (* Pc's foreign-key equation for w *)
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPc t3 j3 Ht Hj)
      as (es & Hres & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hres.
    rewrite Hbt3 in Hres.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?g (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all g (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hres] end.
    match type of Hres with context [Spec.eval_coeval_pres.ce_all ?g (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all g (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hres] end.
    injection Hres as <-.
    destruct (Proofs.eval_coeval_chain_pres.cep_all_ok _ _ _ Ef (f, tt) Hft)
      as (fs & Hfs & Hfsin).
    cbn [fst snd] in Hfs.
    unfold Spec.eval_coeval_pres.ce_fk_eqs in Hfs.
    assert (Hkq : Spec.base_term_type.assoc_lookup Fk3_eq_dec f (sch_fks (q_dst Q))
                  = Some (t3, tt)) by (rewrite (proj2 Hsd); exact Hka).
    unfold q_fk_transform in Hfs. rewrite Hkq, Hbtt, Hbt3, Hqfk in Hfs.
    cbv zeta in Hfs.
    match type of Hfs with context [Spec.eval_coeval_pres.ce_all ?g (inst_gens ?i)] =>
      destruct (Spec.eval_coeval_pres.ce_all g (inst_gens i)) as [gs|er] eqn:Eg; [|discriminate Hfs] end.
    match type of Hfs with context [Spec.eval_coeval_pres.ce_all ?g (inst_sks ?i)] =>
      destruct (Spec.eval_coeval_pres.ce_all g (inst_sks i)) as [ss|er] eqn:Es; [|discriminate Hfs] end.
    injection Hfs as <-.
    destruct (Proofs.eval_coeval_chain_pres.cep_all_ok _ _ _ Eg (w, en1) Hw)
      as (rp & Hrp & Hrpin).
    cbv beta in Hrp. cbn [fst] in Hrp.
    unfold Spec.base_transform.tf_gen_img in Hrp.
    cbn [Spec.base_transform.tf_gens] in Hrp.
    lazymatch type of Hrp with context [match ?M with Some _ => _ | None => _ end] =>
      replace M with (Some x) in Hrp by (symmetry; exact Hgx) end.
    cbn iota beta in Hrp.
    lazymatch type of Hrp with context [match ?M with Some _ => _ | None => _ end] =>
      destruct M as [rx|] eqn:Erx; [|discriminate Hrp] end.
    lazymatch type of Hrp with context [match ?M with Some _ => _ | None => _ end] =>
      replace M with (Some j') in Hrp by (symmetry; exact Hjf) end.
    cbn iota beta in Hrp. injection Hrp as <-.
    pose proof (cv_tr_prov_famB_ent_copy j3 t3 x rx Erx) as Erx'. subst rx.
    apply Proofs.eval_comp_law_coeval_s_F_eqs_w1.cv_F_eqs_w1_prov with (en := en1).
    - intros q Hq. apply Hes. apply in_or_app. right. apply in_or_app. left.
      apply Hfsin. apply in_or_app. left. apply Hrpin. exact Hq.
    - exact Sl.
    - exact Sr.
  Qed.

  Lemma cv_tr_prov_famB :
    forall w s,
      In w (inst_eqs P2) ->
      SO2 [] (ieq_lhs w) = Some s -> SO2 [] (ieq_rhs w) = Some s ->
      Psi s (ieq_lhs w) (ieq_rhs w).
  Proof.
    intros q s Hq Hl Hr.
    destruct s as [ty|e2]; [exact I|].
    intros u en1 (b1 & Hb1 & Hu).
    pose proof (proj2 (Proofs.eval_comp_law_coeval_s_ja.ecl_cv_ja_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx)) as Hja.
    pose proof Hctx as HC. unfold ecl_cv_ctx in HC. cbv zeta in HC.
    destruct HC as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
      & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
    destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
    pose proof (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_ok_pres o d2 fuel
      order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
    assert (Hatt : sch_atts (inst_sch IJ) = []) by (rewrite Hsch; exact (proj2 Hts3)).
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 q Hq)
      as [Ht|(t3 & j3 & es & Ht & Hj & Hrow & Hin)].
    - unfold Spec.eval_coeval_pres.ce_talg_eqs in Ht. rewrite Hja in Ht. destruct Ht.
    - unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hrow.
      destruct (q_block_of En3_eq_dec Q2 t3) as [b2|] eqn:Hb2; [|discriminate Hrow].
      match type of Hrow with context [Spec.eval_coeval_pres.ce_all ?g (fks_from ?a ?b ?c ?d)] =>
        destruct (Spec.eval_coeval_pres.ce_all g (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hrow] end.
      match type of Hrow with context [Spec.eval_coeval_pres.ce_all ?g (atts_from ?a ?b ?c ?d)] =>
        destruct (Spec.eval_coeval_pres.ce_all g (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hrow] end.
      injection Hrow as <-.
      apply in_app_or in Hin as [Hin|Hin].
      + unfold Spec.eval_coeval_pres.ce_where_eqs in Hin.
        apply in_flat_map in Hin as [q0 [Hq0 Hin]].
        unfold Spec.eval_coeval_pres.ce_eq_if in Hin.
        match type of Hin with In _ (if ?c then _ else _) => destruct c end;
          [destruct Hin|].
        destruct Hin as [<-|[]].
        cbn [ieq_lhs ieq_rhs] in *.
        exact (cv_tr_prov_famB_where t3 j3 b2 q0 e2 b1 u en1 Ht Hj Hb2 Hq0 Hl Hb1 Hu).
      + apply in_app_or in Hin as [Hin|Hin].
        * destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Ef q Hin)
            as [[f tt] [bs [Hp [Hf Hbs]]]].
          cbn [fst snd] in Hf.
          destruct (Proofs.eval_comp_law_coeval_s_B_eqs_fk.cv_B_eqs_fk_inv V_eq_dec
            Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
            Att3_eq_dec Sk_eq_dec Obj_eq_dec JT Q2 t3 j3 f tt bs q Hf Hbs)
            as (Tf & HT2 & [(v0 & en0 & u0 & rhs & j' & _ & Himg & Hrhs & Hjf & ->)
                           |(v0 & ty & Hsk)]).
          -- cbn [ieq_lhs ieq_rhs] in *.
             exact (cv_tr_prov_famB_fk t3 j3 b2 f tt Tf v0 u0 rhs j' e2 b1 u en1
               Ht Hj Hb2 Hp HT2 Himg Hrhs Hjf Hl Hr Hb1 Hu).
          -- exfalso. unfold q_fk_transform in HT2.
             destruct (Spec.base_term_type.assoc_lookup Fk3_eq_dec f (sch_fks (q_dst Q2)))
               as [[ea eb]|]; [|discriminate HT2].
             destruct (q_block_of En3_eq_dec Q2 eb) as [bx|] eqn:Hbx; [|discriminate HT2].
             destruct (q_block_of En3_eq_dec Q2 ea) as [by'|]; [|discriminate HT2].
             destruct (q_fk_of Fk3_eq_dec Q2 f) as [h|]; [|discriminate HT2].
             injection HT2 as <-.
             cbn [Spec.base_transform.tf_src qb_frozen inst_sks] in Hsk.
             rewrite (Hs2 _ _ Hbx) in Hsk. destruct Hsk.
        * destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Ea q Hin)
            as [[a ty] [bs [Hp [Hf Hbs]]]].
          unfold atts_from in Hp. rewrite Hatt in Hp. simpl in Hp. destruct Hp.
  Qed.

End FamB.

Print Assumptions cv_tr_prov_famB.
