(* Family A of the axiom case of ecl_cv_tr_prov.  For an equation e of the schema q_dst Q1
   and a ground instance sg of its variable, the two sides are carried
   by TR to provably equal terms of Pc.  Route: TR of a path at a FROM
   variable u is ecl_cv_subst (TR (sg x)) of the q_carry of the path at
   u (cv_tr_prov_famA_carry); eqc_ok of Q1 proves the two carried terms
   equal in the frozen block of e's entity; ecl_cv_frozen_interp at
   a:= TR (sg x) moves that proof to Pc (its WHERE premise from
   ecl_cv_tr_where, its sorted premise from ecl_cv_tr_sort). *)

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
  Proofs.base_inst_model_sound_lookup
  Proofs.eval_comp_law_coeval_s_tr_prov_red
  Proofs.eval_comp_law_coeval_s_tr_prov_cong
  Proofs.eval_comp_law_coeval_s_tr_prov_fk
  Proofs.eval_comp_law_coeval_s_tr_prov_sec
  Proofs.eval_comp_law_o1eqs_s_carry_typed
  Proofs.eval_comp_law_o1eqs_s_t_models
  Proofs.eval_query_check Proofs.base_term_type.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma cv_tr_prov_famA_gens_out {V En Ty : Type} (l : list (V * (En + Ty))) x e :
  In (x, inl e) l -> In (x, e) (qb_gens_of l).
Proof.
  induction l as [|[z [en|ty]] l IH]; cbn; [contradiction| |].
  - intros [H|H]; [injection H as -> ->; left; reflexivity|right; apply IH, H].
  - intros [H|H]; [discriminate H|apply IH, H].
Qed.

(* One foreign key step: a generator image map a given by the generator
   images of T (read through f) agrees with tf_apply T. *)
Lemma cv_tr_prov_famA_step {V Ty En Sym Fk Att G K Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att V V V V Obj)
    (a f : V -> term V Ty Sym Fk Att G K Obj) :
  (forall w, a w =
     match Spec.base_term_type.assoc_lookup Vd w (Spec.base_transform.tf_gens T) with
     | Some s => ecl_cv_subst f s
     | None => t_var w
     end) ->
  forall v v', cv_kit_shape (fun _ : V => True) v ->
  Spec.base_transform.tf_apply Vd Vd T v = inl v' ->
  ecl_cv_subst a v = ecl_cv_subst f v'.
Proof.
  intros Ha v. induction v as [x|f0 args|b u IH|k u IH|w|z|o ty];
    intros v' Hs Hv; cbn [cv_kit_shape] in Hs; try contradiction.
  - rewrite cv_kit_tf_fk in Hv.
    destruct (Spec.base_transform.tf_apply Vd Vd T u) as [u'|m] eqn:Eu;
      [|discriminate Hv].
    injection Hv as <-. rewrite !cv_kit_subst_fk. rewrite (IH u' Hs eq_refl).
    reflexivity.
  - apply cv_kit_tf_gen_inv in Hv. rewrite cv_kit_subst_gen, Ha, Hv. reflexivity.
Qed.

Lemma cv_tr_prov_famA_shape {V Ty En Sym Fk Att G K Obj Cls : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G K Cls)
    (t : term V Ty Sym Fk Att G K Obj) en :
  Spec.base_term_type.has_sort obj_test D [] [] t (Spec.base_term_type.s_en en) ->
  cv_kit_shape (fun _ : G => True) t.
Proof.
  intro H.
  apply (cv_kit_shape_mono
    (fun g => exists e, Spec.base_term_type.assoc_lookup Gd g
                          (Spec.base_term_type.td_gens D) = Some e));
    [intros; exact I|].
  exact (cv_kit_fsort_shape Fkd End Gd _ _ t en
    (cv_kit_has_sort_fsort Fkd End Gd obj_test D t _ H en eq_refl)).
Qed.

Section FamA.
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

  Local Abbreviation CARRY := (Spec.eval_query_check.q_carry V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 Obj V_eq_dec En2_eq_dec Fk2_eq_dec Q1).

  Local Abbreviation FDECLS := (fun bb : q_block V Ty En1 Sym Fk1 Att1 Obj =>
    Spec.base_instance_check.ic_decls java_tys (qb_frozen (q_src Q1) bb)).

  Local Abbreviation HThT := (forall k T0 e1 e2 x en,
    Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl T0 ->
    In (x, en) (inst_gens (Spec.base_transform.tf_src T0)) ->
    exists u0, Spec.base_term_type.assoc_lookup V_eq_dec x
                 (Spec.base_transform.tf_gens T0) = Some u0
      /\ Spec.base_term_type.has_sort obj_test
           (Spec.base_instance_check.ic_decls java_tys
              (Spec.base_transform.tf_dst T0)) [] [] u0
           (Spec.base_term_type.s_en en)).

  (* TR of a path p at a term v of the block of p's entity is the carry
     of v along p, read through TR (sg x). *)
  Lemma cv_tr_prov_famA_carry (e : sch_eq V Ty En2 Sym Fk2 Att2 Obj)
      (sg : V -> term V Ty Sym Fk2 Att2 GG KK Obj) (HTh : HThT) :
    forall (p : sch_term V Ty Sym Fk2 Att2 Obj) srt,
      Spec.base_schema_check.sch_has_sort java_tys obj_test (q_dst Q1) e p srt ->
      forall b, srt = Spec.base_term_type.s_en b -> forall bb,
        q_block_of En2_eq_dec Q1 b = Some bb ->
        forall v en1,
          Spec.base_term_type.has_sort obj_test (FDECLS bb) [] [] v
            (Spec.base_term_type.s_en en1) ->
          forall l, CARRY p v b = inl l ->
            ecl_cv_subst (TR (Spec.base_decide_sound.tm_subst sg (col_sch_lift p))) v
            = ecl_cv_subst (TR (sg (sch_eq_var e))) l.
  Proof.
    intros p srt H.
    unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
      Spec.base_schema_check.eq_ctxe in H.
    induction H; intros b0 Eb bb Hbb v enx Hv l Hc; try discriminate Eb.
    - injection Eb as Eb. subst b0.
      pose proof (Proofs.base_term_type.maps_to_lookup V_eq_dec _ _ _ H) as Hl.
      cbn in Hl. destruct (V_eq_dec x (sch_eq_var e)) as [Ex|n]; [|discriminate].
      unfold Spec.eval_query_check.q_carry in Hc.
      cbn [Spec.eval_query_check.q_path Spec.eval_query_check.q_compose] in Hc.
      rewrite Hbb in Hc.
      cbn [Spec.eval_query_check.q_apply] in Hc.
      injection Hc as <-. subst x. reflexivity.
    - injection Eb as Eb. subst b0.
      pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ H) as Hlk.
      cbn in Hlk.
      destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_carry_fk
        V_eq_dec En2_eq_dec Fk2_eq_dec Q1 _ _ _ _ _ _ _ Hlk Hc)
        as (T & v' & HT1 & HA & Hc').
      destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape
        En2_eq_dec Fk2_eq_dec Q1 _ _ HT1)
        as (e1 & e2 & b1 & b2 & c & Hlk' & Hb2 & Hb1 & Hc0 & ETs).
      rewrite Hlk in Hlk'. injection Hlk' as E1 E2. subst e1 e2.
      rewrite Hbb in Hb2. injection Hb2 as E3. subst b2. subst T.
      assert (Hv' : Spec.base_term_type.has_sort obj_test (FDECLS b1) [] [] v'
                      (Spec.base_term_type.s_en enx)).
      { refine (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_apply obj_test
                  (Spec.base_instance_check.ic_decls java_tys (qb_frozen (q_src Q1) bb))
                  (Spec.base_instance_check.ic_decls java_tys (qb_frozen (q_src Q1) b1))
                  eq_refl eq_refl V_eq_dec V_eq_dec _ _
                  _ (Spec.base_term_type.s_en enx) Hv enx eq_refl v' HA).
        intros g en3 Hm.
        apply (Proofs.base_term_type.maps_to_lookup V_eq_dec) in Hm.
        apply (Proofs.eval_query_check.assoc_in_of_lookup V_eq_dec) in Hm.
        destruct (HTh k _ en1 en2 g en3 Hlk HT1 Hm) as (u & Hu & Hs).
        exists u. split; [exact Hu|exact Hs]. }
      refine (eq_trans _ (IHhas_sort en1 eq_refl b1 Hb1 v' enx Hv' l Hc')).
      cbn [col_sch_lift Spec.base_decide_sound.tm_subst].
      refine (cv_tr_prov_famA_step V_eq_dec _ _ _ _ v v' _ HA).
      + intro w. cbn [Spec.base_transform.tf_gens].
        transitivity
          (match q_fk_of Fk2_eq_dec Q1 k with
           | Some c0 =>
               match Spec.base_term_type.assoc_lookup V_eq_dec w (qk_gens c0) with
               | Some s => ecl_cv_subst
                   (TR (Spec.base_decide_sound.tm_subst sg (col_sch_lift arg))) s
               | None => t_var w
               end
           | None => t_var w
           end); [reflexivity|].
        unfold q_fk_of. rewrite Hc0. reflexivity.
      + exact (cv_tr_prov_famA_shape Fk1_eq_dec En1_eq_dec V_eq_dec obj_test _ v enx Hv).
    - destruct g.
  Qed.

  Lemma cv_tr_prov_famA_schs : inst_sch Pc = q_src Q1 /\ inst_sch P2 = q_dst Q1.
  Proof.
    pose proof (Proofs.eval_comp_law_coeval_s_sch.ecl_cv_sch_proof
      TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as (H1 & _ & H3).
    split; [exact H1|exact H3].
  Qed.

  Lemma cv_tr_prov_famA :
    forall e s sg,
      In e (sch_eqs (q_dst Q1)) ->
      SO2 [(sch_eq_var e, inr (sch_eq_en e))] (col_sch_lift (sch_eq_lhs e)) = Some s ->
      SO2 [(sch_eq_var e, inr (sch_eq_en e))] (col_sch_lift (sch_eq_rhs e)) = Some s ->
      MORPH2 [] [(sch_eq_var e, inr (sch_eq_en e))] sg ->
      Psi s (Spec.base_decide_sound.tm_subst sg (col_sch_lift (sch_eq_lhs e)))
            (Spec.base_decide_sound.tm_subst sg (col_sch_lift (sch_eq_rhs e))).
  Proof.
    intros e s sg He Hl _ Hm.
    destruct cv_tr_prov_famA_schs as (HschC & Hsch2).
    pose proof Hctx as (_ & _ & Hqok1 & _ & _ & _ & Hts2 & _).
    pose proof Hqok1 as (_ & _ & Hwf2 & Hdr & Hchk & Hsks & Hnd1).
    pose proof Hwf2 as (_ & _ & _ & _ & _ & Heqs).
    destruct (Heqs e He) as (_ & s0 & Hsl & Hsr).
    destruct Hts2 as (Hts2 & Hat2).
    (* the left side has an entity sort rn in P2's collage *)
    assert (Hat' : sch_atts (inst_sch P2) = []) by (rewrite Hsch2; exact Hat2).
    assert (Hso' : Spec.base_sig.sig_sorts
                     (Spec.base_typeside.ts_sig (sch_ts (inst_sch P2))) = [])
      by (rewrite Hsch2, Hts2; reflexivity).
    assert (Hsl' : Spec.base_schema_check.sch_has_sort java_tys obj_test
                     (inst_sch P2) e (sch_eq_lhs e) s0) by (rewrite Hsch2; exact Hsl).
    destruct (Proofs.eval_comp_law_o1eqs_s_t_models.oe_t_models_sort java_tys
      obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec G3D K3D
      Obj_eq_dec En2_eq_dec P2 Hat' Hso' e (sch_eq_lhs e) s0 Hsl')
      as (rn & Es0 & HSl).
    rewrite HSl in Hl. injection Hl as <-. subst s0.
    (* eqc_ok of Q1 at e *)
    destruct (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym Fk1
       Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of1 qfuel fk_dv1 Q1 Hchk) as (_ & Hteq & Hfkv).
    destruct (Hteq e He) as [(ty & Hty & _) | (rn' & br & Hrn & Hbr & Hall)].
    { exfalso.
      unfold Spec.eval_query_check.q_dst_type in Hty.
      apply (Proofs.base_term_type.term_type_correct_proof) in Hty.
      pose proof (Proofs.base_term_type.has_sort_unique_proof _ _ _ _ _ _ _ _ _ _
        obj_test _ _ _ _ _ _ Hty Hsl) as Hu.
      discriminate Hu. }
    unfold Spec.eval_query_check.q_dst_type in Hrn.
    apply (Proofs.base_term_type.term_type_correct_proof) in Hrn.
    pose proof (Proofs.base_term_type.has_sort_unique_proof _ _ _ _ _ _ _ _ _ _
      obj_test _ _ _ _ _ _ Hrn Hsl) as Hu.
    injection Hu as Hu. subst rn'.
    (* the generator images of Q1's foreign keys are sorted *)
    assert (HTh : HThT).
    { intros k T0 e1 e2 x en Hlk HT.
      destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape
        En2_eq_dec Fk2_eq_dec Q1 k T0 HT)
        as (_ & _ & _ & _ & c & _ & _ & _ & Hc & _).
      refine (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fkvalid
        java_tys obj_test V_eq_dec En2_eq_dec Fk2_eq_dec
        Q1 d_of1 qfuel false k T0 e1 e2 Ty_eq_dec En1_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec _ Hlk HT x en).
      apply Hfkv. apply (proj2 (Proofs.eval_query_check.has_key_iff_lookup
        Fk2_eq_dec k (q_fks Q1))). exists c. exact Hc. }
    pose proof (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1
      Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
      En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec d_of1 qfuel fk_dv1 false Q1 (or_introl Hchk)) as (_ & Hsorted & _).
    destruct (Hsorted _ _ Hbr) as (Hgd & _).
    (* the ground instance sg x is of entity sch_eq_en e in P2 *)
    assert (Ht : EN2 (sch_eq_en e) (sg (sch_eq_var e))).
    { unfold EN2, Spec.base_saturate_correct.pres_en_term. apply Hm.
      unfold Spec.base_decide_sound.sort_of. cbn.
      destruct (V_eq_dec (sch_eq_var e) (sch_eq_var e)) as [_|n];
        [reflexivity|exfalso; apply n; reflexivity]. }
    cbn [Proofs.eval_comp_law_coeval_s_tr_prov_red.cv_tr_prov_Psi].
    intros u en (b1 & Hb1 & Hu).
    rewrite Hbr in Hb1. injection Hb1 as <-.
    pose proof (cv_tr_prov_famA_gens_out _ _ _ Hu) as Hgen.
    destruct (Hall u en Hgen) as (l & r' & Hcl & Hcr & be & Hbe & Hask).
    assert (Hmt : Spec.base_term_type.maps_to (qb_gens_of (qb_from br)) u en).
    { apply (Proofs.base_term_type.maps_to_iff_in_proof _ _ V_eq_dec).
      - intros k v1 v2 H1 H2.
        apply Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in in H1.
        apply Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_gens_in in H2.
        pose proof (Hnd1 _ _ Hbr) as Hnd.
        revert Hnd H1 H2. generalize (qb_from br) as L. intro L.
        induction L as [|[z w] L IH]; cbn; [contradiction|].
        intros Hnd [H1|H1] [H2|H2].
        + injection H1 as E1 E2. injection H2 as E3 E4. rewrite E2 in E4.
          injection E4 as E. exact E.
        + exfalso. inversion Hnd as [|? ? Hn _]. apply Hn.
          injection H1 as E1 E2. subst z. apply in_map_iff. exists (k, inl v2).
          split; [reflexivity|exact H2].
        + exfalso. inversion Hnd as [|? ? Hn _]. apply Hn.
          injection H2 as E1 E2. subst z. apply in_map_iff. exists (k, inl v1).
          split; [reflexivity|exact H1].
        + inversion Hnd as [|? ? _ Hnd']. exact (IH Hnd' H1 H2).
      - exact Hgen. }
    assert (Hv : Spec.base_term_type.has_sort obj_test (FDECLS br) [] []
                   (@t_gen V Ty Sym Fk1 Att1 V V Obj u) (Spec.base_term_type.s_en en)).
    { apply Spec.base_term_type.hs_gen.
      - exact Hmt.
      - cbn. apply (Hgd u en Hgen). }
    (* the carried sides are sorted, so provably equal, in the frozen block *)
    pose proof (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_main
      java_tys obj_test V_eq_dec En2_eq_dec Fk2_eq_dec Q1 HTh e (sch_eq_lhs e) _
      Hsl rn eq_refl br be Hbr Hbe _ en Hv l Hcl) as Hlt.
    pose proof (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_main
      java_tys obj_test V_eq_dec En2_eq_dec Fk2_eq_dec Q1 HTh e (sch_eq_rhs e) _
      Hsr rn eq_refl br be Hbr Hbe _ en Hv r' Hcr) as Hrt.
    pose proof (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_sort
      java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec _ l en Hlt) as HSl'.
    pose proof (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_sort
      java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec _ r' en Hrt) as HSr'.
    assert (Hpf : Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
                    Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
                    En1_eq_dec (qb_frozen (q_src Q1) be) l r').
    { pose proof (Hdr (sch_eq_en e)) as Hright.
      unfold Spec.sd_natural.sdn_decider_right in Hright.
      unfold Spec.eval_query_check.q_dp, Spec.base_decide.ask in Hask.
      destruct (d_of1 (sch_eq_en e) qfuel (inst_collage (qb_frozen (q_src Q1) be)))
        as [qq | why] eqn:Hb; [|discriminate Hask].
      pose proof (Hright qfuel _ qq Hb) as Hans.
      unfold Spec.base_decide_sound.answers_right in Hans.
      assert (Hqok : Spec.base_decide_sound.question_ok
                       V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                       V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec
                       (Spec.base_saturate_correct.col_theory
                          (inst_collage (qb_frozen (q_src Q1) be)))
                       [] l r').
      { split.
        - intros x s1 Hin. inversion Hin.
        - exists (inr en). split; assumption. }
      exact (proj1 (Hans [] l r' Hqok) Hask). }
    (* carry the frozen proof to Pc along TR (sg x) *)
    pose proof (HFI V Ty En1 Sym Fk1 Att1 GG KK Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec (q_src Q1) be Pc
      (TR (sg (sch_eq_var e))) HschC (Hsks _ _ Hbe)
      (fun v en0 Hin => HTS TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx (sch_eq_en e) (sg (sch_eq_var e)) be v en0
                          Ht Hbe Hin)
      (fun w Hw => HTW HTS HFI TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx (sch_eq_en e) (sg (sch_eq_var e)) be w
                     Ht Hbe Hw)
      l r' Hpf) as Hfin.
    pose proof (cv_tr_prov_famA_carry e sg HTh (sch_eq_lhs e) _ Hsl rn eq_refl br Hbr
      _ en Hv l Hcl) as El.
    pose proof (cv_tr_prov_famA_carry e sg HTh (sch_eq_rhs e) _ Hsr rn eq_refl br Hbr
      _ en Hv r' Hcr) as Er.
    rewrite cv_kit_subst_gen in El, Er.
    rewrite El, Er. exact Hfin.
  Qed.

End FamA.

Print Assumptions cv_tr_prov_famA.
