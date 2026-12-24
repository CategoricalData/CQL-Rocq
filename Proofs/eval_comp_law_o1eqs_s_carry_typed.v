(* Step ecl_oe_carry_typed of eval-comp-law. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_collage Spec.base_transform
  Spec.base_instance_check Spec.base_transform_shape Spec.base_transform_check
  Spec.pi_inst Spec.base_typeside Spec.base_sig.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.eval_query_check
  Proofs.check_sort_to_sort_of Proofs.sort_with_check_agree.
From CqlCoq Require Import Proofs.eval_comp_law_o1eqs_iface.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma oe_carry_typed_objs {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En) :
  has_sort obj_test D [] [] t s -> forall en, s = s_en en ->
  Spec.base_collage.term_objs t = [].
Proof.
  intro H. induction H; intros e0 E; try discriminate E; cbn; try reflexivity.
  eapply IHhas_sort. reflexivity.
Qed.

Lemma oe_carry_typed_apply {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D1 : term_decls Ty En Sym Fk Att Gen1 Sk1 Cls)
    (D2 : term_decls Ty En Sym Fk Att Gen2 Sk2 Cls)
    (Hfk : td_fks D2 = td_fks D1) (Hens : td_ens D2 = td_ens D1)
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (Hg : forall g en, maps_to (td_gens D1) g en ->
            exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec T g = Some u
                      /\ has_sort obj_test D2 [] [] u (s_en en)) :
  forall (t : term V Ty Sym Fk Att Gen1 Sk1 Obj) s,
    has_sort obj_test D1 [] [] t s -> forall en, s = s_en en ->
    forall u, Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u ->
      has_sort obj_test D2 [] [] u s.
Proof.
  intros t s H. induction H; intros e0 E u Hu; try discriminate E.
  - match goal with Hm : maps_to [] _ _ |- _ =>
      destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - cbn in Hu. revert Hu.
    case_eq (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec T arg);
      [intros a Ea Hu|intros e' Ea Hu; discriminate Hu].
    injection Hu as <-.
    injection E as <-.
    eapply hs_fk.
    + rewrite Hfk. eassumption.
    + eapply IHhas_sort; [reflexivity|exact Ea].
    + cbn. rewrite Hens. assumption.
  - cbn in Hu. destruct (Hg g en H) as (u' & Hu' & Hs).
    rewrite Hu' in Hu. injection Hu as <-. injection E as <-. exact Hs.
Qed.

Lemma oe_carry_typed_sort {V Ty En Sym Fk Att Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att V V Obj)
    (l : term V Ty Sym Fk Att V V Obj) (en : En) :
  has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] [] l (s_en en) ->
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P))
    [] l = Some (inr en).
Proof.
  intro H.
  pose proof (oe_carry_typed_objs obj_test _ l _ H en eq_refl) as Ho.
  pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec V_eq_dec V_eq_dec Obj_eq_dec P
    (@nil (Obj * Ty))) as Htbl.
  pose proof (Proofs.check_sort_to_sort_of.csso_complete obj_test V_eq_dec
    Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec V_eq_dec V_eq_dec
    Obj_eq_dec _ _ _ Htbl l _ H) as Hk.
  unfold Spec.base_decide_sound.sort_of. cbn.
  rewrite Ho in Hk. cbn in Hk.
  apply Hk. intros p Hp. exact Hp.
Qed.

Section CT.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Variables (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}).
  Variable Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma oe_carry_typed_fk_shape k T :
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl T ->
    exists e1 e2 b1 b2 c,
      assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2)
      /\ q_block_of En2_eq_dec Q e2 = Some b2
      /\ q_block_of En2_eq_dec Q e1 = Some b1
      /\ assoc_lookup Fk2_eq_dec k (q_fks Q) = Some c
      /\ T = Spec.base_transform.Build_transform (qb_frozen (q_src Q) b2)
                (qb_frozen (q_src Q) b1) (qk_gens c) (qk_sks c).
  Proof.
    unfold q_fk_transform, q_block_of, q_fk_of.
    destruct (assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q))) as [[e1 e2]|] eqn:E1;
      [|discriminate].
    destruct (assoc_lookup En2_eq_dec e2 (q_ens Q)) as [b2|] eqn:E2; [|discriminate].
    destruct (assoc_lookup En2_eq_dec e1 (q_ens Q)) as [b1|] eqn:E3; [|discriminate].
    destruct (assoc_lookup Fk2_eq_dec k (q_fks Q)) as [c|] eqn:E4; [|discriminate].
    intro H. injection H as <-. exists e1, e2, b1, b2, c. repeat split; assumption.
  Qed.

  Lemma oe_carry_typed_carry_fk k a v b l e1 e2 :
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
    Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec En2_eq_dec Fk2_eq_dec Q (t_fk k a) v b = inl l ->
    exists T v', q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl T
      /\ Spec.base_transform.tf_apply V_eq_dec V_eq_dec T v = inl v'
      /\ Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
            V_eq_dec En2_eq_dec Fk2_eq_dec Q a v' e1 = inl l.
  Proof.
    intro Hlk. unfold Spec.eval_query_check.q_carry. cbn [Spec.eval_query_check.q_path].
    destruct (Spec.eval_query_check.q_path V Ty Sym Fk2 Att2 Obj a) as [pl|] eqn:Ep; [|discriminate].
    cbn [Spec.eval_query_check.q_compose]. rewrite Hlk.
    destruct (Spec.eval_query_check.q_compose V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Fk2_eq_dec Q pl e1)
      as [ts|f] eqn:Ec; [|discriminate].
    destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [T|m] eqn:Et; [|discriminate].
    cbn [Spec.eval_query_check.q_apply].
    destruct (Spec.base_transform.tf_apply V_eq_dec V_eq_dec T v) as [v'|m] eqn:Ea;
      [|discriminate].
    intro H. exists T, v'. split; [reflexivity|]. split; [exact Ea|].
    exact H.
  Qed.

  Lemma oe_carry_typed_fkvalid d_of fuel dv k T e1 e2
      Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Hv : Spec.eval_query_check.q_fk_valid java_tys obj_test V_eq_dec
              Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec d_of fuel dv Q k) :
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl T ->
    forall x en, In (x, en) (inst_gens (Spec.base_transform.tf_src T)) ->
      exists u, assoc_lookup V_eq_dec x (Spec.base_transform.tf_gens T) = Some u
        /\ has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                              (Spec.base_transform.tf_dst T)) [] [] u (s_en en).
  Proof.
    intros Hlk HT x en Hin.
    destruct (Hv e1 e2 Hlk) as (T' & HT' & Hg & _).
    rewrite HT in HT'. injection HT' as <-.
    destruct (Hg x en Hin) as (u & Hu & Hty).
    exists u. split; [exact Hu|].
    apply (proj1 (Proofs.base_term_type.term_type_correct_proof V Ty En1 Sym Fk1
      Att1 V V Obj Cls obj_test _ [] [] V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec u _)).
    exact Hty.
  Qed.

  Variable HTh : forall k T e1 e2 x en,
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl T ->
    In (x, en) (inst_gens (Spec.base_transform.tf_src T)) ->
    exists u, assoc_lookup V_eq_dec x (Spec.base_transform.tf_gens T) = Some u
      /\ has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                            (Spec.base_transform.tf_dst T)) [] [] u (s_en en).

  Lemma oe_carry_typed_main (eq0 : sch_eq V Ty En2 Sym Fk2 Att2 Obj) :
    forall (t : sch_term V Ty Sym Fk2 Att2 Obj) s,
      Spec.base_schema_check.sch_has_sort java_tys obj_test (q_dst Q) eq0 t s ->
      forall b, s = s_en b -> forall bb be,
        q_block_of En2_eq_dec Q b = Some bb ->
        q_block_of En2_eq_dec Q (sch_eq_en eq0) = Some be ->
        forall v en1,
          has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                              (qb_frozen (q_src Q) bb)) [] [] v (s_en en1) ->
          forall l,
            Spec.eval_query_check.q_carry V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj
              V_eq_dec En2_eq_dec Fk2_eq_dec Q t v b = inl l ->
            has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                                (qb_frozen (q_src Q) be)) [] [] l (s_en en1).
  Proof.
    intros t s H.
    unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
      Spec.base_schema_check.eq_ctxe in H.
    induction H; intros b0 Eb bb be Hbb Hbe v enx Hv l Hc; try discriminate Eb.
    - injection Eb as Eb. subst b0.
      pose proof (Proofs.base_term_type.maps_to_lookup V_eq_dec _ _ _ H) as Hl.
      cbn in Hl. destruct (V_eq_dec x (sch_eq_var eq0)) as [_|n]; [|discriminate].
      injection Hl as Hl. subst en.
      unfold Spec.eval_query_check.q_carry in Hc.
      cbn [Spec.eval_query_check.q_path Spec.eval_query_check.q_compose] in Hc.
      rewrite Hbb in Hc.
      cbn [Spec.eval_query_check.q_apply] in Hc.
      injection Hc as <-.
      rewrite Hbb in Hbe. injection Hbe as <-. exact Hv.
    - injection Eb as Eb. subst b0.
      pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ H) as Hlk.
      cbn in Hlk.
      destruct (oe_carry_typed_carry_fk _ _ _ _ _ _ _ Hlk Hc) as (T & v' & HT1 & HA & Hc').
      destruct (oe_carry_typed_fk_shape _ _ HT1) as (e1 & e2 & b1 & b2 & c & Hlk' & Hb2 & Hb1 & _ & ETs).
      rewrite Hlk in Hlk'. injection Hlk' as E1 E2. subst e1 e2.
      rewrite Hbb in Hb2. injection Hb2 as E3. subst b2.
      refine (IHhas_sort en1 eq_refl b1 be Hb1 Hbe v' enx _ l Hc').
      subst T.
      refine (oe_carry_typed_apply obj_test
                (Spec.base_instance_check.ic_decls java_tys (qb_frozen (q_src Q) bb))
                (Spec.base_instance_check.ic_decls java_tys (qb_frozen (q_src Q) b1))
                eq_refl eq_refl V_eq_dec V_eq_dec _ _
                _ (s_en enx) Hv enx eq_refl v' HA).
      intros g en3 Hm.
      apply (Proofs.base_term_type.maps_to_lookup V_eq_dec) in Hm.
      apply (Proofs.eval_query_check.assoc_in_of_lookup V_eq_dec) in Hm.
      destruct (HTh k _ en1 en2 g en3 Hlk HT1 Hm) as (u & Hu & Hs).
      exists u. split; [exact Hu|exact Hs].
    - destruct g.
  Qed.
End CT.


Lemma oe_carry_typed_gens_in {V En Ty : Type} (l : list (V * (En + Ty))) x e :
  In (x, e) (qb_gens_of l) -> In (x, inl e) l.
Proof.
  induction l as [|[y [en|ty]] l IH]; cbn; [contradiction| |].
  - intros [H|H]; [injection H as -> ->; left; reflexivity|right; apply IH, H].
  - intro H. right. apply IH, H.
Qed.

Theorem ecl_oe_carry_typed_proof : ecl_oe_carry_typed.
Proof.
  unfold ecl_oe_carry_typed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    Hctx eq t b br be u en1 l Heq Hs Hbr Hbe Hu Hcar.
  destruct Hctx as (_ & _ & Hqok1 & _).
  destruct Hqok1 as (_ & _ & _ & _ & Hchk & _ & Hnd1).
  pose proof (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec d_of1 qfuel fk_dv1 Q1 Hchk) as (_ & _ & Hfkv).
  pose proof (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1
    Att1 En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec d_of1 qfuel fk_dv1 false Q1 (or_introl Hchk)) as (_ & Hsorted & _).
  destruct (Hsorted _ _ Hbr) as (Hgd & _).
  assert (Hmt : maps_to (qb_gens_of (qb_from br)) u en1).
  { apply (Proofs.base_term_type.maps_to_iff_in_proof _ _ V_eq_dec).
    - intros k v1 v2 H1 H2.
      apply oe_carry_typed_gens_in in H1. apply oe_carry_typed_gens_in in H2.
      pose proof (Hnd1 _ _ Hbr) as Hnd.
      revert Hnd H1 H2. generalize (qb_from br) as L. intro L.
      induction L as [|[z w] L IH]; cbn; [contradiction|].
      intros Hnd [H1|H1] [H2|H2].
      + injection H1 as E1 E2. injection H2 as E3 E4. rewrite E2 in E4.
        injection E4 as E. exact E.
      + exfalso. inversion Hnd as [|? ? Hn _]. apply Hn.
        injection H1 as E1 E2. subst z. apply in_map_iff. exists (k, inl v2). split; [reflexivity|exact H2].
      + exfalso. inversion Hnd as [|? ? Hn _]. apply Hn.
        injection H2 as E1 E2. subst z. apply in_map_iff. exists (k, inl v1). split; [reflexivity|exact H1].
      + inversion Hnd as [|? ? _ Hnd']. exact (IH Hnd' H1 H2).
    - exact Hu. }
  assert (Hv : has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                (qb_frozen (q_src Q1) br)) [] [] (@t_gen V Ty Sym Fk1 Att1 V V Obj u) (s_en en1)).
  { apply hs_gen.
    - exact Hmt.
    - cbn. apply (Hgd u en1 Hu). }
  assert (HTh : forall k T0 e1 e2 x en,
    assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
    q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl T0 ->
    In (x, en) (inst_gens (Spec.base_transform.tf_src T0)) ->
    exists u0, assoc_lookup V_eq_dec x (Spec.base_transform.tf_gens T0) = Some u0
      /\ has_sort obj_test (Spec.base_instance_check.ic_decls java_tys
                            (Spec.base_transform.tf_dst T0)) [] [] u0 (s_en en)).
  { intros k T0 e1 e2 x en Hlk HT.
    destruct (oe_carry_typed_fk_shape En2_eq_dec Fk2_eq_dec Q1 k T0 HT)
      as (_ & _ & _ & _ & c & _ & _ & _ & Hc & _).
    refine (oe_carry_typed_fkvalid java_tys obj_test V_eq_dec En2_eq_dec Fk2_eq_dec
      Q1 d_of1 qfuel false k T0 e1 e2 Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec _ Hlk HT x en).
    apply Hfkv. apply (proj2 (Proofs.eval_query_check.has_key_iff_lookup
      Fk2_eq_dec k (q_fks Q1))). exists c. exact Hc. }
  pose proof (oe_carry_typed_main java_tys obj_test V_eq_dec En2_eq_dec Fk2_eq_dec
    Q1 HTh eq t _ Hs b eq_refl br be Hbr Hbe (t_gen u) en1 Hv l Hcar) as Hl.
  exact (oe_carry_typed_sort java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec _ l en1 Hl).
Qed.

Print Assumptions ecl_oe_carry_typed_proof.
