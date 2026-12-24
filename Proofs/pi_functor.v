(* Proofs for Spec/pi_functor.v.
   PROVED (Qed, closed under the global context):
     pi_functor_comp_proof: Spec.pi_functor.pi_functor_comp
       assembled from pf_comp_src_dst, pf_comp_map (row map, first-match argument of
       pt_find: sections GenFree, PartFacts, FindSame, CompMap) and pf_comp_vals.
     pi_functor_id_proof: Spec.pi_functor.pi_functor_id
       assembled from pf_id_src_dst, pf_id_vals and pf_id_map (section IdMap). Row map:
       under tf_id the image assignment of row j (alpha) is pe_assign alpha (NoDup gens from
       delta_ynames_distinct); pt_find returns some i whose element e agrees; if i <> j then
       pe_assign e = pe_assign alpha (pf_assign_eq) and pe_nulls e = pe_nulls alpha
       (pf_choice_eq, using pi_values_distinct and pf_dec_fits), contradicting
       pi_rows_distinct_proof.
   *)
From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_transform_id_comp Spec.base_mapping Spec.base_term_type
  Spec.pi_inst Spec.pi_trans.
From CqlCoq Require Spec.base_schema.
From CqlCoq Require Spec.pi_functor.
From CqlCoq Require Proofs.pi_trans Proofs.base_term Proofs.base_transform_id_comp
  Proofs.pi_inst Proofs.base_saturate_roundtrip.
From CqlCoq Require Spec.pi_values_distinct Proofs.delta_ynames_distinct
  Proofs.pi_values_distinct.
Set Warnings "-register-all".

Section IdSrcDst.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  (* The source and target parts of the identity law. *)
  Lemma pf_id_src_dst
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Gen Sk Obj) :
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dI dI dY fuel size M (Spec.base_transform_id_comp.tf_id I)
    = Spec.pi_trans.ptr_ok o ->
    Spec.pi_trans.pto_src o = Spec.pi_trans.pto_dst o.
  Proof.
    intro H.
    eapply Proofs.pi_trans.pi_trans_inv in H.
    destruct H as (PO1 & IT2 & PO2 & E1 & E2 & E3 & E4).
    eapply Proofs.pi_trans.of_outs_facts in E4.
    destruct E4 as (S1 & S2 & _).
    rewrite S1, S2.
    cbn [Spec.base_transform_id_comp.tf_id Spec.base_transform.tf_src
         Spec.base_transform.tf_dst] in E1, E3.
    rewrite E1 in E3. injection E3 as <-. reflexivity.
  Qed.

End IdSrcDst.

Section CompSrcDst.
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Pres2_eq_dec : forall I J : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
      {I = J} + {I <> J}.

  (* A composite has t's source and u's target. *)
  Lemma pf_comp_tf_src_dst
      (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
      (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
      (c : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj) :
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.base_transform.tf_src c = Spec.base_transform.tf_src t
    /\ Spec.base_transform.tf_dst c = Spec.base_transform.tf_dst u.
  Proof.
    intro H. unfold Spec.base_transform_id_comp.tf_comp in H.
    destruct (Pres2_eq_dec (Spec.base_transform.tf_dst t) (Spec.base_transform.tf_src u))
      as [_|_]; [|discriminate].
    repeat match type of H with
           | context [match ?x with inl _ => _ | inr _ => _ end] => destruct x eqn:?
           end; try discriminate.
    injection H as <-. cbn. split; reflexivity.
  Qed.

End CompSrcDst.

Section CompLaw.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls : Type.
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
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y}.
  Variable Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable Pres2_eq_dec :
    forall I J : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj,
      {I = J} + {I <> J}.

  (* Source and target parts of the composite law. *)
  Lemma pf_comp_src_dst
      (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dI3 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
      (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
      (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj)
      (ot : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen2 Sk2 Obj)
      (ou : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen2 Sk2 Gen3 Sk3 Obj)
      (oc : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen3 Sk3 Obj) :
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M t = Spec.pi_trans.ptr_ok ot ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI2 dI3 dY fuel size M u = Spec.pi_trans.ptr_ok ou ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI1 dI3 dY fuel size M c = Spec.pi_trans.ptr_ok oc ->
    Spec.pi_trans.pto_src oc = Spec.pi_trans.pto_src ot
    /\ Spec.pi_trans.pto_dst oc = Spec.pi_trans.pto_dst ou.
  Proof.
    intros Hc Ht Hu Hcc.
    eapply pf_comp_tf_src_dst in Hc.
    destruct Hc as [Es Ed].
    eapply Proofs.pi_trans.pi_trans_inv in Ht.
    destruct Ht as (PO1t & IT2t & PO2t & F1t & _ & _ & G4t).
    eapply Proofs.pi_trans.pi_trans_inv in Hu.
    destruct Hu as (PO1u & IT2u & PO2u & F1u & _ & F3u & G4u).
    eapply Proofs.pi_trans.pi_trans_inv in Hcc.
    destruct Hcc as (PO1c & IT2c & PO2c & F1c & _ & F3c & G4c).
    eapply Proofs.pi_trans.of_outs_facts in G4t.
    destruct G4t as (Ot_src & _ & _).
    eapply Proofs.pi_trans.of_outs_facts in G4u.
    destruct G4u as (_ & Ou_dst & _).
    eapply Proofs.pi_trans.of_outs_facts in G4c.
    destruct G4c as (Oc_src & Oc_dst & _).
    assert (h1 : PO1c = PO1t) by (rewrite Es, F1t in F1c; congruence).
    assert (h2 : PO2c = PO2u) by (rewrite Ed, F3u in F3c; congruence).
    rewrite Oc_src, Ot_src, Oc_dst, Ou_dst.
    split; assumption.
  Qed.

End CompLaw.

(* ------------------------------------------------------------------ *)
(* Facts about tf_apply on the identity transform and on a composite.  *)
(* ------------------------------------------------------------------ *)

Section TermFacts.
  Local Abbreviation EqD A := (forall x y : A, {x = y} + {x <> y}).
  Local Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
  Local Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
  Local Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
  Local Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
  Local Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
  Local Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
  Local Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

  Lemma assoc_map_inv {K E X : Type} (eqd : EqD K) (f : K -> X) (k : K) (L : list (K * E)) (y : X) :
    Spec.base_term_type.assoc_lookup eqd k (map (fun p => (fst p, f (fst p))) L) = Some y ->
    y = f k.
  Proof.
    induction L as [|[k' e'] L IH]; simpl; [discriminate|].
    destruct (eqd k k') as [<-|n]; [intro H; injection H as <-; reflexivity | exact IH].
  Qed.

  Lemma tf_id_apply_list {V Ty En Sym Fk Att Gen Sk Obj : Type}
      (Gd : EqD Gen) (Sd : EqD Sk) (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (args : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) ys :
    Forall (fun x => forall y, Spec.base_transform.tf_apply Gd Sd (Spec.base_transform_id_comp.tf_id I) x = inl y -> y = x) args ->
    Proofs.base_transform_id_comp.tfa_list Gd Sd (Spec.base_transform_id_comp.tf_id I) args = inl ys ->
    ys = args.
  Proof.
    revert ys. induction args as [|x xs IH]; intros ys HF H.
    - exact (Proofs.base_transform_id_comp.tfa_list_nil_inv _ _ _ _ H).
    - apply Proofs.base_transform_id_comp.tfa_list_cons_inv in H.
      destruct H as (y & ys' & -> & Hx & Hxs).
      inversion HF as [|x0 xs0 Hx1 Hxs1]; subst.
      rewrite (Hx1 y Hx), (IH ys' Hxs1 Hxs). reflexivity.
  Qed.

  (* N9: the identity transform acts as the identity on terms. *)
  Lemma tf_id_apply {V Ty En Sym Fk Att Gen Sk Obj : Type}
      (Gd : EqD Gen) (Sd : EqD Sk) (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (x : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
    forall y, Spec.base_transform.tf_apply Gd Sd (Spec.base_transform_id_comp.tf_id I) x = inl y -> y = x.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun x => forall y, Spec.base_transform.tf_apply Gd Sd (Spec.base_transform_id_comp.tf_id I) x = inl y -> y = x)
      _ _ _ _ _ _ _ x).
    - intros v y H. cbn in H. injection H as <-. reflexivity.
    - intros f args IH y H.
      apply Proofs.base_transform_id_comp.tfa_sym_inv in H. destruct H as (ys & Hl & ->).
      rewrite (tf_id_apply_list _ _ _ _ _ IH Hl). reflexivity.
    - intros a arg IH y H.
      apply Proofs.base_transform_id_comp.tfa_att_inv in H. destruct H as (b & Hb & ->).
      rewrite (IH b Hb). reflexivity.
    - intros k arg IH y H.
      apply Proofs.base_transform_id_comp.tfa_fk_inv in H. destruct H as (b & Hb & ->).
      rewrite (IH b Hb). reflexivity.
    - intros g y H.
      apply Proofs.base_transform_id_comp.tfa_gen_inv in H.
      unfold Spec.base_transform.tf_gen_img, Spec.base_transform_id_comp.tf_id in H.
      cbn [Spec.base_transform.tf_gens] in H.
      exact (assoc_map_inv Gd (fun k => Spec.base_term.t_gen k) g _ y H).
    - intros s y H.
      apply Proofs.base_transform_id_comp.tfa_sk_inv in H.
      unfold Spec.base_transform.tf_sk_img, Spec.base_transform_id_comp.tf_id in H.
      cbn [Spec.base_transform.tf_sks] in H.
      exact (assoc_map_inv Sd (fun k => Spec.base_term.t_sk k) s _ y H).
    - intros o ty y H. cbn in H. injection H as <-. reflexivity.
  Qed.

  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}.
  Variable Gd1 : EqD Gen1.
  Variable Sd1 : EqD Sk1.
  Variable Gd2 : EqD Gen2.
  Variable Sd2 : EqD Sk2.
  Variable Pd2 : forall I J : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
      {I = J} + {I <> J}.
  Variable t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variable u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj.

  Lemma tc_gens_lookup gs l g w :
    Spec.base_transform_id_comp.tc_gens Gd1 Gd2 Sd2 t u gs = inl l ->
    Spec.base_term_type.assoc_lookup Gd1 g l = Some w ->
    exists v, Spec.base_transform.tf_gen_img Gd1 t g = Some v
      /\ Spec.base_transform.tf_apply Gd2 Sd2 u v = inl w.
  Proof.
    revert l. induction gs as [|[g0 e0] gs IH]; intros l H Hl; cbn in H.
    - injection H as <-. discriminate.
    - destruct (Spec.base_transform.tf_gen_img Gd1 t g0) as [v|] eqn:Ev; [|discriminate].
      destruct (Spec.base_transform.tf_apply Gd2 Sd2 u v) as [w0|m] eqn:Ew; [|discriminate].
      destruct (Spec.base_transform_id_comp.tc_gens Gd1 Gd2 Sd2 t u gs) as [l'|e] eqn:El; [|discriminate].
      injection H as <-. cbn in Hl.
      destruct (Gd1 g g0) as [<-|n].
      + injection Hl as <-. exists v. split; assumption.
      + exact (IH l' eq_refl Hl).
  Qed.

  Lemma tc_sks_lookup ss l s w :
    Spec.base_transform_id_comp.tc_sks Sd1 Gd2 Sd2 t u ss = inl l ->
    Spec.base_term_type.assoc_lookup Sd1 s l = Some w ->
    exists v, Spec.base_transform.tf_sk_img Sd1 t s = Some v
      /\ Spec.base_transform.tf_apply Gd2 Sd2 u v = inl w.
  Proof.
    revert l. induction ss as [|[s0 e0] ss IH]; intros l H Hl; cbn in H.
    - injection H as <-. discriminate.
    - destruct (Spec.base_transform.tf_sk_img Sd1 t s0) as [v|] eqn:Ev; [|discriminate].
      destruct (Spec.base_transform.tf_apply Gd2 Sd2 u v) as [w0|m] eqn:Ew; [|discriminate].
      destruct (Spec.base_transform_id_comp.tc_sks Sd1 Gd2 Sd2 t u ss) as [l'|e] eqn:El; [|discriminate].
      injection H as <-. cbn in Hl.
      destruct (Sd1 s s0) as [<-|n].
      + injection Hl as <-. exists v. split; assumption.
      + exact (IH l' eq_refl Hl).
  Qed.

  Variable c : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj.
  Variable Hcomp : Spec.base_transform_id_comp.tf_comp Gd1 Sd1 Gd2 Sd2 Pd2 t u = inl c.

  Lemma comp_gen_lookup g w :
    Spec.base_transform.tf_gen_img Gd1 c g = Some w ->
    exists v, Spec.base_transform.tf_gen_img Gd1 t g = Some v
      /\ Spec.base_transform.tf_apply Gd2 Sd2 u v = inl w.
  Proof.
    intro Hg. unfold Spec.base_transform_id_comp.tf_comp in Hcomp.
    destruct (Pd2 _ _) as [_|_]; [|discriminate].
    destruct (Spec.base_transform_id_comp.tc_gens Gd1 Gd2 Sd2 t u
                (Spec.base_instance.inst_gens (Spec.base_transform.tf_src t))) as [gs|e] eqn:E1;
      [|discriminate].
    destruct (Spec.base_transform_id_comp.tc_sks Sd1 Gd2 Sd2 t u
                (Spec.base_instance.inst_sks (Spec.base_transform.tf_src t))) as [ss|e] eqn:E2;
      [|discriminate].
    injection Hcomp as <-. unfold Spec.base_transform.tf_gen_img in Hg. cbn [Spec.base_transform.tf_gens] in Hg.
    exact (tc_gens_lookup _ _ _ _ E1 Hg).
  Qed.

  Lemma comp_sk_lookup s w :
    Spec.base_transform.tf_sk_img Sd1 c s = Some w ->
    exists v, Spec.base_transform.tf_sk_img Sd1 t s = Some v
      /\ Spec.base_transform.tf_apply Gd2 Sd2 u v = inl w.
  Proof.
    intro Hg. unfold Spec.base_transform_id_comp.tf_comp in Hcomp.
    destruct (Pd2 _ _) as [_|_]; [|discriminate].
    destruct (Spec.base_transform_id_comp.tc_gens Gd1 Gd2 Sd2 t u
                (Spec.base_instance.inst_gens (Spec.base_transform.tf_src t))) as [gs|e] eqn:E1;
      [|discriminate].
    destruct (Spec.base_transform_id_comp.tc_sks Sd1 Gd2 Sd2 t u
                (Spec.base_instance.inst_sks (Spec.base_transform.tf_src t))) as [ss|e] eqn:E2;
      [|discriminate].
    injection Hcomp as <-. unfold Spec.base_transform.tf_sk_img in Hg. cbn [Spec.base_transform.tf_sks] in Hg.
    exact (tc_sks_lookup _ _ _ _ E2 Hg).
  Qed.

  Lemma comp_apply_list args :
    Forall (fun x => forall y, Spec.base_transform.tf_apply Gd1 Sd1 c x = inl y ->
        exists x', Spec.base_transform.tf_apply Gd1 Sd1 t x = inl x'
                /\ Spec.base_transform.tf_apply Gd2 Sd2 u x' = inl y) args ->
    forall ys, Proofs.base_transform_id_comp.tfa_list Gd1 Sd1 c args = inl ys ->
      exists xs, Proofs.base_transform_id_comp.tfa_list Gd1 Sd1 t args = inl xs
              /\ Proofs.base_transform_id_comp.tfa_list Gd2 Sd2 u xs = inl ys.
  Proof.
    induction args as [|x xs IH]; intros HF ys H.
    - rewrite (Proofs.base_transform_id_comp.tfa_list_nil_inv _ _ _ _ H).
      exists []. split; reflexivity.
    - apply Proofs.base_transform_id_comp.tfa_list_cons_inv in H.
      destruct H as (y & ys' & -> & Hx & Hxs).
      inversion HF as [|x0 xs0 Hx1 Hxs1]; subst.
      destruct (Hx1 y Hx) as (x' & Ht & Hu).
      destruct (IH Hxs1 ys' Hxs) as (xs' & Ht' & Hu').
      exists (x' :: xs'). split.
      + rewrite Proofs.base_transform_id_comp.tfa_list_cons_eq, Ht, Ht'. reflexivity.
      + rewrite Proofs.base_transform_id_comp.tfa_list_cons_eq, Hu, Hu'. reflexivity.
  Qed.

  (* N10: a composite acts as the two transforms in turn. *)
  Lemma comp_apply (x : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj) :
    forall y, Spec.base_transform.tf_apply Gd1 Sd1 c x = inl y ->
      exists x', Spec.base_transform.tf_apply Gd1 Sd1 t x = inl x'
              /\ Spec.base_transform.tf_apply Gd2 Sd2 u x' = inl y.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun x => forall y, Spec.base_transform.tf_apply Gd1 Sd1 c x = inl y ->
        exists x', Spec.base_transform.tf_apply Gd1 Sd1 t x = inl x'
                /\ Spec.base_transform.tf_apply Gd2 Sd2 u x' = inl y)
      _ _ _ _ _ _ _ x).
    - intros v y H. cbn in H. injection H as <-. exists (Spec.base_term.t_var v). split; reflexivity.
    - intros f args IH y H.
      apply Proofs.base_transform_id_comp.tfa_sym_inv in H. destruct H as (ys & Hl & ->).
      destruct (comp_apply_list args IH ys Hl) as (xs & Ht & Hu).
      exists (Spec.base_term.t_sym f xs). split.
      + rewrite Proofs.base_transform_id_comp.tfa_eq_sym, Ht. reflexivity.
      + rewrite Proofs.base_transform_id_comp.tfa_eq_sym, Hu. reflexivity.
    - intros a arg IH y H.
      apply Proofs.base_transform_id_comp.tfa_att_inv in H. destruct H as (b & Hb & ->).
      destruct (IH b Hb) as (x' & Ht & Hu).
      exists (Spec.base_term.t_att a x'). split.
      + rewrite Proofs.base_transform_id_comp.tfa_eq_att, Ht. reflexivity.
      + rewrite Proofs.base_transform_id_comp.tfa_eq_att, Hu. reflexivity.
    - intros k arg IH y H.
      apply Proofs.base_transform_id_comp.tfa_fk_inv in H. destruct H as (b & Hb & ->).
      destruct (IH b Hb) as (x' & Ht & Hu).
      exists (Spec.base_term.t_fk k x'). split.
      + rewrite Proofs.base_transform_id_comp.tfa_eq_fk, Ht. reflexivity.
      + rewrite Proofs.base_transform_id_comp.tfa_eq_fk, Hu. reflexivity.
    - intros g y H.
      apply Proofs.base_transform_id_comp.tfa_gen_inv in H.
      destruct (comp_gen_lookup g y H) as (v & Hv & Hu).
      exists v. split; [exact (Proofs.base_transform_id_comp.tfa_gen_of _ _ _ _ _ Hv) | exact Hu].
    - intros s y H.
      apply Proofs.base_transform_id_comp.tfa_sk_inv in H.
      destruct (comp_sk_lookup s y H) as (v & Hv & Hu).
      exists v. split; [exact (Proofs.base_transform_id_comp.tfa_sk_of _ _ _ _ _ Hv) | exact Hu].
    - intros o ty y H. cbn in H. injection H as <-.
      exists (Spec.base_term.t_obj o ty). split; reflexivity.
  Qed.
End TermFacts.

(* ------------------------------------------------------------------ *)
(* Data values.                                                        *)
(* ------------------------------------------------------------------ *)

(* pf_vals_after's inner loop, named. *)
Fixpoint pfv_go {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj Att2 : Type}
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (l : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj))
    : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj)
      + Spec.base_transform.tf_missing Gen2 Sk2 :=
  match l with
  | [] => inl []
  | (a, v) :: l' =>
      match Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u v with
      | inr m => inr m
      | inl w =>
          match pfv_go Gen2_eq_dec Sk2_eq_dec u l' with
          | inl ws => inl ((a, w) :: ws)
          | inr m => inr m
          end
      end
  end.

Lemma pfv_go_ok {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj Att2 : Type}
    (Gd : forall x y : Gen2, {x = y} + {x <> y})
    (Sd : forall x y : Sk2,  {x = y} + {x <> y})
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (A B : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj))
    (C : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj)) :
  Forall2 (fun x y => fst y = fst x /\ Spec.base_transform.tf_apply Gd Sd u (snd x) = inl (snd y)) A C ->
  pfv_go Gd Sd u A = inl C.
Proof.
  intro H. induction H as [|x y A C [E1 E2] _ IH]; cbn [pfv_go]; [reflexivity|].
  destruct x as [a v], y as [a' w]. cbn in E1, E2. subst a'. rewrite E2, IH. reflexivity.
Qed.

Lemma pfv_go_char {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj Att2 : Type}
    (Gd : forall x y : Gen2, {x = y} + {x <> y})
    (Sd : forall x y : Sk2,  {x = y} + {x <> y})
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (go : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj) ->
          list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj)
          + Spec.base_transform.tf_missing Gen2 Sk2)
    (Hn : forall l, go l = match l with
       | [] => inl []
       | (a, v) :: l' =>
           match Spec.base_transform.tf_apply Gd Sd u v with
           | inr m => inr m
           | inl w => match go l' with
                      | inl ws => inl ((a, w) :: ws)
                      | inr m => inr m end
           end end)
    (A : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj))
    (C : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj)) :
  Forall2 (fun x y => fst y = fst x /\ Spec.base_transform.tf_apply Gd Sd u (snd x) = inl (snd y)) A C ->
  go A = inl C.
Proof.
  intro H. induction H as [|x y A C [E1 E2] _ IH].
  - rewrite Hn. reflexivity.
  - rewrite Hn. destruct x as [a v], y as [b w]. cbn in E1, E2. subst b.
    rewrite E2, IH. reflexivity.
Qed.

Lemma pf_vals_after_ok {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj En2 Att2 : Type}
    (Gd : forall x y : Gen2, {x = y} + {x <> y})
    (Sd : forall x y : Sk2,  {x = y} + {x <> y})
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (A : list ((En2 * nat) * list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)))
    (C : list ((En2 * nat) * list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj))) :
  Forall2 (fun x y => fst y = fst x /\
     Forall2 (fun a b => fst b = fst a /\ Spec.base_transform.tf_apply Gd Sd u (snd a) = inl (snd b))
       (snd x) (snd y)) A C ->
  Spec.pi_functor.pf_vals_after Gd Sd u A = inl C.
Proof.
  intro H. induction H as [|x y A C [E1 E2] _ IH]; [reflexivity|].
  destruct x as [r avs], y as [r' avs']. cbn in E1, E2. subst r'.
  cbn [Spec.pi_functor.pf_vals_after].
  match goal with |- match ?F avs with _ => _ end = _ =>
    assert (Hgo : F avs = inl avs');
    [ apply (pfv_go_char Gd Sd u F);
      [ intros l; destruct l as [|[a' v'] l']; reflexivity | exact E2 ]
    | rewrite Hgo, IH; reflexivity ] end.
Qed.


Section ValsFacts.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.

  (* What a finished pi_trans_of_outs says about pto_vals. *)
  Lemma of_outs_vals dp IT2 h PO1 PO2 o :
    Spec.pi_trans.pi_trans_of_outs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      En1_eq_dec Fk1_eq_dec En2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      dp IT2 h PO1 PO2 = Spec.pi_trans.ptr_ok o ->
    Forall2 (fun ra rb => fst rb = fst ra /\
       Forall2 (fun av bw => fst bw = fst av /\
                  Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h (snd av) = inl (snd bw))
         (snd ra) (snd rb))
      (Spec.pi_inst.po_atts PO1) (Spec.pi_trans.pto_vals o).
  Proof.
    unfold Spec.pi_trans.pi_trans_of_outs. intro H.
    apply Proofs.pi_trans.ptb_inv in H as (ls & _ & H1). cbv beta in H1.
    apply Proofs.pi_trans.ptb_inv in H1 as (vs & Hvs & H2). cbv beta in H2.
    injection H2 as <-. cbn [Spec.pi_trans.pto_vals].
    apply Proofs.pi_trans.ptm_forall2 in Hvs.
    eapply Forall2_impl; [|exact Hvs]. cbv beta. intros ra rb Hr.
    apply Proofs.pi_trans.ptb_inv in Hr as (l & Hl & Hr2). cbv beta in Hr2. injection Hr2 as <-.
    cbn [fst snd]. split; [reflexivity|].
    apply Proofs.pi_trans.ptm_forall2 in Hl.
    eapply Forall2_impl; [|exact Hl]. cbv beta. intros av bw Ha.
    apply Proofs.pi_trans.ptb_inv in Ha as (v & Hv & Ha2). cbv beta in Ha2. injection Ha2 as <-.
    cbn [fst snd]. split; [reflexivity|].
    unfold Spec.pi_trans.pi_trans_value in Hv.
    match type of Hv with match ?x with _ => _ end = _ =>
      revert Hv; generalize (eq_refl x); generalize x at 2 3 end.
    intros q E Hv. destruct q as [w|m]; [|discriminate].
    injection Hv as <-. exact E.
  Qed.
End ValsFacts.

(* The data values of a finished pi_trans: row by row, attribute by attribute,
   h applied to the source value. *)
Section ValsOfTrans.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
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
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma pi_trans_vals
      (dI1 : decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj (collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj (collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      fuel size M h o :
    pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M h = ptr_ok o ->
    Forall2 (fun ra rb => fst rb = fst ra /\
       Forall2 (fun av bw => fst bw = fst av /\
                  tf_apply Gen1_eq_dec Sk1_eq_dec h (snd av) = inl (snd bw))
         (snd ra) (snd rb))
      (po_atts (pto_src o)) (pto_vals o).
  Proof.
    intro H.
    eapply Proofs.pi_trans.pi_trans_inv in H.
    destruct H as (PO1 & IT2 & PO2 & _ & _ & _ & Eo).
    pose proof Eo as Eo'.
    eapply Proofs.pi_trans.of_outs_facts in Eo'. destruct Eo' as (S1 & _).
    rewrite S1. eapply of_outs_vals. exact Eo.
  Qed.
End ValsOfTrans.

Lemma forall2_id_list {A B : Type} (f : A -> B) (L : list A) (K : list B) :
  Forall2 (fun a b => f a = b) L K -> K = map f L.
Proof. intro H. induction H; simpl; [reflexivity | f_equal; [symmetry; assumption | assumption]]. Qed.

Section IdVals.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.


  (* Identity law, data values: pto_vals o = po_atts (pto_src o). *)
  Lemma pf_id_vals
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Gen Sk Obj) :
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dI dI dY fuel size M (Spec.base_transform_id_comp.tf_id I)
    = Spec.pi_trans.ptr_ok o ->
    Spec.pi_trans.pto_vals o = Spec.pi_inst.po_atts (Spec.pi_trans.pto_src o).
  Proof.
    intro H. eapply pi_trans_vals in H.
    revert H. generalize (Spec.pi_inst.po_atts (Spec.pi_trans.pto_src o)) as L.
    generalize (Spec.pi_trans.pto_vals o) as K. intros K L H.
    induction H as [|[r avs] [r' avs'] L K [E1 E2] _ IH]; [reflexivity|].
    simpl in E1, E2. subst r'. f_equal; [|exact IH]. f_equal.
    clear - E2. revert avs' E2. induction avs as [|[a v] avs IH2]; intros avs' E.
    - inversion E. reflexivity.
    - inversion E as [|[a' v'] [b w] l1 l2 [F1 F2] F3]; subst.
      simpl in F1, F2. subst b.
      apply tf_id_apply in F2. subst w. f_equal. f_equal. apply IH2. assumption.
  Qed.
End IdVals.

Section CompVals.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls : Type.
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
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y}.
  Variable Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable Pres2_eq_dec :
    forall I J : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj,
      {I = J} + {I <> J}.

  (* Composite law, data values. *)
  Lemma pf_comp_vals
      (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dI3 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
      (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
      (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj)
      (ot : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen2 Sk2 Obj)
      (ou : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen2 Sk2 Gen3 Sk3 Obj)
      (oc : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen3 Sk3 Obj) :
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M t = Spec.pi_trans.ptr_ok ot ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI2 dI3 dY fuel size M u = Spec.pi_trans.ptr_ok ou ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI1 dI3 dY fuel size M c = Spec.pi_trans.ptr_ok oc ->
    Spec.pi_trans.pto_src oc = Spec.pi_trans.pto_src ot ->
    Spec.pi_functor.pf_vals_after Gen2_eq_dec Sk2_eq_dec u (Spec.pi_trans.pto_vals ot)
      = inl (Spec.pi_trans.pto_vals oc).
  Proof.
    intros Hc Ht Hu Hcc Hs.
    eapply pi_trans_vals in Ht. eapply pi_trans_vals in Hcc.
    rewrite Hs in Hcc.
    revert Ht Hcc. generalize (Spec.pi_inst.po_atts (Spec.pi_trans.pto_src ot)) as A.
    generalize (Spec.pi_trans.pto_vals ot) as B. generalize (Spec.pi_trans.pto_vals oc) as C.
    intros C B A Ht Hcc.
    apply (pf_vals_after_ok Gen2_eq_dec Sk2_eq_dec u).
    revert C Hcc.
    induction Ht as [|[r avs] [r1 avs1] A B [E1 E2] _ IH]; intros C Hcc.
    - inversion Hcc. constructor.
    - inversion Hcc as [|[r2 avs2] [r3 avs3] A' C' [F1 F2] F3]; subst. simpl in *.
      subst r1 r3. constructor; [|exact (IH _ F3)].
      split; [reflexivity|]. simpl.
      clear IH F3 Hcc. revert avs1 avs3 E2 F2.
      induction avs as [|[a v] avs IH2]; intros avs1 avs3 G1 G2.
      + inversion G1; inversion G2. constructor.
      + inversion G1 as [|[a1 v1] [b1 w1] l1 l1' [H1 H2] H3]; subst.
        inversion G2 as [|[a2 v2] [b2 w2] l2 l2' [K1 K2] K3]; subst.
        simpl in *. subst b1 b2.
        constructor; [|exact (IH2 _ _ H3 K3)].
        simpl. split; [reflexivity|].
        eapply comp_apply in K2; [|exact Hc].
        destruct K2 as (x' & Kx & Ku). rewrite Kx in H2. injection H2 as <-. exact Ku.
  Qed.
End CompVals.

(* ------------------------------------------------------------------ *)
(* pi_prep does not look at the generators of I: its answer is the    *)
(* same at any Gen / Sk (only the type of the failure reasons moves).  *)
(* ------------------------------------------------------------------ *)
Section GenFree.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Definition oko {G S A : Type}
      (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls A) : option A :=
    match r with pi_ok a => Some a | pi_fail _ => None end.

  Lemma oko_bind {G S A B : Type}
      (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls A)
      (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls B) :
    oko (@pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls A B r f)
    = match oko r with Some a => oko (f a) | None => None end.
  Proof. destruct r; reflexivity. Qed.

  Lemma oko_map {G S G' S' A B : Type}
      (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls B)
      (f' : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls B) l :
    (forall a, oko (f a) = oko (f' a)) ->
    oko (@pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls A B f l)
    = oko (@pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls A B f' l).
  Proof.
    intro E. induction l as [|a l IH]; [reflexivity|].
    cbn [pi_map]. specialize (E a).
    destruct (f a); destruct (f' a); simpl in E; try discriminate E; [|reflexivity].
    injection E as <-.
    destruct (pi_map f l); destruct (pi_map f' l); simpl in IH; try discriminate IH;
      [|reflexivity]. injection IH as <-. reflexivity.
  Qed.

  Lemma ask_gf (G S G' S' : Type) t q g ty ts :
    oko (pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls Ty_eq_dec En1_eq_dec t q g ty ts)
    = oko (pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls Ty_eq_dec En1_eq_dec t q g ty ts).
  Proof.
    induction ts as [|[s so] ts IH]; [reflexivity|].
    cbn [pi_fix_ask]. destruct (pi_sort_eqb _ _ _ _ _); [|exact IH].
    destruct (q _ _ _); [reflexivity|exact IH|reflexivity].
  Qed.

  Lemma search_gf (G S G' S' : Type) t q D g ty n l :
    oko (pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q D g ty n l)
    = oko (pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q D g ty n l).
  Proof.
    revert l. induction n as [|n IH]; intro l; [reflexivity|].
    cbn [pi_fix_search]. cbv zeta. rewrite !oko_bind. rewrite (ask_gf G S G' S').
    destruct (oko (pi_fix_ask _ _ _ _ _ _ _ _ _ G' S' _ _ _ _ _ _ _ _ _)) as [[s|]|];
      [reflexivity|apply IH|reflexivity].
  Qed.

  Lemma plan_gf (G S G' S' : Type) t q size D :
    oko (pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q size D)
    = oko (pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q size D).
  Proof.
    unfold pi_plan. apply oko_map. intro p. rewrite !oko_bind.
    rewrite (search_gf G S G' S'). reflexivity.
  Qed.

  Lemma prep_gf (G S G' S' : Type) dY fuel size M t :
    oko (pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Obj_eq_dec dY fuel size M t)
    = oko (pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Obj_eq_dec dY fuel size M t).
  Proof.
    unfold pi_prep. cbv zeta.
    destruct (Spec.pi_repr.repr_tables _ _ _ _ _ _ _ _); [|reflexivity].
    destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ _); [|reflexivity].
    destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);
      [|reflexivity].
    rewrite !oko_bind. rewrite (plan_gf G S G' S'). reflexivity.
  Qed.

  Lemma prep_gf_eq (G S G' S' : Type) dY fuel size M t x y :
    pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G S Obj Cls V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec dY fuel size M t = pi_ok x ->
    pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 G' S' Obj Cls V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec dY fuel size M t = pi_ok y ->
    x = y.
  Proof.
    intros H1 H2. pose proof (prep_gf G S G' S' dY fuel size M t) as E.
    rewrite H1, H2 in E. simpl in E. injection E as E. exact E.
  Qed.
End GenFree.

(* ------------------------------------------------------------------ *)
(* What a part of Pi_M(I) carries: its prep, and for each element the  *)
(* keys of its assignment and the rows its generator images name.      *)
(* ------------------------------------------------------------------ *)
Section PartFacts.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma choices_keys IT gs a :
    In a (pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) ->
    map fst a = map fst gs /\
    forall r i, key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some i ->
      exists en, In i (sat_en En1_eq_dec IT en).
  Proof.
    revert a. induction gs as [|[r0 e0] gs IH]; intros a Ha.
    - cbn in Ha. destruct Ha as [<-|[]]. split; [reflexivity|].
      intros r i Hk. discriminate Hk.
    - cbn [pi_choices] in Ha. cbv zeta in Ha.
      apply in_flat_map in Ha. destruct Ha as (i & Hi & Ha).
      apply in_map_iff in Ha. destruct Ha as (l & <- & Hl).
      destruct (IH l Hl) as [K1 K2]. split.
      + cbn. f_equal. exact K1.
      + intros r i' Hk. cbn [key_lookup] in Hk.
        destruct (pi_row_eq_dec En1_eq_dec r r0).
        * injection Hk as <-. exists e0. exact Hi.
        * exact (K2 r i' Hk).
  Qed.

  Lemma part_facts dI dY fuel size M IP o :
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    exists IT,
      saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP = run_ok IT /\
      forall P, In P (po_parts o) ->
        exists YT DO,
          pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
            Obj_eq_dec dY fuel size M (pp_en P) = pi_ok (YT, (DO, pp_plan P))
        /\ forall e, In e (pp_elems P) ->
             map fst (pe_assign e)
             = map fst (inst_gens (Spec.delta_inst.dlo_pres DO))
           /\ forall r i,
                key_lookup (pi_row_eq_dec En1_eq_dec) r (pe_assign e) = Some i ->
                exists rr,
                  tf_gen_img (pi_row_eq_dec En1_eq_dec) (pe_tf e) r = Some rr
                  /\ talg_nf Fk1_eq_dec Gen_eq_dec IT rr = Some i.
  Proof.
    unfold pi_inst.
    destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
      as [IT|w] eqn:HS.
    - cbn zeta. intro H. exists IT. split; [reflexivity|].
      unfold pi_of_tables in H.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
      injection H6 as Ho. subst o. cbn [po_parts po_declared].
      intros P HP.
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
      injection Hpr2 as <-.
      destruct pr as [YT [DO pl]].
      unfold pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
      injection H8 as <-.
      cbn [pp_en pp_plan pp_elems].
      exists YT, DO. split; [exact Hpr|].
      intros e He.
      eapply Proofs.pi_inst.elems_inv in Hes; [|exact He].
      destruct Hes as (a & ch & T & Hin & HC & _ & ->).
      cbn [pe_assign pe_tf].
      apply in_flat_map in Hin. destruct Hin as (a0 & Ha0 & Hin).
      apply in_map_iff in Hin. destruct Hin as (ch0 & E & _).
      injection E as -> _.
      destruct (choices_keys _ _ _ Ha0) as [K1 K2].
      split; [exact K1|].
      intros r i Hk.
      eapply Proofs.pi_inst.cand_inv in HC.
      destruct HC as (gens & sks & Hg & ->).
      destruct (Proofs.pi_inst.gen_imgs_lookup Hg r i Hk) as (uu & Hr & Hl).
      destruct (K2 r i Hk) as (en & Hen).
      pose proof HS as HS'. unfold saturate_inst in HS'.
      destruct (Proofs.base_saturate_roundtrip.sat_en_repr En1_eq_dec Fk1_eq_dec Gen_eq_dec
                  _ dI fuel _ IT HS' i en Hen) as (rr & Hrr & Hnf).
      rewrite Hr in Hrr. injection Hrr as <-.
      exists uu. split; [exact Hl | exact Hnf].
    - cbn. intro H. discriminate H.
  Qed.
End PartFacts.

(* ------------------------------------------------------------------ *)
(* List helpers.                                                       *)
(* ------------------------------------------------------------------ *)
Lemma pf_kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) v :
  key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn [key_lookup]; [discriminate|].
  destruct (dec k k') as [<-|Hne]; intro H.
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma pf_kl_has {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) :
  In k (map fst l) -> exists v, key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [intros []|].
  intro H. destruct (dec k k') as [_|Hne]; [eexists; reflexivity|].
  destruct H as [<-|H]; [contradiction|exact (IH H)].
Qed.

Lemma pf_number_nth {A : Type} (l : list A) n j x :
  nth_error l j = Some x -> In (n + j, x) (pi_number n l).
Proof.
  revert n j. induction l as [|y l IH]; intros n j H.
  - destruct j; discriminate H.
  - cbn [pi_number]. destruct j as [|j].
    + cbn in H. injection H as <-. left. rewrite Nat.add_0_r. reflexivity.
    + right. cbn in H. rewrite <- Nat.add_succ_comm. exact (IH (S n) j H).
Qed.

Lemma pf_forall2_zip {X A B : Type} (P1 : X -> A -> Prop) (P2 : X -> B -> Prop)
    (Q : A -> B -> Prop) l la lb :
  Forall2 P1 l la -> Forall2 P2 l lb ->
  (forall x a b, In x l -> P1 x a -> P2 x b -> Q a b) -> Forall2 Q la lb.
Proof.
  intro H1. revert lb. induction H1 as [|x a l la Ha _ IH]; intros lb H2 HQ.
  - inversion H2. constructor.
  - inversion H2 as [|x' b l' lb' Hb H2']; subst. constructor.
    + exact (HQ x a b (or_introl eq_refl) Ha Hb).
    + apply IH; [exact H2'|]. intros x0 a0 b0 Hx. apply HQ. right. exact Hx.
Qed.

Lemma pf_forall2_eq {K X Y A : Type} (P1 : K * X -> A -> Prop) (P2 : K * Y -> A -> Prop)
    l1 l2 la lb :
  Forall2 P1 l1 la -> Forall2 P2 l2 lb -> map fst l1 = map fst l2 ->
  (forall p1 p2 a b, In p1 l1 -> In p2 l2 -> fst p1 = fst p2 -> P1 p1 a -> P2 p2 b -> a = b) ->
  la = lb.
Proof.
  intro H1. revert l2 lb. induction H1 as [|x a l la Ha _ IH]; intros l2 lb H2 Hk HQ.
  - destruct l2; [|discriminate Hk]. inversion H2. reflexivity.
  - destruct l2 as [|y l2]; [discriminate Hk|]. cbn in Hk. injection Hk as Hk1 Hk2.
    inversion H2 as [|y' b l2' lb' Hb H2']; subst. f_equal.
    + exact (HQ x y a b (or_introl eq_refl) (or_introl eq_refl) Hk1 Ha Hb).
    + apply (IH l2 lb' H2' Hk2). intros p1 p2 a0 b0 I1 I2. apply HQ; right; assumption.
Qed.

Lemma pf_map_comp_ok {En2 : Type} (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (m1 m2 m3 : list ((En2 * nat) * (En2 * nat))) :
  map fst m1 = map fst m3 ->
  (forall x y, In x m1 -> In y m3 -> fst x = fst y ->
     key_lookup (Spec.pi_functor.pf_row_eq_dec En2_eq_dec) (snd x) m2 = Some (snd y)) ->
  Spec.pi_functor.pf_map_comp En2_eq_dec m1 m2 = inl m3.
Proof.
  revert m3. induction m1 as [|[r r1] m1 IH]; intros m3 Hk H.
  - destruct m3; [reflexivity|discriminate Hk].
  - destruct m3 as [|[r' r2] m3]; [discriminate Hk|]. cbn in Hk. injection Hk as <- Hk.
    cbn [Spec.pi_functor.pf_map_comp].
    pose proof (H (r, r1) (r, r2) (or_introl eq_refl) (or_introl eq_refl) eq_refl) as E.
    cbn [snd] in E. rewrite E.
    rewrite (IH m3 Hk); [reflexivity|].
    intros x y Hx Hy. apply H; right; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* pt_find gives the same answer for two searches with the same rows   *)
(* and R-related wanted null images, when the decider fits R.          *)
(* ------------------------------------------------------------------ *)
Section FindSame.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GA SA GB SB G S Obj Cls : Type.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 G S Obj.
  Variable R : Spec.base_term.term V Ty Sym Fk1 Att1 G S Obj ->
               Spec.base_term.term V Ty Sym Fk1 Att1 G S Obj -> Prop.
  Variable Hfit : Spec.pi_functor.pf_dec_fits dp R.

  Lemma nulls_same t j t' j' e want want' b b' :
    Forall2 (fun p q => fst p = fst q /\ R (snd p) (snd q)) want want' ->
    pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GA SA G S Obj Cls
      Att2_eq_dec dp t j e want = ptr_ok b ->
    pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GB SB G S Obj Cls
      Att2_eq_dec dp t' j' e want' = ptr_ok b' ->
    b = b'.
  Proof.
    destruct Hfit as (Rr & Rs & Rt & Req & Rne).
    intro HF. induction HF as [|[g v] [g' v'] l l' [E1 E2] _ IH]; intros H1 H2.
    - cbn in H1, H2. injection H1 as <-. injection H2 as <-. reflexivity.
    - cbn [fst snd] in E1, E2. subst g'.
      cbn [pt_nulls_agree] in H1, H2.
      destruct (tf_sk_img _ _ g) as [w|].
      2:{ injection H1 as <-. injection H2 as <-. reflexivity. }
      destruct (Spec.base_decide.ask dp [] v w) eqn:A1;
        destruct (Spec.base_decide.ask dp [] v' w) eqn:A2;
        try discriminate H1; try discriminate H2.
      + exact (IH H1 H2).
      + exfalso. apply (Rne _ _ A2). apply (Rt _ v); [apply Rs; exact E2|]. exact (Req _ _ A1).
      + exfalso. apply (Rne _ _ A1). apply (Rt _ v'); [exact E2|]. exact (Req _ _ A2).
      + injection H1 as <-. injection H2 as <-. reflexivity.
  Qed.

  Lemma find_same t j t' j' a want want' es n r r' :
    Forall2 (fun p q => fst p = fst q /\ R (snd p) (snd q)) want want' ->
    pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GA SA G S Obj Cls
      En1_eq_dec Att2_eq_dec dp t j a want es n = ptr_ok r ->
    pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GB SB G S Obj Cls
      En1_eq_dec Att2_eq_dec dp t' j' a want' es n = ptr_ok r' ->
    r = r'.
  Proof.
    intro HF. revert n. induction es as [|e es IH]; intros n H1 H2.
    - cbn in H1, H2. injection H1 as <-. injection H2 as <-. reflexivity.
    - cbn [pt_find] in H1, H2.
      destruct (pt_assign_agree En1 En1_eq_dec a (pe_assign e)); [|exact (IH _ H1 H2)].
      unfold pt_bind in H1, H2.
      destruct (pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GA SA G S Obj Cls
                  Att2_eq_dec dp t j e want) as [b|w] eqn:N1; [|discriminate H1].
      destruct (pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GB SB G S Obj Cls
                  Att2_eq_dec dp t' j' e want') as [b'|w'] eqn:N2; [|discriminate H2].
      pose proof (nulls_same _ _ _ _ _ _ _ _ _ HF N1 N2) as <-.
      destruct b.
      + injection H1 as <-. injection H2 as <-. reflexivity.
      + exact (IH _ H1 H2).
  Qed.
End FindSame.

Lemma pt_row_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    En1_eq_dec Fk1_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec dp IT2 h P2 t j alpha j' :
  pt_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    En1_eq_dec Fk1_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec dp IT2 h P2 t j alpha
  = ptr_ok j' ->
  exists a want,
    pt_gen_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      En1_eq_dec Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec IT2 h t j alpha = ptr_ok a /\
    pt_null_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec P2 h t j alpha = ptr_ok want /\
    pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      En1_eq_dec Att2_eq_dec dp t j a want (pp_elems P2) 0 = ptr_ok (Some j').
Proof.
  unfold pt_row, pt_bind.
  destruct (pt_gen_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      En1_eq_dec Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec IT2 h t j alpha) as [a|w];
    [|discriminate].
  destruct (pt_null_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec P2 h t j alpha) as [want|w];
    [|discriminate].
  destruct (pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
      En1_eq_dec Att2_eq_dec dp t j a want (pp_elems P2) 0)
    as [[k|]|w] eqn:EF; try discriminate.
  intro H. injection H as <-. exists a, want. repeat split; try reflexivity; exact EF.
Qed.

Lemma pf_kl_map {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) (f : X -> K) k l v :
  key_lookup dec k (map (fun q => (f q, q)) l) = Some v -> In v l /\ f v = k.
Proof.
  intro H. apply pf_kl_in in H. apply in_map_iff in H.
  destruct H as (q & E & Hq). injection E as E1 E2. subst. split; [exact Hq|reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* The composite law's row map.                                        *)
(* ------------------------------------------------------------------ *)
Section CompMap.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls : Type.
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
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y}.
  Variable Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable Pres2_eq_dec :
    forall I J : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj,
      {I = J} + {I <> J}.

  Lemma pf_comp_mid
      (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
      (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
      (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj) :
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.base_transform.tf_dst t = Spec.base_transform.tf_src u.
  Proof.
    intro H. unfold Spec.base_transform_id_comp.tf_comp in H.
    destruct (Pres2_eq_dec (Spec.base_transform.tf_dst t) (Spec.base_transform.tf_src u))
      as [E|_]; [exact E|discriminate].
  Qed.

  Lemma pf_comp_map
      (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
      (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
      (dI3 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj
               (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
      (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
      (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj)
      (ot : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen2 Sk2 Obj)
      (ou : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen2 Sk2 Gen3 Sk3 Obj)
      (oc : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen1 Sk1 Gen3 Sk3 Obj)
      (IT2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
      (IT3 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj)
      (R2 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj ->
            Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj -> Prop)
      (R3 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj ->
            Spec.base_term.term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj -> Prop) :
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M t = Spec.pi_trans.ptr_ok ot ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI2 dI3 dY fuel size M u = Spec.pi_trans.ptr_ok ou ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI1 dI3 dY fuel size M c = Spec.pi_trans.ptr_ok oc ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
      dI2 fuel (Spec.base_transform.tf_dst t) = Spec.base_saturate.run_ok IT2 ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen3_eq_dec
      dI3 fuel (Spec.base_transform.tf_dst u) = Spec.base_saturate.run_ok IT3 ->
    Spec.pi_functor.pf_respects_rows Fk1_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec IT2 IT3 u ->
    Spec.pi_functor.pf_dec_fits
      (dI2 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst t)
                   (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst ot)))) R2 ->
    Spec.pi_functor.pf_dec_fits
      (dI3 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst u)
                   (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst ou)))) R3 ->
    Spec.pi_functor.pf_respects_eq Gen2_eq_dec Sk2_eq_dec u R2 R3 ->
    Spec.pi_functor.pf_map_comp En2_eq_dec (Spec.pi_trans.pto_map ot) (Spec.pi_trans.pto_map ou)
    = inl (Spec.pi_trans.pto_map oc).
  Proof.
    intros Hc Ht Hu Hcc HS2 HS3 Hrr Hf2 Hf3 Hre.
    pose proof (pf_comp_mid t u c Hc) as Emid.
    pose proof Hc as Hc'. eapply pf_comp_tf_src_dst in Hc'. destruct Hc' as [Es Ed].
    pose proof Ht as Ht0.
    eapply Proofs.pi_trans.pi_trans_inv in Ht.
    destruct Ht as (PO1 & IT2' & PO2 & P1t & S2t & P2t & Gt).
    rewrite HS2 in S2t. injection S2t as E. subst IT2'.
    eapply Proofs.pi_trans.pi_trans_inv in Hu.
    destruct Hu as (PO2u & IT3' & PO3 & P2u & S3u & P3u & Gu).
    rewrite HS3 in S3u. injection S3u as E. subst IT3'.
    rewrite <- Emid, P2t in P2u. injection P2u as E. subst PO2u.
    eapply Proofs.pi_trans.pi_trans_inv in Hcc.
    destruct Hcc as (PO1c & IT3c & PO3c & P1c & S3c & P3c & Gc).
    rewrite Es, P1t in P1c. injection P1c as E. subst PO1c.
    rewrite Ed, HS3 in S3c. injection S3c as E. subst IT3c.
    rewrite Ed, P3u in P3c. injection P3c as E. subst PO3c.
    rewrite Ed in Gc.
    pose proof Gt as Gt0. pose proof Gu as Gu0.
    eapply Proofs.pi_trans.of_outs_facts in Gt. destruct Gt as (Tsrc & Tdst & Tmap & Tin).
    eapply Proofs.pi_trans.of_outs_facts in Gu. destruct Gu as (Usrc & Udst & Umap & Uin).
    eapply Proofs.pi_trans.of_outs_facts in Gc. destruct Gc as (Csrc & Cdst & Cmap & Cin).
    pose proof P1t as F1. eapply part_facts in F1. destruct F1 as (IT1 & _ & F1).
    pose proof P2t as F2. eapply part_facts in F2. destruct F2 as (IT2' & S2' & F2).
    rewrite HS2 in S2'. injection S2' as E. subst IT2'.
    pose proof P3u as F3. eapply part_facts in F3. destruct F3 as (IT3' & S3' & F3).
    rewrite HS3 in S3'. injection S3' as E. subst IT3'.
    rewrite Udst in Hf3. rewrite Tdst in Hf2.
    apply pf_map_comp_ok.
    { rewrite Tmap, Cmap. reflexivity. }
    intros [[t0 j] [t1 jt]] [[t0' j'] [t2 jc]] Hx Hy Hfst.
    cbn [fst snd] in Hfst |- *. injection Hfst as <- <-.
    destruct (Tin _ _ _ _ Hx) as (-> & P1 & P2 & alpha & HP1 & EP1 & HP2 & Hal & Hrow_t).
    destruct (Cin _ _ _ _ Hy) as (-> & P1' & P3 & alpha' & HP1' & EP1' & HP3 & Hal' & Hrow_c).
    assert (EP : P1' = P1).
    { eapply Proofs.pi_trans.parts_unique; [exact P1t|exact HP1'|exact HP1|congruence]. }
    subst P1'. rewrite Hal in Hal'. injection Hal' as E. subst alpha'.
    pose proof Hrow_t as Hrt. eapply Proofs.pi_trans.pt_row_ok in Hrt.
    destruct Hrt as (a_t & want_t & beta & _ & _ & Hlt & Hbe & _ & _).
    destruct (pf_kl_map _ _ _ _ _ HP2) as [HP2in EP2].
    destruct (pf_kl_map _ _ _ _ _ HP3) as [HP3in EP3].
    (* the row (t0, jt) of Pi_M(J) has an image under Pi_M(u) *)
    assert (Hk : In (t0, jt) (map fst (Spec.pi_trans.pto_map ou))).
    { rewrite Umap. apply in_flat_map. exists P2. split; [exact HP2in|].
      apply in_map_iff. exists (jt, beta). rewrite EP2. split; [reflexivity|].
      exact (pf_number_nth _ 0 jt beta Hbe). }
    destruct (pf_kl_has (Spec.pi_functor.pf_row_eq_dec En2_eq_dec) _ _ Hk) as ([t3 ju] & Hv).
    rewrite Hv.
    pose proof (pf_kl_in _ _ _ _ Hv) as Hvin.
    destruct (Uin _ _ _ _ Hvin) as (-> & Q1 & Q2 & beta' & HQ1 & EQ1 & HQ2 & Hbe' & Hrow_u).
    assert (EQ : Q1 = P2).
    { eapply Proofs.pi_trans.parts_unique; [exact P2t|exact HQ1|exact HP2in|congruence]. }
    subst Q1. rewrite Hbe in Hbe'. injection Hbe' as E. subst beta'.
    rewrite HQ2 in HP3. injection HP3 as E. subst Q2.
    (* the two searches in P3 *)
    destruct (pt_row_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrow_c) as (a_c & want_c & GRc & NIc & FDc).
    destruct (pt_row_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrow_u) as (a_u & want_u & GRu & NIu & FDu).
    (* the preps of the three parts at t0 *)
    destruct (F1 P1 HP1) as (YT1 & DO1 & Hpr1 & Fe1).
    destruct (F2 P2 HP2in) as (YT2 & DO2 & Hpr2 & Fe2).
    destruct (F3 P3 HP3in) as (YT3 & DO3 & Hpr3 & Fe3).
    rewrite EP1 in Hpr1. rewrite EP2 in Hpr2. rewrite EP3 in Hpr3.
    assert (E12 : (YT1, (DO1, pp_plan P1)) = (YT2, (DO2, pp_plan P2)))
      by (eapply prep_gf_eq; [exact Hpr1|exact Hpr2]).
    assert (E23 : (YT2, (DO2, pp_plan P2)) = (YT3, (DO3, pp_plan P3)))
      by (eapply prep_gf_eq; [exact Hpr2|exact Hpr3]).
    injection E12 as _ EDO _. subst DO2.
    injection E23 as _ _ Epl.
    assert (Hfree : pt_free P2 = pt_free P3) by (unfold pt_free; rewrite Epl; reflexivity).
    (* postcomposition facts for Pi_M(t) *)
    assert (HP1s : In P1 (po_parts (Spec.pi_trans.pto_src ot))) by (rewrite Tsrc; exact HP1).
    assert (HP2s : key_lookup En2_eq_dec (pp_en P1)
              (map (fun q => (pp_en q, q)) (po_parts (Spec.pi_trans.pto_dst ot))) = Some P2)
      by (rewrite Tdst, EP1; exact HP2).
    assert (Hxs : In ((pp_en P1, j), (pp_en P1, jt)) (Spec.pi_trans.pto_map ot))
      by (rewrite EP1; exact Hx).
    pose proof Ht0 as PS.
    eapply Proofs.pi_trans.postcomp_sec in PS;
      [|exact HS2|exact HP1s|exact Hal|exact HP2s|exact Hbe|exact Hxs].
    destruct PS as (PA & _ & PN).
    (* the generator rows agree *)
    assert (Ea : a_c = a_u).
    { apply Proofs.pi_trans.pt_gen_rows_ok in GRc.
      apply Proofs.pi_trans.pt_gen_rows_ok in GRu.
      destruct (Fe1 alpha (nth_error_In _ _ Hal)) as [K1 _].
      destruct (Fe2 beta (nth_error_In _ _ Hbe)) as [K2 L2].
      refine (pf_forall2_eq _ _ _ _ _ _ GRc GRu _ _).
      { rewrite K1, K2. reflexivity. }
      intros [r i1] [r' i2] a b I1 I2 Er (u1 & v1 & x1 & G1 & A1 & N1 & ->)
        (u2 & v2 & x2 & G2 & A2 & N2 & ->).
      cbn [fst] in Er, G1, G2 |- *. subst r'.
      destruct (PA r (in_map fst _ (r, i1) I1)) as (u0 & w & i & G0 & A0 & N0 & KL).
      rewrite G1 in G0. injection G0 as <-.
      destruct (L2 r i KL) as (rr & Grr & Nrr).
      rewrite G2 in Grr. injection Grr as <-.
      eapply comp_apply in A1; [|exact Hc].
      destruct A1 as (x' & At & Au). rewrite A0 in At. injection At as <-.
      pose proof (Hrr w u2 v1 v2 i N0 Nrr Au A2) as E. rewrite N1, N2 in E.
      injection E as ->. reflexivity. }
    subst a_u.
    (* the wanted null images are R3-related *)
    assert (HW : Forall2 (fun p q => fst p = fst q /\ R3 (snd p) (snd q)) want_c want_u).
    { apply Proofs.pi_trans.pt_null_imgs_ok in NIc.
      apply Proofs.pi_trans.pt_null_imgs_ok in NIu.
      refine (pf_forall2_zip _ _ _ _ _ _ NIc NIu _).
      intros g gv gv' Hg (u1 & v1 & G1 & A1 & ->) (u2 & v2 & G2 & A2 & ->).
      cbn [fst snd]. split; [reflexivity|].
      rewrite <- Hfree in Hg.
      destruct (PN g Hg) as (u0 & v0 & w0 & G0 & A0 & W0 & Q0).
      rewrite G1 in G0. injection G0 as <-.
      rewrite G2 in W0. injection W0 as <-.
      eapply comp_apply in A1; [|exact Hc].
      destruct A1 as (x' & At & Au). rewrite A0 in At. injection At as <-.
      rewrite Tdst in Q0. destruct Hf2 as (_ & _ & _ & Req2 & _).
      exact (Hre v0 u2 v1 v2 (Req2 _ _ Q0) Au A2). }
    pose proof (find_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf3 _ _ _ _ _ _ _ _ _ _ _
                  HW FDc FDu) as EJ.
    injection EJ as <-. reflexivity.
  Qed.
End CompMap.

(* ------------------------------------------------------------------ *)
(* The composite law.                                                  *)
(* ------------------------------------------------------------------ *)
Theorem pi_functor_comp_proof : Spec.pi_functor.pi_functor_comp.
Proof.
  unfold Spec.pi_functor.pi_functor_comp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec Pres2_eq_dec dI1 dI2 dI3 dY fuel size M
    t u c ot ou oc IT2 IT3 R2 R3 Hc Ht Hu Hcc HS2 HS3 Hrr Hf2 Hf3 Hre.
  destruct (pf_comp_src_dst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
              Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
              Pres2_eq_dec dI1 dI2 dI3 dY fuel size M t u c ot ou oc Hc Ht Hu Hcc)
    as [Hs Hd].
  split; [exact Hs|]. split; [exact Hd|]. split.
  - exact (pf_comp_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3
              Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
              Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
              Pres2_eq_dec dI1 dI2 dI3 dY fuel size M t u c ot ou oc IT2 IT3 R2 R3
              Hc Ht Hu Hcc HS2 HS3 Hrr Hf2 Hf3 Hre).
  - eapply pf_comp_vals; [exact Hc|exact Ht|exact Hu|exact Hcc|exact Hs].
Qed.


(* ------------------------------------------------------------------ *)
(* The identity law's row map.                                         *)
(* ------------------------------------------------------------------ *)
Lemma pf_kl_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; cbn [map key_lookup]; [intros _ []|].
  intros Hnd Hin. inversion Hnd as [|x xs Hn Hnd']; subst.
  destruct (dec k k') as [E|Hne].
  - subst k'. destruct Hin as [E|Hin]; [inversion E; reflexivity|].
    exfalso. apply Hn. exact (in_map fst _ (k, v) Hin).
  - destruct Hin as [E|Hin]; [inversion E; subst; contradiction|]. exact (IH Hnd' Hin).
Qed.

Lemma pf_al_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l -> assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; cbn [map assoc_lookup]; [intros _ []|].
  intros Hnd Hin. inversion Hnd as [|x xs Hn Hnd']; subst.
  destruct (dec k k') as [E|Hne].
  - subst k'. destruct Hin as [E|Hin]; [inversion E; reflexivity|].
    exfalso. apply Hn. exact (in_map fst _ (k, v) Hin).
  - destruct Hin as [E|Hin]; [inversion E; subst; contradiction|]. exact (IH Hnd' Hin).
Qed.

Lemma pf_assign_eq {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) (a b : list (K * X)) :
  map fst a = map fst b -> NoDup (map fst b) ->
  (forall p, In p a -> key_lookup dec (fst p) b = Some (snd p)) -> a = b.
Proof.
  revert b. induction a as [|[k v] a IH]; intros b Hk Hnd H.
  - destruct b; [reflexivity|discriminate Hk].
  - destruct b as [|[k' v'] b]; [discriminate Hk|].
    cbn [map fst] in Hk. injection Hk as Ek Hk. subst k'.
    inversion Hnd as [|x xs Hn Hnd']; subst.
    pose proof (H (k, v) (or_introl eq_refl)) as E. cbn [key_lookup fst snd] in E.
    destruct (dec k k) as [_|C]; [|contradiction]. injection E as E. subst v'.
    f_equal. apply IH; [exact Hk|exact Hnd'|].
    intros p Hp. specialize (H p (or_intror Hp)). cbn [key_lookup] in H.
    destruct (dec (fst p) k) as [E|_]; [|exact H].
    exfalso. apply Hn. rewrite <- Hk, <- E. exact (in_map fst _ p Hp).
Qed.

Lemma pf_nodup_nth {A B : Type} (f : A -> B) (l : list A) i j x y :
  NoDup (map f l) -> nth_error l i = Some x -> nth_error l j = Some y -> f x = f y -> i = j.
Proof.
  intros Hnd Hi Hj E.
  apply (proj1 (NoDup_nth_error (map f l)) Hnd).
  - rewrite length_map. apply nth_error_Some. rewrite Hi. discriminate.
  - rewrite (map_nth_error f i l Hi), (map_nth_error f j l Hj), E. reflexivity.
Qed.

Lemma pf_forall2_in_impl {A B : Type} (P Q : A -> B -> Prop) l l' :
  Forall2 P l l' -> (forall x y, In x l -> In y l' -> P x y -> Q x y) -> Forall2 Q l l'.
Proof.
  intro H. induction H as [|x y l l' Hxy _ IH]; intro HQ; constructor.
  - apply HQ; [left; reflexivity|left; reflexivity|exact Hxy].
  - apply IH. intros a b Ha Hb. apply HQ; right; assumption.
Qed.

Lemma pf_forall2_in_l {A B : Type} (P : A -> B -> Prop) l l' :
  Forall2 P l l' -> forall x, In x l -> exists y, In y l' /\ P x y.
Proof.
  intro H. induction H as [|x y l l' Hxy _ IH]; intros a Ha; [destruct Ha|].
  destruct Ha as [<-|Ha].
  - exists y. split; [left; reflexivity|exact Hxy].
  - destruct (IH a Ha) as (b & Hb & Pb). exists b. split; [right; exact Hb|exact Pb].
Qed.

Lemma pf_forall2_fst {A C : Type} (Q : A -> A * C -> Prop) (l : list A) (l' : list (A * C)) :
  Forall2 (fun x c => fst c = x /\ Q x c) l l' -> map fst l' = l.
Proof.
  intro H. induction H as [|x y l l' [E _] _ IH]; [reflexivity|]. cbn [map]. rewrite E, IH. reflexivity.
Qed.

Lemma pf_forall2_eq_id {A : Type} (l l' : list A) :
  Forall2 (fun p q => p = q) l l' -> l' = l.
Proof. intro H. induction H as [|x y l l' Exy _ IH]; [reflexivity|]. rewrite IH, Exy. reflexivity. Qed.

Lemma pf_map_diag {A : Type} (l : list (A * A)) :
  (forall x, In x l -> snd x = fst x) -> l = map (fun p => (fst p, fst p)) l.
Proof.
  induction l as [|[x y] l IH]; intro H; [reflexivity|]. cbn [map fst]. f_equal.
  - pose proof (H (x, y) (or_introl eq_refl)) as E. cbn [fst snd] in E. subst y. reflexivity.
  - apply IH. intros z Hz. apply H. right. exact Hz.
Qed.

(* Two choices of listed values for the same free nulls, whose images are
   pairwise EQ, choose the same positions, when later listed values are NE
   to earlier ones and EQ excludes NE both ways. *)
Lemma pf_choice_eq {K T X : Type} (kd : forall x y : K, {x = y} + {x <> y})
    (td : forall x y : T, {x = y} + {x <> y})
    (sksD : list (K * T)) (vs : list (T * list X)) (EQ NE : X -> X -> Prop)
    (fa fe : K -> option X) (fs : list K) (cha che : list (K * (nat * X))) :
  (forall ty L, key_lookup td ty vs = Some L -> forall i k u w, i < k ->
     nth_error L i = Some u -> nth_error L k = Some w -> NE w u) ->
  (forall x y, EQ x y -> NE x y -> False) ->
  (forall x y, EQ x y -> NE y x -> False) ->
  (forall g wa we, In g fs -> fa g = Some wa -> fe g = Some we -> EQ wa we) ->
  Forall2 (fun g c => fst c = g
    /\ (exists ty L, key_lookup kd g sksD = Some ty /\ key_lookup td ty vs = Some L
         /\ nth_error L (fst (snd c)) = Some (snd (snd c)))
    /\ fa g = Some (snd (snd c))) fs cha ->
  Forall2 (fun g c => fst c = g
    /\ (exists ty L, key_lookup kd g sksD = Some ty /\ key_lookup td ty vs = Some L
         /\ nth_error L (fst (snd c)) = Some (snd (snd c)))
    /\ fe g = Some (snd (snd c))) fs che ->
  map (fun p => (fst p, fst (snd p))) cha = map (fun p => (fst p, fst (snd p))) che.
Proof.
  intros Hpvd H1 H2 Hag Fa. revert che.
  induction Fa as [|g ca fs cha Ha _ IH]; intros che Fe.
  - inversion Fe. reflexivity.
  - inversion Fe as [|g' ce fs' che' He Fe']; subst.
    destruct Ha as (Ea & (ty & L & K1 & K2 & N1) & Ia).
    destruct He as (Ee & (ty' & L' & K1' & K2' & N1') & Ie).
    rewrite K1 in K1'. injection K1' as E. subst ty'.
    rewrite K2 in K2'. injection K2' as E. subst L'.
    cbn [map]. f_equal.
    + destruct ca as [ga [ia wa]], ce as [ge [ie we]]. cbn [fst snd] in *. subst ga ge.
      f_equal.
      pose proof (Hag g wa we (or_introl eq_refl) Ia Ie) as HE.
      destruct (Nat.lt_trichotomy ia ie) as [Hlt|[Heq|Hgt]]; [exfalso|exact Heq|exfalso].
      * exact (H2 _ _ HE (Hpvd ty L K2 ia ie wa we Hlt N1 N1')).
      * exact (H1 _ _ HE (Hpvd ty L K2 ie ia we wa Hgt N1' N1)).
    + apply IH; [|exact Fe']. intros g0 wa we Hg. apply Hag. right. exact Hg.
Qed.

Section IdMap.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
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
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation PELEMS := (Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation PAP := (Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).
  Local Abbreviation PNC := (Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Cls Ty_eq_dec Att2_eq_dec).
  Local Abbreviation PFREE := (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj).
  Local Abbreviation PPREP := (pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec).

  Lemma prep_plan_keys dY fuel size M t YT DO pl :
    PPREP dY fuel size M t = pi_ok (YT, (DO, pl)) ->
    map fst pl = map fst (inst_sks (Spec.delta_inst.dlo_pres DO)).
  Proof.
    intro H. unfold pi_prep in H. cbv zeta in H.
    match type of H with
    | context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
        destruct x as [YT0|w] eqn:E1
    end; [|discriminate H].
    match type of H with
    | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
        destruct x as [YA|w] eqn:E2
    end; [|discriminate H].
    match type of H with
    | context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
        destruct x as [DO0|w] eqn:E3
    end; [|discriminate H].
    cbv zeta in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & Hpl & H4). cbv beta in H4.
    injection H4 as E4 E5 E6. subst YT0 DO0 pl0.
    unfold pi_plan in Hpl.
    refine (Proofs.pi_inst.pi_map_key _ fst fst _ _ _ Hpl).
    intros a b Hab. cbv beta in Hab.
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hab) as (r & _ & Hr). cbv beta in Hr.
    injection Hr as <-. reflexivity.
  Qed.

  Lemma part_inv2 dI dY fuel size M IP o :
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    exists IT,
      saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP = run_ok IT /\
      forall P, In P (po_parts o) ->
        exists YT DO ncs,
          PPREP dY fuel size M (pp_en P) = pi_ok (YT, (DO, pp_plan P))
        /\ PNC (pp_en P) (Spec.delta_inst.dlo_pres DO)
             (match po_values o with Some vs => vs | None => [] end)
             (PFREE (pp_plan P)) = pi_ok ncs
        /\ PELEMS (pp_en P) (dI fuel (pi_dec_collage IP (po_declared o)))
             (Spec.delta_inst.dlo_pres DO) IP IT (pp_plan P)
             (flat_map (fun a => map (fun ch => (a, ch)) ncs)
                (pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT
                   (inst_gens (Spec.delta_inst.dlo_pres DO))))
           = pi_ok (pp_elems P).
  Proof.
    unfold pi_inst.
    destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
      as [IT|w] eqn:HS.
    - cbn zeta. intro H. exists IT. split; [reflexivity|].
      unfold pi_of_tables in H.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
      injection H6 as Ho. subst o. cbn [po_parts po_declared po_values].
      intros P HP.
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
      injection Hpr2 as <-.
      destruct pr as [YT [DO pl]].
      unfold pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
      injection H8 as <-.
      cbn [pp_en pp_plan pp_elems].
      exists YT, DO, ncs. split; [exact Hpr|]. split; [exact Hncs|exact Hes].
    - cbn. intro H. discriminate H.
  Qed.

  Lemma nc_shape t D vs fs ncs :
    PNC t D vs fs = pi_ok ncs ->
    forall ch, In ch ncs ->
    Forall2 (fun g c => fst c = g
      /\ (exists ty L, key_lookup (pi_ygen_eq_dec Att2_eq_dec) g (inst_sks D) = Some ty
           /\ key_lookup Ty_eq_dec ty vs = Some L
           /\ nth_error L (fst (snd c)) = Some (snd (snd c)))) fs ch.
  Proof.
    revert ncs. induction fs as [|g fs IH]; intros ncs H ch Hch.
    - cbn [pi_null_choices] in H. injection H as <-. destruct Hch as [<-|[]]. constructor.
    - cbn [pi_null_choices] in H.
      match type of H with
      | context [match ?x with Some _ => _ | None => _ end] => destruct x as [ty|] eqn:Ek
      end; [|discriminate H].
      destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (l & Hl & H1). cbv beta in H1.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (rest & HR & H2). cbv beta in H2.
      injection H2 as <-.
      apply in_flat_map in Hch. destruct Hch as ([i v] & Hiv & Hch).
      apply in_map_iff in Hch. destruct Hch as (c & <- & Hc).
      constructor.
      + split; [reflexivity|]. exists ty, l. split; [exact Ek|]. split.
        * unfold pi_vals_get in Hl.
          destruct (key_lookup Ty_eq_dec ty vs); [injection Hl as ->; reflexivity|discriminate Hl].
        * destruct (Proofs.pi_trans.pi_number_in _ _ _ _ Hiv) as [_ Hn].
          rewrite Nat.sub_0_r in Hn. exact Hn.
      + exact (IH rest HR c Hc).
  Qed.

  Lemma apply_plan_inv t D IP gens ch pl : forall acc sks,
    PAP t D IP gens ch pl acc = pi_ok sks ->
    exists rest, sks = acc ++ rest /\ map fst rest = map fst pl /\
      forall g, In (g, None) pl -> exists iv,
        key_lookup (pi_ygen_eq_dec Att2_eq_dec) g ch = Some iv /\ In (g, snd iv) rest.
  Proof.
    induction pl as [|[g [u|]] pl IH]; intros acc sks H; cbn [pi_apply_plan] in H.
    - injection H as <-. exists []. rewrite app_nil_r.
      split; [reflexivity|]. split; [reflexivity|]. intros g [].
    - match type of H with
      | context [match ?x with inl _ => _ | inr _ => _ end] => destruct x as [v|m] eqn:Ev
      end; [|discriminate H].
      destruct (IH _ _ H) as (rest & -> & Hk & Hin).
      exists ((g, v) :: rest). split; [rewrite <- app_assoc; reflexivity|].
      split; [cbn [map fst]; f_equal; exact Hk|].
      intros g' [E|Hg']; [discriminate E|].
      destruct (Hin g' Hg') as (iv & Hl & Hi). exists iv. split; [exact Hl|right; exact Hi].
    - match type of H with
      | context [match ?x with Some _ => _ | None => _ end] => destruct x as [iv|] eqn:El
      end; [|discriminate H].
      destruct (IH _ _ H) as (rest & -> & Hk & Hin).
      exists ((g, snd iv) :: rest). split; [rewrite <- app_assoc; reflexivity|].
      split; [cbn [map fst]; f_equal; exact Hk|].
      intros g' [E|Hg'].
      + injection E as E. subst g'. exists iv. split; [exact El|left; reflexivity].
      + destruct (Hin g' Hg') as (iv' & Hl & Hi). exists iv'. split; [exact Hl|right; exact Hi].
  Qed.

  Lemma free_in g pl : In g (PFREE pl) -> In (g, None) pl.
  Proof.
    unfold pi_free. intro H. apply in_map_iff in H.
    destruct H as ([g0 [u|]] & E & Hp); apply filter_In in Hp; destruct Hp as [Hp Hs];
      cbn [fst snd] in E, Hs; [discriminate Hs|subst g0; exact Hp].
  Qed.

  Lemma elem_null_facts t dp D IP IT pl ncs gs vs es e :
    PNC t D vs (PFREE pl) = pi_ok ncs ->
    PELEMS t dp D IP IT pl (flat_map (fun a => map (fun ch => (a, ch)) ncs) gs) = pi_ok es ->
    map fst pl = map fst (inst_sks D) ->
    NoDup (map fst (inst_sks D)) ->
    NoDup (PFREE pl) ->
    In e es ->
    exists ch, pe_nulls e = map (fun p => (fst p, fst (snd p))) ch /\
      Forall2 (fun g c => fst c = g
        /\ (exists ty L, key_lookup (pi_ygen_eq_dec Att2_eq_dec) g (inst_sks D) = Some ty
             /\ key_lookup Ty_eq_dec ty vs = Some L
             /\ nth_error L (fst (snd c)) = Some (snd (snd c)))
        /\ tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf e) g = Some (snd (snd c)))
        (PFREE pl) ch.
  Proof.
    intros Hnc HE Hpk NDs NDf He.
    eapply Proofs.pi_inst.elems_inv in HE; [|exact He].
    destruct HE as (a & ch & T & Hin & HC & _ & ->).
    apply in_flat_map in Hin. destruct Hin as (a0 & _ & Hin).
    apply in_map_iff in Hin. destruct Hin as (ch0 & E & Hch).
    injection E as E1 E2. subst a0 ch0.
    unfold pi_candidate in HC.
    destruct (Proofs.pi_inst.pib_inv _ _ _ HC) as (gens & _ & HC1). cbv beta in HC1.
    destruct (Proofs.pi_inst.pib_inv _ _ _ HC1) as (sks & Hs & HC2). cbv beta in HC2.
    injection HC2 as <-.
    exists ch. cbn [pe_nulls pe_tf]. split; [reflexivity|].
    pose proof (nc_shape _ _ _ _ _ Hnc ch Hch) as Sh.
    pose proof (pf_forall2_fst _ _ _ Sh) as Kch.
    destruct (apply_plan_inv _ _ _ _ _ _ _ _ Hs) as (rest & Esk & Hk & Hfr).
    cbn [app] in Esk. subst sks.
    apply (pf_forall2_in_impl _ _ _ _ Sh).
    intros g c Hg Hc [Eg Hx]. split; [exact Eg|]. split; [exact Hx|].
    destruct (Hfr g (free_in _ _ Hg)) as (iv & Hl & Hi).
    assert (Ec : key_lookup (pi_ygen_eq_dec Att2_eq_dec) g ch = Some (snd c)).
    { apply pf_kl_nodup; [rewrite Kch; exact NDf|]. destruct c as [g' iv']. cbn [fst snd] in Eg |- *.
      subst g'. exact Hc. }
    rewrite Hl in Ec. injection Ec as Ec. subst iv.
    unfold tf_sk_img. cbn [tf_sks].
    assert (NDr : NoDup (map fst pl)) by (rewrite Hpk; exact NDs).
    rewrite <- Hk in NDr.
    apply pf_al_nodup; [exact NDr|exact Hi].
  Qed.

  Lemma id_row dI dY fuel size M I PO IT R P j alpha j' :
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M I = pi_ok PO ->
    saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel I = run_ok IT ->
    NoDup (Spec.base_schema.sch_ens (map_src M)) ->
    NoDup (Spec.base_schema.sch_ens (map_dst M)) ->
    Spec.pi_functor.pf_dec_fits (dI fuel (pi_dec_collage I (po_declared PO))) R ->
    In P (po_parts PO) ->
    nth_error (pp_elems P) j = Some alpha ->
    pt_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Gen Sk Obj Cls
      En1_eq_dec Fk1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec
      (dI fuel (pi_dec_collage I (po_declared PO))) IT (tf_id I) P (pp_en P) j alpha
    = ptr_ok j' ->
    j' = j.
  Proof.
    intros Hpi HS HNs HNd Hfit HP Hal Hrow.
    destruct (pt_row_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrow) as (a & want & GR & NI & FD).
    pose proof Hpi as F. eapply part_facts in F. destruct F as (IT' & HS' & F).
    rewrite HS in HS'. injection HS' as E. subst IT'.
    destruct (F P HP) as (YT & DO & Hpr & Fe).
    pose proof Hpi as G. eapply part_inv2 in G. destruct G as (IT'' & HS'' & G).
    rewrite HS in HS''. injection HS'' as E. subst IT''.
    destruct (G P HP) as (YT2 & DO2 & ncs & Hpr2 & Hnc & HE).
    rewrite Hpr in Hpr2. injection Hpr2 as E1 E2. subst YT2 DO2.
    destruct (Proofs.delta_ynames_distinct.delta_ynames_distinct_prep_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpr HNs HNd)
      as (NDg & NDs & NDf).
    pose proof (prep_plan_keys _ _ _ _ _ _ _ _ Hpr) as Hpk.
    (* the generator rows of the image are alpha's own *)
    assert (Ea : a = pe_assign alpha).
    { apply Proofs.pi_trans.pt_gen_rows_ok in GR.
      destruct (Fe alpha (nth_error_In _ _ Hal)) as [K1 K2].
      assert (NDa : NoDup (map fst (pe_assign alpha))) by (rewrite K1; exact NDg).
      apply pf_forall2_eq_id.
      apply (pf_forall2_in_impl _ _ _ _ GR).
      intros [r i] q Hp _ (u & v & x & G1 & A1 & N1 & ->).
      cbn [fst snd] in G1 |- *.
      apply tf_id_apply in A1. subst v.
      destruct (K2 r i (pf_kl_nodup _ _ _ _ NDa Hp)) as (rr & Grr & Nrr).
      rewrite G1 in Grr. injection Grr as E. subst rr.
      rewrite N1 in Nrr. injection Nrr as E. subst x. reflexivity. }
    subst a.
    apply Proofs.pi_trans.pt_null_imgs_ok in NI.
    assert (Efree : pt_free P = PFREE (pp_plan P)) by reflexivity.
    rewrite Efree in NI.
    pose proof FD as FD'. eapply Proofs.pi_trans.pt_find_ok in FD'.
    destruct FD' as (i & e & Ei & He & Hae & Hne). cbn [Nat.add] in Ei. subst j'.
    destruct (Nat.eq_dec i j) as [Eij|Hij]; [exact Eij|exfalso].
    pose proof (fun g v => Proofs.pi_trans.pt_nulls_agree_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hne g v) as Hne2.
    clear Hne. rename Hne2 into Hne.
    (* e has alpha's generator rows *)
    assert (Eae : pe_assign e = pe_assign alpha).
    { apply Proofs.pi_trans.pt_assign_agree_ok in Hae. destruct Hae as [_ Hk].
      destruct (Fe e (nth_error_In _ _ He)) as [Ke _].
      destruct (Fe alpha (nth_error_In _ _ Hal)) as [Ka _].
      symmetry. apply (pf_assign_eq (pi_row_eq_dec En1_eq_dec)).
      - rewrite Ka, Ke. reflexivity.
      - rewrite Ke. exact NDg.
      - exact Hk. }
    (* and alpha's choices of listed values *)
    assert (Ene : pe_nulls e = pe_nulls alpha).
    { destruct (elem_null_facts _ _ _ _ _ _ _ _ _ _ e Hnc HE Hpk NDs NDf (nth_error_In _ _ He))
        as (che & Ne & Fe2).
      destruct (elem_null_facts _ _ _ _ _ _ _ _ _ _ alpha Hnc HE Hpk NDs NDf (nth_error_In _ _ Hal))
        as (cha & Na & Fa2).
      rewrite Ne, Na. symmetry.
      destruct Hfit as (Rr & Rs & Rt & Req & Rne).
      refine (pf_choice_eq (pi_ygen_eq_dec Att2_eq_dec) Ty_eq_dec _ _
                (fun x y => ask (dI fuel (pi_dec_collage I (po_declared PO))) [] x y = d_equal)
                (fun x y => ask (dI fuel (pi_dec_collage I (po_declared PO))) [] x y = d_not_equal)
                _ _ _ _ _ _ _ _ _ Fa2 Fe2).
      - intros ty L Hk.
        revert Hk. destruct (po_values PO) as [vs0|] eqn:Ev; intro Hk; cbv iota in Hk.
        + pose proof (Proofs.pi_values_distinct.pi_values_distinct_proof
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
            Hpi Ev (pf_kl_in _ _ _ _ Hk)) as HV.
          exact HV.
        + discriminate Hk.
      - intros x y E N. rewrite E in N. discriminate N.
      - intros x y E N. exact (Rne _ _ N (Rs _ _ (Req _ _ E))).
      - intros g wa we Hg Ia Ie.
        destruct (pf_forall2_in_l _ _ _ NI g Hg) as (gv & Hgv & u & v & G1 & A1 & ->).
        apply tf_id_apply in A1. subst v.
        rewrite G1 in Ia. injection Ia as E. subst wa.
        destruct (Hne g u Hgv) as (w & G2 & Q).
        rewrite G2 in Ie. injection Ie as E. subst we. exact Q. }
    pose proof (Proofs.pi_inst.pi_rows_distinct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpi HP) as Hrd.
    apply Hij. apply (pf_nodup_nth _ _ _ _ _ _ Hrd He Hal). cbv beta.
    rewrite Eae, Ene. reflexivity.
  Qed.

  Lemma pf_id_map
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Gen Sk Obj)
      (R : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj ->
           Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop) :
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dI dI dY fuel size M (Spec.base_transform_id_comp.tf_id I)
    = Spec.pi_trans.ptr_ok o ->
    NoDup (Spec.base_schema.sch_ens (map_src M)) ->
    NoDup (Spec.base_schema.sch_ens (map_dst M)) ->
    Spec.pi_functor.pf_dec_fits
      (dI fuel (pi_dec_collage I (po_declared (Spec.pi_trans.pto_dst o)))) R ->
    Spec.pi_trans.pto_map o = map (fun p => (fst p, fst p)) (Spec.pi_trans.pto_map o).
  Proof.
    intros H HNs HNd Hfit.
    eapply Proofs.pi_trans.pi_trans_inv in H.
    destruct H as (PO1 & IT2 & PO2 & E1 & E2 & E3 & E4).
    change (tf_src (tf_id I)) with I in E1.
    change (tf_dst (tf_id I)) with I in E2, E3, E4.
    rewrite E1 in E3. injection E3 as E. subst PO2.
    eapply Proofs.pi_trans.of_outs_facts in E4. destruct E4 as (Tsrc & Tdst & _ & Tin).
    rewrite Tdst in Hfit.
    apply pf_map_diag. intros [[t j] [t' j']] Hx. cbn [fst snd].
    destruct (Tin _ _ _ _ Hx) as (-> & P1 & P2 & alpha & HP1 & EP1 & HP2 & Hal & Hrow).
    destruct (pf_kl_map _ _ _ _ _ HP2) as [HP2in EP2].
    assert (EP : P2 = P1).
    { eapply Proofs.pi_trans.parts_unique; [exact E1|exact HP2in|exact HP1|congruence]. }
    subst P2. subst t. f_equal.
    eapply id_row; [exact E1|exact E2|exact HNs|exact HNd|exact Hfit|exact HP1|exact Hal|exact Hrow].
  Qed.
End IdMap.

(* ------------------------------------------------------------------ *)
(* The identity law.                                                   *)
(* ------------------------------------------------------------------ *)
Theorem pi_functor_id_proof : Spec.pi_functor.pi_functor_id.
Proof.
  unfold Spec.pi_functor.pi_functor_id.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M I o R
    H HNs HNd Hfit.
  split; [eapply pf_id_src_dst; exact H|]. split.
  - eapply pf_id_map; [exact H|exact HNs|exact HNd|exact Hfit].
  - eapply pf_id_vals. exact H.
Qed.
