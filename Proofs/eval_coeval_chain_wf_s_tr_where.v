(* Step ecl_cv_tr_where of eval-comp-law. Induction on the P2 term r:
   - a generator (v2, j3, t3): the renamed Q1 WHERE copy (qc_q1_eqs) is
     in the WHERE of the composite block of t3, so its copy at row j3 is
     an equation of Pc (cep_eqs_of) or is trivial (ce_eq_if);
   - a foreign key k a: Q1's check of k proves the images of the WHERE
     equation in the frozen block of k's source; FROZEN_INTERP with the
     induction hypothesis carries that proof to Pc under TR a. *)

From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_transform Spec.base_transform_check
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_schema_check
  Spec.base_instance_check Spec.eval_query_check Spec.eval_query_comp
  Spec.sd_natural Spec.eval_coeval Spec.eval_coeval_pres
  Spec.eval_coeval_chain Spec.pi_universal Spec.sort_with_check_agree.
From CqlCoq Require Import Spec.base_decide_free Spec.base_decide_cong.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_wf_iface.
From CqlCoq Require Proofs.eval_comp_law_coeval_kit Proofs.eval_comp_law_coeval_s_sch
  Proofs.base_inst_model_sound_lookup Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.eval_comp_law_s_w1 Proofs.base_term
  Proofs.eval_query_check Proofs.base_transform_check
  Proofs.check_sort_to_sort_of Proofs.eval_comp_law_o1eqs_s_carry_typed
  Proofs.eval_comp_law_coeval_s_tf_round Proofs.eval_comp_law_coeval_s_tr_sort
  Proofs.eval_coeval Proofs.eval_query_comp_core.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Generic term facts.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma cv_tr_where_subst_id {V Ty Sym Fk Att Obj : Type} (P : V -> Prop)
    (s : term V Ty Sym Fk Att V V Obj) :
  Proofs.eval_comp_law_coeval_kit.cv_kit_shape P s ->
  ecl_cv_subst (fun x => t_gen x) s = s.
Proof.
  induction s as [x|f0 args|b0 u IH|k u IH|v|z|o ty];
    cbn [Proofs.eval_comp_law_coeval_kit.cv_kit_shape]; try contradiction.
  - intro H. rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_subst_fk, (IH H).
    reflexivity.
  - intros _. reflexivity.
Qed.

Lemma cv_tr_where_subst_comp {V Ty Sym Fk Att G K Obj : Type} (P : V -> Prop)
    (A : V -> term V Ty Sym Fk Att G K Obj)
    (D : V -> term V Ty Sym Fk Att V V Obj)
    (s : term V Ty Sym Fk Att V V Obj) :
  Proofs.eval_comp_law_coeval_kit.cv_kit_shape P s ->
  ecl_cv_subst A (ecl_cv_subst D s)
  = ecl_cv_subst (fun x => ecl_cv_subst A (D x)) s.
Proof.
  induction s as [x|f0 args|b0 u IH|k u IH|v|z|o ty];
    cbn [Proofs.eval_comp_law_coeval_kit.cv_kit_shape]; try contradiction.
  - intro H. rewrite !Proofs.eval_comp_law_coeval_kit.cv_kit_subst_fk, (IH H).
    reflexivity.
  - intros _. reflexivity.
Qed.

(* A renamed copy (qc_rename, then ce_term_map) of a generator/foreign-key
   term is the substitution of the images A x into it. *)
Lemma cv_tr_where_rename_map
    {V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls G K : Type}
    (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls)
    (g0 : V -> G) (s0 : V -> K) (A : V -> term V Ty Sym Fk1 Att1 G K Obj)
    (s s' : term V Ty Sym Fk1 Att1 V V Obj) :
  Proofs.eval_comp_law_coeval_kit.cv_kit_shape
    (fun x => forall w, f x = inl w -> A x = t_gen (g0 w)) s ->
  Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    true f s = inl s' ->
  Spec.eval_coeval_pres.ce_term_map (fun k => k) (fun b => b) g0 s0 s'
  = ecl_cv_subst A s.
Proof.
  revert s'.
  induction s as [x|f0 args|b0 u IH|k u IH|v|z|o ty]; intro s';
    cbn [Proofs.eval_comp_law_coeval_kit.cv_kit_shape]; try contradiction.
  - intros H Hr.
    rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_rename_fk in Hr.
    destruct (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls true f u) as [u'|er] eqn:Eu; [|discriminate Hr].
    injection Hr as <-. cbn [Spec.eval_coeval_pres.ce_term_map].
    rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_subst_fk, (IH u' H eq_refl).
    reflexivity.
  - intros H Hr. cbn [Spec.eval_query_comp.qc_rename] in Hr.
    destruct (f v) as [w|er] eqn:Ef; [|discriminate Hr].
    injection Hr as <-. cbn [Spec.eval_coeval_pres.ce_term_map].
    rewrite Proofs.eval_comp_law_coeval_kit.cv_kit_subst_gen.
    symmetry. exact (H w eq_refl).
Qed.

(* An equation of P (or a trivial one) between two terms of one entity is
   provable in P. *)
Lemma cv_tr_where_ax {V Ty En Sym Fk Att G K Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (Kd : forall x y : K, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att G K Obj)
    (l r : term V Ty Sym Fk Att G K Obj) (en : En) :
  (l = r \/ In (Build_inst_eq l r) (inst_eqs P)) ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gd Kd Objd End P en l ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gd Kd Objd End P en r ->
  Spec.base_saturate_correct.pres_provable Vd Tyd Symd Fkd Attd Gd Kd Objd End P l r.
Proof.
  intros [<-|Hin] Hl Hr.
  - eapply Spec.base_decide_sound.pv_refl; [intros x s []|exact Hl].
  - eapply Spec.base_decide_sound.pv_ax.
    + cbn [kb_eqs Spec.base_saturate_correct.col_theory col_to_kb].
      apply in_map_iff. exists (Build_col_eq [] l r). split; [reflexivity|].
      cbn [col_eqs inst_collage]. apply in_app_iff. right.
      exact (in_map inst_eq_to_col _ _ Hin).
    + intros x s [].
    + exact Hl.
    + exact Hr.
Qed.

Lemma cv_tr_where_ptv_nil {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.pi_universal.pu_term_values java_tys obj_test Tyd [] ts = [].
Proof.
  unfold Spec.pi_universal.pu_term_values.
  induction (flat_map Spec.base_collage.term_objs ts) as [|p l IH]; cbn;
    [reflexivity|exact IH].
Qed.

Lemma cv_tr_where_th {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  sig_sorts (ts_sig (sch_ts (inst_sch P))) = [] ->
  Spec.pi_universal.pu_th_with java_tys obj_test Tyd P [] ts
  = Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage P).
Proof.
  intros H.
  assert (E : sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P)) = [])
    by exact H.
  unfold Spec.pi_universal.pu_th_with. rewrite E, cv_tr_where_ptv_nil. reflexivity.
Qed.

Lemma cv_tr_where_sws {Ty En : Type} (s : Spec.base_term_type.sort Ty En) :
  Spec.sort_with_check_agree.sws_sort (Proofs.check_sort_to_sort_of.csso_osw s) = s.
Proof. destruct s; reflexivity. Qed.

Lemma cv_tr_where_tr2 {X : Type} (P : X -> X -> Prop) (a b a' b' : X) :
  a = a' -> b = b' -> P a b -> P a' b'.
Proof. intros -> ->. exact (fun H => H). Qed.

Lemma cv_tr_where_opt {A B : Type} (m : option A) (a : A) (f : A -> B) (d : B) :
  m = Some a -> match m with Some s => f s | None => d end = f a.
Proof. intros ->. reflexivity. Qed.

Lemma cv_tr_where_key_assoc {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  key_lookup d k l = Spec.base_term_type.assoc_lookup d k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (d k k'); [reflexivity|exact IH].
Qed.

(* The image of a generator/foreign-key term under a transform is a
   substitution of the transform's generator images into it. *)
Lemma cv_tr_where_tf_img {V Ty En Sym Fk Att Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att V V V V Obj)
    (P0 : V -> Prop) (s l : term V Ty Sym Fk Att V V Obj) :
  Proofs.eval_comp_law_coeval_kit.cv_kit_shape P0 s ->
  Spec.base_transform.tf_apply Vd Vd T s = inl l ->
  exists D, l = ecl_cv_subst D s /\
    Proofs.eval_comp_law_coeval_kit.cv_kit_shape
      (fun x => Spec.base_term_type.assoc_lookup Vd x (Spec.base_transform.tf_gens T)
                = Some (D x)) s.
Proof.
  intros Hs Hl.
  assert (Hl' : Spec.base_transform.tf_apply Vd Vd T
                  (ecl_cv_subst (fun x => t_gen x) s) = inl l)
    by (rewrite (cv_tr_where_subst_id P0 s Hs); exact Hl).
  destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_F_subst_inv
    (Spec.base_transform.tf_apply Vd Vd T)
    (Proofs.eval_comp_law_coeval_kit.cv_kit_tf_fk Vd Vd T) P0
    (fun x => t_gen x) s l Hs Hl') as [H1 H2].
  exists (Proofs.eval_comp_law_coeval_kit.cv_kit_dflt
    (Spec.base_transform.tf_apply Vd Vd T) (fun x => t_gen x)).
  split; [exact H2|].
  eapply Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono; [|exact H1].
  intros x [_ Hx]. exact (Proofs.eval_comp_law_coeval_kit.cv_kit_tf_gen_inv Vd Vd T x _ Hx).
Qed.

(* Q1's check of a target foreign key k: e1 -> e2: the images of a
   WHERE equation of e2's block under k's transform are provably equal
   in the frozen block of e1. *)
Lemma cv_tr_where_fk_prov {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  Spec.eval_coeval_chain.ccc_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    d_of qfuel fk_dv Q1 ->
  sch_ts (q_src Q1) = ts_empty ->
  forall k e1 e2 b1 w,
    Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (e1, e2) ->
    q_block_of En2_eq_dec Q1 e2 = Some b1 -> In w (qb_where b1) ->
    exists bs c l r,
      q_block_of En2_eq_dec Q1 e1 = Some bs /\ q_fk_of Fk2_eq_dec Q1 k = Some c /\
      Spec.base_transform.tf_apply V_eq_dec V_eq_dec
        (Spec.base_transform.Build_transform (qb_frozen (q_src Q1) b1)
           (qb_frozen (q_src Q1) bs) (qk_gens c) (qk_sks c)) (ieq_lhs w) = inl l /\
      Spec.base_transform.tf_apply V_eq_dec V_eq_dec
        (Spec.base_transform.Build_transform (qb_frozen (q_src Q1) b1)
           (qb_frozen (q_src Q1) bs) (qk_gens c) (qk_sks c)) (ieq_rhs w) = inl r /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec En1_eq_dec
        (qb_frozen (q_src Q1) bs) l r.
Proof.
  intros Hqok Hts k e1 e2 b1 w Hk Hb1 Hw.
  destruct Hqok as (_ & _ & _ & Hdr & Hchk & _ & _).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of qfuel fk_dv false Q1 (or_introl Hchk))
    as ((_ & _ & _ & _ & Htotfk & _) & _ & _).
  destruct (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En1 Sym Fk1 Att1 En2
       Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
       Att2_eq_dec d_of qfuel fk_dv Q1 Hchk) as (_ & _ & Hval).
  assert (Hhas : has_key (sch_fks (q_dst Q1)) k)
    by (exists (e1, e2); exact (Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in _ _ _ _ Hk)).
  destruct (Hval k (Htotfk k Hhas) e1 e2 Hk) as (T & HT & _ & _ & Hcheck).
  cbv beta iota in Hcheck.
  destruct (Proofs.eval_comp_law_o1eqs_s_carry_typed.oe_carry_typed_fk_shape
    En2_eq_dec Fk2_eq_dec Q1 k T HT)
    as (e1' & e2' & bs & b1' & c & Hk' & Hb1' & Hbs & Hc & ET).
  rewrite Hk in Hk'. injection Hk' as <- <-.
  rewrite Hb1 in Hb1'. injection Hb1' as <-. subst T.
  destruct (proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) Hcheck w Hw)
    as (l & r & s0 & [Hl Hr] & Hdl & Hdr' & Hsl & Hsr & Hask).
  exists bs, c, l, r.
  split; [exact Hbs|]. split; [unfold q_fk_of; exact Hc|].
  split; [exact Hl|]. split; [exact Hr|].
  unfold Spec.base_transform_check.tfc_ask, Spec.base_decide.ask,
    Spec.eval_query_check.q_dp in Hask.
  destruct (d_of e1 qfuel _) as [qq|why] eqn:Ed; [|discriminate Hask].
  pose proof (HA := Hdr e1 qfuel _ qq Ed).
  assert (Hsorts : sig_sorts (ts_sig (sch_ts (q_src Q1))) = [])
    by (rewrite Hts; reflexivity).
  pose proof (Hsol := Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
    V Ty En1 Sym Fk1 Att1 V V V V Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
    _ [] [l] l (Proofs.check_sort_to_sort_of.csso_osw s0) (or_introl eq_refl)
    ltac:(rewrite cv_tr_where_sws; exact Hdl)).
  pose proof (Hsor := Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
    V Ty En1 Sym Fk1 Att1 V V V V Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec Obj_eq_dec
    _ [] [r] r (Proofs.check_sort_to_sort_of.csso_osw s0) (or_introl eq_refl)
    ltac:(rewrite cv_tr_where_sws; exact Hdr')).
  cbn [Spec.base_transform.tf_dst] in Hsol, Hsor.
  rewrite (cv_tr_where_th java_tys obj_test Ty_eq_dec (qb_frozen (q_src Q1) bs) _ Hsorts) in Hsol.
  rewrite (cv_tr_where_th java_tys obj_test Ty_eq_dec (qb_frozen (q_src Q1) bs) _ Hsorts) in Hsor.
  exact (proj1 (HA [] l r (conj (fun x s' (H : In (x, s') []) => match H with end)
                (ex_intro _ _ (conj Hsol Hsor)))) Hask).
Qed.


(* Third conjunct of w1_struct, without NoDup of the FROM names: sort-
   functional FROM lists and cwf_dedup_in instead. *)
Section CwfW1Struct3.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable En3_eq_dec : forall x y : En3, {x = y} + {x <> y}.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.
  Variable e : En3.
  Variable b2 : q_block V Ty En2 Sym Fk2 Att2 Obj.
  Hypothesis Hb2 : q_block_of En3_eq_dec Q2 e = Some b2.
  Hypothesis Hfun : forall (v : V) (s s' : En2 + Ty), In (v, s) (qb_from b2) ->
       In (v, s') (qb_from b2) -> s = s'.
  Hypothesis HDI : cwf_dedup_in.

  Lemma cwf_w1_struct3 ps w1 :
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
    Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec Q1 e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) b2 = inl w1 ->
    forall v e' b1 eq, In (v, inl e') (qb_from b2) ->
          q_block_of En2_eq_dec Q1 e' = Some b1 -> In eq (qb_where b1) ->
          exists eq', In eq' w1 /\
            Spec.eval_query_comp.qc_rename_eq V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
              (Proofs.eval_comp_law_s_w1.w1_fv V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v) eq = inl eq'.
  Proof.
    intros Hps Hq1.
    unfold Spec.eval_query_comp.qc_block_pairs, Spec.eval_query_comp.qc_q2_block in Hps.
    rewrite Hb2 in Hps. cbv iota in Hps.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hps as [gbs [Hg Hps]].
    unfold Spec.eval_query_comp.qc_q1_eqs in Hq1.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hq1 as [gbs' [Hg' Hq1]].
    rewrite Hg in Hg'. injection Hg' as <-.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hq1 as [ls [Hls Hq1]].
    cbv beta in Hq1. injection Hq1 as Hq1.
    assert (Gb2 : forall v e' b1, In (v, inl e') (qb_from b2) ->
       q_block_of En2_eq_dec Q1 e' = Some b1 -> In ((v, e'), b1) gbs).
    { intros v e' b1 Hin Hq.
      unfold Spec.eval_query_comp.qc_gen_blocks in Hg.
      pose proof (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hg) as HF.
      assert (Hin2 : In (v, e') (Spec.eval_query_comp.qc_sort ent2_cmp
         (qb_gens_of (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b2))))).
      { apply (Permutation_in _ (Permutation_sym (Proofs.eval_query_comp_decl.qcd_sort_perm V ent2_cmp _))).
        apply Proofs.eval_comp_law_s_w1.w1_gens_in_conv.
        apply (proj2 (HDI V (En2 + Ty)%type V_eq_dec (qb_from b2) [] v (inl e') Hfun)).
        split; [exact Hin | intros []]. }
      destruct (Proofs.eval_comp_law_s_w1.w1_forall2_in _ _ _ _ HF Hin2) as [y' [Hy Hyin]].
      cbn beta in Hyin. unfold Spec.eval_query_comp.qc_q1_block in Hyin. cbn [snd] in Hyin.
      rewrite Hq in Hyin. injection Hyin as <-. exact Hy. }
    intros v e' b1 eq Hv Hq Heq.
    pose proof (Gb2 _ _ _ Hv Hq) as Hpb.
    pose proof (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hls) as HF.
    destruct (Proofs.eval_comp_law_s_w1.w1_forall2_in _ _ _ _ HF Hpb) as [l0 [Hl0 Hf]].
    cbn beta in Hf. cbn [fst snd] in Hf.
    pose proof (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hf) as HF2.
    destruct (Proofs.eval_comp_law_s_w1.w1_forall2_in _ _ _ _ HF2 Heq) as [eq' [Heq' Hr]].
    exists eq'. split; [|exact Hr].
    rewrite <- Hq1. apply in_concat. exists l0. split; assumption.
  Qed.
End CwfW1Struct3.

Section CvTrWhere.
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
          (q1fuel q2fuel : nat) (fk_dv1 : Fk2 -> bool) (fk_dv2 : Fk3 -> bool)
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
          (d2 : decider V Ty En2 Sym Fk2 Att2
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj
                 (collage V Ty En2 Sym Fk2 Att2
                    (Spec.eval_coeval_pres.ce_gen V En3)
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj))
          (order2 : list nat)
          (XJ2 XQ2 : Spec.sigma_check.sch_rx TE IM OK OV NM RT OX)
          (o2 : Spec.eval_coeval.coeval_tables_out V Ty Sym En2 Fk2 Att2 En3
                 Att3 Sk Obj)
          (Pc : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En3)
                 (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj)
          (P1 : inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2
                    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Att2) Obj).
  Hypothesis Hctx :
    cwf_ctx TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1.
  Let G3D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec.
  Let K3D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec
                 Sk_eq_dec Att3_eq_dec.
  Let G2D := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec.
  Let K2D := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec
                 K3D Att2_eq_dec.
  Let P2 := Spec.eval_coeval.cv_out_pres o2.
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

  Hypothesis HTS : cwf_tr_sort.
  Hypothesis HFI : ecl_cv_frozen_interp.
  Hypothesis HGU : cwf_gen_uniq.
  Hypothesis HDI : cwf_dedup_in.
  Hypothesis HQP : cwf_q1_vars_perm.
  Hypothesis HST : cwf_struct.

  Lemma cv_tr_where_schc : inst_sch Pc = q_src Q1.
  Proof.
    destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3 & HschIJ & Hwf & HsksIJ & HdJ & Hsat & Hta & Hd2 & Hco2 & Hcoc & Hco1 & HsksPc & HsksP1).
    destruct (Proofs.eval_query_comp_core.query_comp_src_dst_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hqc) as [Hqs _].
    unfold Spec.eval_coeval_pres.coeval_pres in Hcoc.
    repeat (match type of Hcoc with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate Hcoc end).
    injection Hcoc as E. rewrite <- E. cbn. exact Hqs.
  Qed.

  Lemma cv_tr_where_sch2 : inst_sch P2 = q_dst Q1.
  Proof.
    destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3 & HschIJ & Hwf & HsksIJ & HdJ & Hsat & Hta & Hd2 & Hco2 & Hcoc & Hco1 & HsksPc & HsksP1).
    pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
      V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
      OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
      Sk_eq_dec Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
      (inst_sch IJ) JT JA Q2 o2 Hco2) as HscM.
    unfold P2. rewrite HscM. exact Hsrc.
  Qed.

  Lemma cv_tr_where_sort : forall e2 r b1 u en,
    EN2 e2 r -> q_block_of En2_eq_dec Q1 e2 = Some b1 ->
    In (u, inl en) (qb_from b1) -> ENc en (TR r u).
  Proof.
    exact (HTS HDI HQP HST HGU TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx).
  Qed.

  Lemma cv_tr_where_tr_fk k a u :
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

  Lemma cv_tr_where_sides e2 r b1 w :
    EN2 e2 r -> q_block_of En2_eq_dec Q1 e2 = Some b1 -> In w (qb_where b1) ->
    exists en, ENc en (ecl_cv_subst (TR r) (ieq_lhs w)) /\
      ENc en (ecl_cv_subst (TR r) (ieq_rhs w)) /\
      Proofs.eval_comp_law_coeval_kit.cv_kit_shape (fun g => exists e,
        Spec.base_term_type.assoc_lookup V_eq_dec g (qb_gens_of (qb_from b1)) = Some e)
        (ieq_lhs w) /\
      Proofs.eval_comp_law_coeval_kit.cv_kit_shape (fun g => exists e,
        Spec.base_term_type.assoc_lookup V_eq_dec g (qb_gens_of (qb_from b1)) = Some e)
        (ieq_rhs w).
  Proof.
    intros H Hb1 Hw.
    pose proof Hctx as Hc. destruct Hc as (_ & _ & Hqok1 & _ & _ & _ & _ & Hts1 & _).
    destruct Hqok1 as (_ & _ & _ & _ & Hchk1 & _ & _).
    destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_where_fsort java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of1 q1fuel fk_dv1 Q1 Hchk1 e2 b1 w (proj1 Hts1) Hb1 Hw)
      as (en & Hfl & Hfr).
    assert (Ha : forall x e', Spec.base_term_type.assoc_lookup V_eq_dec x
                   (qb_gens_of (qb_from b1)) = Some e' -> ENc e' (TR r x)).
    { intros x e' Hx. apply (cv_tr_where_sort e2 r b1 x e' H Hb1).
      apply Proofs.eval_comp_law_s_w1.w1_gens_in.
      exact (Proofs.eval_comp_law_coeval_kit.cv_kit_assoc_in _ _ _ _ Hx). }
    exists en. split; [|split; [|split]].
    - apply (Proofs.eval_comp_law_coeval_kit.cv_kit_subst_sort V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec Pc (TR r)
        (qb_gens_of (qb_from b1)) (ieq_lhs w) en);
        [rewrite cv_tr_where_schc; exact Hfl | exact Ha].
    - apply (Proofs.eval_comp_law_coeval_kit.cv_kit_subst_sort V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec Pc (TR r)
        (qb_gens_of (qb_from b1)) (ieq_rhs w) en);
        [rewrite cv_tr_where_schc; exact Hfr | exact Ha].
    - exact (Proofs.eval_comp_law_coeval_kit.cv_kit_fsort_shape _ _ _ _ _ _ _ Hfl).
    - exact (Proofs.eval_comp_law_coeval_kit.cv_kit_fsort_shape _ _ _ _ _ _ _ Hfr).
  Qed.
  Lemma cv_tr_where_gen g e2 b1 w :
    EN2 e2 (t_gen g) -> q_block_of En2_eq_dec Q1 e2 = Some b1 -> In w (qb_where b1) ->
    PROVc (ecl_cv_subst (TR (t_gen g)) (ieq_lhs w))
          (ecl_cv_subst (TR (t_gen g)) (ieq_rhs w)).
  Proof.
    intros H Hb1 Hw.
    destruct (cv_tr_where_sides e2 (t_gen g) b1 w H Hb1 Hw)
      as (en & Hel & Her & Shl & Shr).
    pose proof Hctx as Hc.
    destruct Hc as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hef1 & Hef2 & Hts1 & Hts2 & Hts3 & HschIJ & Hwf & HsksIJ & HdJ & Hsat & Hta & Hd2 & Hco2 & Hcoc & Hco1 & HsksPc & HsksP1).
    pose proof Hcoc as HPc.
    pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_ok_pres o d2 fuel order2
      reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
    destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_cv_gen_inv V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec En2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
      Sk_eq_dec Obj_eq_dec (inst_sch IJ) JT JA Q2 _ HP2 g e2 H)
      as (v2 & j3 & t3 & b2 & -> & Ht & Hj & Hb2 & Hv2).
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ HPc t3 j3 Ht Hj) as (es & Hr0 & Hes).
    unfold Spec.eval_coeval_pres.ce_row_eqs, Spec.eval_coeval_pres.ce_block in Hr0.
    destruct (q_block_of En3_eq_dec Q t3) as [bQ|] eqn:Eb; [|discriminate Hr0].
    match type of Hr0 with context [Spec.eval_coeval_pres.ce_all ?f (fks_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (fks_from a b c d)) as [fes|er] eqn:Ef; [|discriminate Hr0] end.
    match type of Hr0 with context [Spec.eval_coeval_pres.ce_all ?f (atts_from ?a ?b ?c ?d)] =>
      destruct (Spec.eval_coeval_pres.ce_all f (atts_from a b c d)) as [aes|er] eqn:Ea; [|discriminate Hr0] end.
    injection Hr0 as <-.
    pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Q1 Q2 Q t3 bQ Hqc Eb) as Hd.
    unfold Spec.eval_query_comp.qc_block_decl in Hd.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [b2'|er2] eqn:G2; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [ps|er3] eqn:G3; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w1|er4] eqn:G4; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w2|er5] eqn:G5; [|discriminate]
    end.
    injection Hd as <-.
    unfold Spec.eval_query_comp.qc_q2_block in G2.
    rewrite Hb2 in G2. injection G2 as Eb2. subst b2'.
    destruct Hqok2 as (_ & _ & _ & _ & _ & Hs2 & Hn2).
    pose proof (cwf_w1_struct3 V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
      En3 Fk3 Att3 Obj Cls V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec nm y ent1_cmp
      ent2_cmp entT_cmp Q1 Q2 t3 b2 Hb2 (Hn2 t3 b2 Hb2) HDI ps w1 G3 G4) as S3.
    destruct (S3 v2 e2 b1 w (Proofs.eval_comp_law_s_w1.w1_gens_in _ _ _ Hv2) Hb1 Hw)
      as (eq' & Hin' & Hren).
    destruct (Proofs.eval_comp_law_s_w1.w1_rename_eq_inv _ _ _ _ _ _ _ _ _ _ _ _ _
      _ w eq' Hren) as [Hrl Hrr].
    assert (Hgx : forall x w0,
      Proofs.eval_comp_law_s_w1.w1_fv V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
        V_eq_dec t3 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v2 x = inl w0 ->
      TR (t_gen (v2, j3, t3)) x = t_gen (w0, j3, t3)).
    { intros x w0 Hf. unfold TR, ecl_cv_tr. cbn [Spec.base_term.term_fold].
      rewrite G3, (Proofs.eval_comp_law_s_w1.w1_fv_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ Hf).
      reflexivity. }
    pose proof (cv_tr_where_rename_map (G := Spec.eval_coeval_pres.ce_gen V En3)
      (K := Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) _ (fun x => (x, j3, t3))
      (fun x => inl (x, j3, t3)) (TR (t_gen (v2, j3, t3))) _ _
      (Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono _ _ _
         (fun x _ w0 Hf => Hgx x w0 Hf) Shl) Hrl) as El.
    pose proof (cv_tr_where_rename_map (G := Spec.eval_coeval_pres.ce_gen V En3)
      (K := Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) _ (fun x => (x, j3, t3))
      (fun x => inl (x, j3, t3)) (TR (t_gen (v2, j3, t3))) _ _
      (Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono _ _ _
         (fun x _ w0 Hf => Hgx x w0 Hf) Shr) Hrr) as Er.
    pose proof (eq_ind _ (ENc en) Hel _ (eq_sym El)) as Hel'.
    pose proof (eq_ind _ (ENc en) Her _ (eq_sym Er)) as Her'.
    apply (cv_tr_where_tr2 PROVc _ _ _ _ El Er).
    unfold Spec.eval_coeval_pres.ce_where_eqs in Hes. cbn [qb_where] in Hes.
    pose proof (fun e He => Hes e (in_or_app _ _ _ (or_introl
      (proj2 (in_flat_map _ _ _) (ex_intro _ eq' (conj (in_or_app _ _ _ (or_introl Hin')) He))))))
      as Hq.
    cbv beta in Hq.
    unfold Spec.eval_coeval_pres.ce_eq_if, Spec.eval_coeval_pres.ce_copy in Hq.
    match type of Hq with context [if ?b then _ else _] =>
      destruct b eqn:Eqb end.
    - apply (Proofs.base_term.term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        in Eqb.
      exact (cv_tr_where_ax _ _ _ _ _ _ _ _ _ Pc _ _ en (or_introl Eqb) Hel' Her').
    - exact (cv_tr_where_ax _ _ _ _ _ _ _ _ _ Pc _ _ en
        (or_intror (Hq _ (or_introl eq_refl))) Hel' Her').
  Qed.
  Lemma cv_tr_where_fk k a e2 b1 w :
    (forall e2' b1' w', EN2 e2' a -> q_block_of En2_eq_dec Q1 e2' = Some b1' ->
       In w' (qb_where b1') ->
       PROVc (ecl_cv_subst (TR a) (ieq_lhs w')) (ecl_cv_subst (TR a) (ieq_rhs w'))) ->
    EN2 e2 (t_fk k a) -> q_block_of En2_eq_dec Q1 e2 = Some b1 -> In w (qb_where b1) ->
    PROVc (ecl_cv_subst (TR (t_fk k a)) (ieq_lhs w))
          (ecl_cv_subst (TR (t_fk k a)) (ieq_rhs w)).
  Proof.
    intros IH H Hb1 Hw.
    destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_fk_inv
      _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (e1 & Hkl & Ha).
    rewrite cv_tr_where_sch2 in Hkl.
    pose proof Hctx as Hc. destruct Hc as (_ & _ & Hqok1 & _ & _ & _ & _ & Hts1 & _).
    pose proof Hqok1 as Hq. destruct Hq as (_ & _ & _ & _ & Hchk1 & Hsks1 & _).
    destruct (cv_tr_where_fk_prov java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      d_of1 q1fuel fk_dv1 Q1 Hqok1 (proj1 Hts1) k e1 e2 b1 w Hkl Hb1 Hw)
      as (bs & c & l & r & Hbs & Hc & Hl & Hr & Hpv).
    pose proof (HFI _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec G3D K3D Obj_eq_dec En1_eq_dec (q_src Q1) bs Pc (TR a)
      cv_tr_where_schc (Hsks1 e1 bs Hbs)
      (fun v en Hv => cv_tr_where_sort e1 a bs v en Ha Hbs Hv)
      (fun w' Hw' => IH e1 bs w' Ha Hbs Hw') l r Hpv) as Hfin.
    destruct (Proofs.eval_comp_law_coeval_kit.cv_kit_where_fsort java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec d_of1 q1fuel fk_dv1 Q1 Hchk1 e2 b1 w (proj1 Hts1) Hb1 Hw)
      as (en & Hfl & Hfr).
    pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_fsort_shape _ _ _ _ _ _ _ Hfl)
      as Shl.
    pose proof (Proofs.eval_comp_law_coeval_kit.cv_kit_fsort_shape _ _ _ _ _ _ _ Hfr)
      as Shr.
    destruct (cv_tr_where_tf_img V_eq_dec _ _ _ _ Shl Hl) as (Dl & El & HDl).
    destruct (cv_tr_where_tf_img V_eq_dec _ _ _ _ Shr Hr) as (Dr & Er & HDr).
    cbn [Spec.base_transform.tf_gens] in HDl, HDr.
    subst l r.
    rewrite (cv_tr_where_subst_comp _ (TR a) Dl (ieq_lhs w) HDl),
      (cv_tr_where_subst_comp _ (TR a) Dr (ieq_rhs w) HDr) in Hfin.
    assert (HXl : Proofs.eval_comp_law_coeval_kit.cv_kit_shape
      (fun x => TR (t_fk k a) x = ecl_cv_subst (TR a) (Dl x)) (ieq_lhs w)).
    { eapply Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono; [|exact HDl].
      intros x Hx. rewrite cv_tr_where_tr_fk, Hc.
      exact (cv_tr_where_opt _ (Dl x) (fun s => ecl_cv_subst (TR a) s) (t_var x) Hx). }
    assert (HXr : Proofs.eval_comp_law_coeval_kit.cv_kit_shape
      (fun x => TR (t_fk k a) x = ecl_cv_subst (TR a) (Dr x)) (ieq_rhs w)).
    { eapply Proofs.eval_comp_law_coeval_kit.cv_kit_shape_mono; [|exact HDr].
      intros x Hx. rewrite cv_tr_where_tr_fk, Hc.
      exact (cv_tr_where_opt _ (Dr x) (fun s => ecl_cv_subst (TR a) s) (t_var x) Hx). }
    rewrite (Proofs.eval_comp_law_coeval_kit.cv_kit_subst_ext _ _ _ HXl),
      (Proofs.eval_comp_law_coeval_kit.cv_kit_subst_ext _ _ _ HXr).
    exact Hfin.
  Qed.

  Lemma cv_tr_where_main : forall r e2 b1 w,
    EN2 e2 r -> q_block_of En2_eq_dec Q1 e2 = Some b1 -> In w (qb_where b1) ->
    PROVc (ecl_cv_subst (TR r) (ieq_lhs w)) (ecl_cv_subst (TR r) (ieq_rhs w)).
  Proof.
    intro r.
    induction r as [x|f0 args|b0 a IH|k a IH|g|z|o0 ty];
      intros e2 b1 w H Hb1 Hw;
      try (destruct (Proofs.eval_comp_law_coeval_s_tr_sort.cv_tr_sort_shape
             _ _ _ _ _ _ _ _ _ _ _ _ H) as [(k' & u' & E)|(g' & E)];
           discriminate E).
    - exact (cv_tr_where_fk k a e2 b1 w IH H Hb1 Hw).
    - exact (cv_tr_where_gen g e2 b1 w H Hb1 Hw).
  Qed.
End CvTrWhere.

Theorem cwf_tr_where_proof : cwf_tr_where.
Proof.
  unfold cwf_tr_where.
  intros HTS HFI HGU HDI HDN HQP HST TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  cbv zeta.
  intros e2 r b1 w.
  exact (cv_tr_where_main TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx HTS HFI HGU HDI HQP HST r e2 b1 w).
Qed.

Print Assumptions cwf_tr_where_proof.
