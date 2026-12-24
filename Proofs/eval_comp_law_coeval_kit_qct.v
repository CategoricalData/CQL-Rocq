(* Helper of eval-comp-law, for the
   steps ecl_cv_F_eqs_w2 and ecl_cv_F_eqs_fk. Names start with cv_qct_.
   No statement is proved here.

   cv_qct_main: if qc_trans (at the block e3, with the fresh names of
   qc_block_pairs Q1 Q2 e3) sends the FROM variable u and the path l to
   z, then the co-eval copy of z (row j3, block e3) is TR (the copy of l)
   read at u. Premises: Q1 passes eval_query_check, Q1's blocks have no
   type-sorted FROM variables, and l is a fk/gen path well sorted in
   q_dst Q1 (cv_kit_fsort over some generator list). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.rel_query
  Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_comp Spec.eval_coeval_pres Spec.eval_query_check
  Spec.base_transform Spec.base_term_type.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_comp_law_coeval_kit
  Proofs.eval_comp_law_s_where_q_terms.
Import Proofs.eval_comp_law_coeval_iface Proofs.eval_comp_law_coeval_kit.

Set Warnings "-register-all".

(* ecl_cv_subst with t_gen is the identity on shaped terms. *)
Lemma cv_qct_subst_id {V Ty Sym Fk Att Obj : Type} (Pv : V -> Prop)
    (s : term V Ty Sym Fk Att V V Obj) :
  cv_kit_shape Pv s -> ecl_cv_subst (fun x => t_gen x) s = s.
Proof.
  induction s as [x|f args|c u IH|k u IH|v|z|o ty]; cbn [cv_kit_shape]; try contradiction.
  - intro H. rewrite cv_kit_subst_fk, (IH H). reflexivity.
  - intros _. reflexivity.
Qed.

Tactic Notation "qct_step" hyp(H) simple_intropattern(pat) ident(E) :=
  match type of H with
  | context [match ?x with _ => _ end] =>
      destruct x as pat eqn:E; cbv beta iota zeta in H; try discriminate H
  end.

Section CvQct.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable mid_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable V_eq_dec    : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable En1_eq_dec  : forall x z : En1,  {x = z} + {x <> z}.
  Variable Fk1_eq_dec  : forall x z : Fk1,  {x = z} + {x <> z}.
  Variable Att1_eq_dec : forall x z : Att1, {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj).
  Variable qfuel : nat.
  Variable fk_dv : Fk2 -> bool.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.
  Variable j3 : nat.
  Variable e3 : En3.

  Local Abbreviation CP1 :=
    (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En3 Att3 Sk Obj j3 e3).
  Local Abbreviation CP2 :=
    (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk2 Att2 En3 Att3 Sk Obj j3 e3).
  Local Abbreviation TR :=
    (ecl_cv_tr Cls (Sk := Sk) V_eq_dec Ty_eq_dec Fk2_eq_dec En2_eq_dec En3_eq_dec
       nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2).
  Local Abbreviation RT := (term V Ty Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En3)
    (Spec.eval_coeval_pres.ce_sk V En3 Sk Att3) Obj).
  Local Abbreviation BP :=
    (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
       Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
       En2_eq_dec En3_eq_dec Q1 Q2 e3).
  Local Abbreviation ISO ps := (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps).
  Local Abbreviation FWD := (Spec.eval_query_comp.qc_iso_fwd V V_eq_dec).
  Local Abbreviation FS2 gens :=
    (cv_kit_fsort Fk2_eq_dec En2_eq_dec V_eq_dec (sch_fks (q_dst Q1)) gens).
  Local Abbreviation PATH := (Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation GET0 := (Spec.eval_query_comp.qc_get0 V Ty Sym Fk2 Att2 Obj V_eq_dec).
  Local Abbreviation COMPOSE := (Spec.eval_query_comp.qc_compose V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls En2_eq_dec Fk2_eq_dec Q1).
  Local Abbreviation APPLY := (Spec.eval_query_comp.qc_apply V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec).
  Local Abbreviation REN := (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls false).
  Local Abbreviation QERR :=
    (Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation CHK1 :=
    (Spec.eval_query_check.eval_query_check java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv false Q1
     = Spec.eval_query_check.eqc_ok).

  (* TR on a generator of the copy. *)
  Lemma cv_qct_tr_gen ps g u w :
    BP = inl ps -> FWD (ISO ps) g u = Some w ->
    TR (t_gen (g, j3, e3)) u = t_gen (w, j3, e3).
  Proof.
    intros H1 H2.
    transitivity (match BP return RT with
                  | inl ps' => match FWD (ISO ps') g u return RT with
                               | Some w' => t_gen (w', j3, e3)
                               | None => t_var u
                               end
                  | inr _ => t_var u
                  end); [reflexivity|].
    rewrite H1, H2. reflexivity.
  Qed.

  (* TR on a foreign key of the copy. *)
  Lemma cv_qct_tr_fk k a u c s :
    q_fk_of Fk2_eq_dec Q1 k = Some c ->
    Spec.base_term_type.assoc_lookup V_eq_dec u (qk_gens c) = Some s ->
    TR (CP2 (t_fk k a)) u = ecl_cv_subst (TR (CP2 a)) s.
  Proof.
    intros H1 H2.
    transitivity (match q_fk_of Fk2_eq_dec Q1 k return RT with
                  | Some c' =>
                      match Spec.base_term_type.assoc_lookup V_eq_dec u (qk_gens c') return RT with
                      | Some s' => ecl_cv_subst (TR (CP2 a)) s'
                      | None => t_var u
                      end
                  | None => t_var u
                  end); [reflexivity|].
    rewrite H1, H2. reflexivity.
  Qed.

  (* The copy commutes with ecl_cv_subst. *)
  Lemma cv_qct_copy_subst (Pv : V -> Prop) (a : V -> term V Ty Sym Fk1 Att1 V V Obj)
      (s : term V Ty Sym Fk1 Att1 V V Obj) :
    cv_kit_shape Pv s -> CP1 (ecl_cv_subst a s) = ecl_cv_subst (fun x => CP1 (a x)) s.
  Proof.
    intro H. unfold Spec.eval_coeval_pres.ce_copy.
    exact (cv_kit_map_subst _ _ Pv a s H).
  Qed.

  (* A well-sorted path has one generator g at its bottom. *)
  Lemma cv_qct_get0 gens (l : term V Ty Sym Fk2 Att2 V V Obj) en :
    FS2 gens l = Some en ->
    exists g, cv_kit_shape (fun g' => g' = g) l /\ GET0 l = Some g.
  Proof.
    intro H.
    assert (Hg : exists g, cv_kit_shape (fun g' => g' = g) l /\
                   Spec.eval_query_comp.qc_gens2 V Ty Sym Fk2 Att2 Obj l = [g]).
    { revert en H.
      induction l as [x|f args|b u IH|k u IH|v|z|o ty]; intros en H; try discriminate H.
      - apply cv_kit_fsort_fk in H. destruct H as (e1 & Hu & _).
        destruct (IH e1 Hu) as (g & Hs & Hgs). exists g. split; [exact Hs|].
        cbn [Spec.eval_query_comp.qc_gens2]. exact Hgs.
      - exists v. split; reflexivity. }
    destruct Hg as (g & Hs & Hgs). exists g. split; [exact Hs|].
    unfold Spec.eval_query_comp.qc_get0. rewrite Hgs. reflexivity.
  Qed.

  (* The fk part, by induction on the path. *)
  Lemma cv_qct_core (Hchk1 : CHK1) (g : V) (f : V -> V + QERR) :
    (forall u' w, f u' = inl w -> TR (t_gen (g, j3, e3)) u' = t_gen (w, j3, e3)) ->
    forall gens (l : term V Ty Sym Fk2 Att2 V V Obj) en p ts b u en_u z0 z,
    FS2 gens l = Some en -> cv_kit_shape (fun g' => g' = g) l -> PATH l = Some p ->
    COMPOSE p en = inl ts -> q_block_of En2_eq_dec Q1 en = Some b ->
    In (u, en_u) (qb_gens_of (qb_from b)) ->
    APPLY ts (t_gen u) = inl z0 -> REN f z0 = inl z ->
    CP1 z = TR (CP2 l) u.
  Proof.
    intros Hf gens l.
    induction l as [x|fn args|at' a IH|k a IH|v|sk|o ty];
      intros en p ts b u en_u z0 z Hfs Hsh Hp Hc Hb Hu Ha Hr; try discriminate Hfs.
    - (* t_fk k a *)
      apply cv_kit_fsort_fk in Hfs. destruct Hfs as (ea & Hfa & Hk).
      cbn [cv_kit_shape] in Hsh.
      cbn [Spec.eval_query_comp.qc_path] in Hp.
      destruct (PATH a) as [p'|] eqn:Ep; [|discriminate Hp].
      injection Hp as <-.
      cbn [Spec.eval_query_comp.qc_compose] in Hc. rewrite Hk in Hc.
      cbv beta iota zeta in Hc.
      destruct (COMPOSE p' ea) as [ts'|er] eqn:Ec; [|discriminate Hc].
      destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k) as [T|m] eqn:Et;
        [|discriminate Hc].
      injection Hc as <-.
      unfold q_fk_transform in Et. rewrite Hk in Et. cbv beta iota zeta in Et.
      rewrite Hb in Et. cbv beta iota zeta in Et.
      destruct (q_block_of En2_eq_dec Q1 ea) as [b1|] eqn:Hb1; [|discriminate Et].
      cbv beta iota zeta in Et.
      destruct (cv_kit_fk_fsort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel
        fk_dv Q1 Hchk1 k ea en b1 b Hk Hb1 Hb) as (c & Hcf & Hgens).
      rewrite Hcf in Et. cbv beta iota zeta in Et. injection Et as <-.
      destruct (Hgens u en_u Hu) as (s & Hs & Hfss).
      cbn [Spec.eval_query_comp.qc_apply] in Ha.
      erewrite (cv_kit_tf_gen V_eq_dec V_eq_dec _ u s) in Ha by exact Hs.
      cbv beta iota zeta in Ha.
      pose proof (cv_kit_fsort_shape Fk1_eq_dec En1_eq_dec V_eq_dec _ _ s en_u Hfss)
        as Hshs.
      rewrite <- (cv_qct_subst_id _ s Hshs) in Ha.
      destruct (cv_kit_F_subst_inv (APPLY ts') (cv_kit_apply_fk V_eq_dec ts') _
        (fun x => t_gen x) s z0 Hshs Ha) as [Hsh1 Ez0].
      subst z0.
      destruct (cv_kit_F_subst_inv (REN f) (cv_kit_rename_fk false f) _
        (cv_kit_dflt (APPLY ts') (fun x => t_gen x)) s z Hsh1 Hr) as [Hsh2 Ez].
      subst z.
      rewrite (cv_qct_copy_subst _ _ s Hsh2).
      rewrite (cv_qct_tr_fk k a u c s Hcf Hs).
      apply cv_kit_subst_ext.
      refine (cv_kit_shape_mono _ _ s _ Hsh2).
      intros x Hx. cbv beta in Hx. destruct Hx as [[[ex Hex] Hx1] Hx2].
      exact (IH ea p' ts' b1 x ex _ _ Hfa Hsh eq_refl Ec Hb1 (cv_kit_assoc_in _ _ _ _ Hex)
               Hx1 Hx2).
    - (* t_gen v *)
      cbn [cv_kit_shape] in Hsh. subst v.
      cbn [Spec.eval_query_comp.qc_path] in Hp. injection Hp as <-.
      cbn [Spec.eval_query_comp.qc_compose] in Hc. rewrite Hb in Hc.
      cbv beta iota zeta in Hc. injection Hc as <-.
      cbn [Spec.eval_query_comp.qc_apply] in Ha. injection Ha as <-.
      cbn [Spec.eval_query_comp.qc_rename] in Hr.
      destruct (f u) as [w|er] eqn:Ef; cbv beta iota zeta in Hr; [|discriminate Hr].
      injection Hr as <-.
      symmetry. exact (Hf u w Ef).
  Qed.

  Lemma cv_qct_main (Hchk1 : CHK1)
      (Hsks1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b ->
                 qb_sks_of (qb_from b) = [])
      ps gens (l : term V Ty Sym Fk2 Att2 V V Obj) enl u z :
    BP = inl ps -> FS2 gens l = Some enl ->
    Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
      Obj Cls mid_java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec En3_eq_dec Q1 Q2 e3 (ISO ps) u l = inl z ->
    CP1 z = TR (CP2 l) u.
  Proof.
    intros Hps Hfs H.
    destruct (cv_qct_get0 gens l enl Hfs) as (g & Hsh & Hg0).
    assert (Hf : forall u' w,
      match GET0 l with
      | Some g' => match FWD (ISO ps) g' u' with
                   | Some w' => @inl V QERR w'
                   | None => inr (Spec.eval_query_comp.qc_no_iso e3 g' u')
                   end
      | None => inr (Spec.eval_query_comp.qc_not_one_gen l)
      end = inl w ->
      TR (t_gen (g, j3, e3)) u' = t_gen (w, j3, e3)).
    { intros u' w Hw. rewrite Hg0 in Hw.
      destruct (FWD (ISO ps) g u') as [w'|] eqn:Ei; [|discriminate Hw].
      injection Hw as <-. exact (cv_qct_tr_gen ps g u' w' Hps Ei). }
    unfold Spec.eval_query_comp.qc_trans in H. cbv beta iota zeta in H.
    qct_step H [p|] Ep.
    qct_step H [b2|er] Eb2.
    qct_step H [s|w why] Ety.
    qct_step H [ty|enn] Es.
    qct_step H [ts|er] Ec.
    qct_step H [en_src|er] Esrc.
    qct_step H [bn|er] Eb1.
    assert (Hbn : q_block_of En2_eq_dec Q1 en_src = Some bn).
    { unfold Spec.eval_query_comp.qc_q1_block in Eb1.
      destruct (q_block_of En2_eq_dec Q1 en_src); [injection Eb1 as ->; reflexivity|].
      discriminate Eb1. }
    qct_step H [[en_u|ty]|] Elk.
    - (* entity-sorted u *)
      qct_step H [z0|er] Ea.
      apply cv_kit_assoc_in in Elk.
      apply (proj2 (Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in _ _ _))
        in Elk.
      pose proof Hfs as Hfs0.
      destruct l as [x|fn args|at' a|k a|v|sk|o ty]; try discriminate Hfs.
      + (* t_fk k a *)
        apply cv_kit_fsort_fk in Hfs. destruct Hfs as (ea & Hfa & Hk).
        pose proof Ep as Ep0.
        cbn [Spec.eval_query_comp.qc_path] in Ep.
        destruct (PATH a) as [p'|] eqn:Ep'; [|discriminate Ep].
        injection Ep as <-.
        unfold Spec.eval_query_comp.qc_src_en in Esrc. cbv beta iota zeta in Esrc.
        rewrite Hk in Esrc. cbv beta iota zeta in Esrc. injection Esrc as <-.
        assert (Ec' : COMPOSE (k :: p') enl = inl ts) by exact Ec.
        exact (cv_qct_core Hchk1 g _ Hf gens (t_fk k a) enl (k :: p') ts bn u en_u z0 z
                 Hfs0 Hsh Ep0 Ec' Hbn Elk Ea H).
      + (* t_gen v *)
        cbn [cv_kit_shape] in Hsh. subst v.
        cbn [Spec.eval_query_comp.qc_path] in Ep. injection Ep as <-.
        cbn [Spec.eval_query_comp.qc_compose] in Ec.
        destruct (q_block_of En2_eq_dec Q1 enn); cbv beta iota zeta in Ec;
          [|discriminate Ec].
        injection Ec as <-.
        cbn [Spec.eval_query_comp.qc_apply] in Ea. injection Ea as <-.
        cbn [Spec.eval_query_comp.qc_rename] in H.
        rewrite Hg0 in H. cbv beta iota zeta in H.
        destruct (FWD (ISO ps) g u) as [w|] eqn:Ei; [|discriminate H].
        cbv beta iota zeta in H. injection H as <-.
        symmetry. exact (cv_qct_tr_gen ps g u w Hps Ei).
    - (* type-sorted u: none, Q1's blocks have no sks *)
      exfalso.
      apply cv_kit_assoc_in in Elk.
      apply (proj2 (Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_sks_in _ _ _))
        in Elk.
      rewrite (Hsks1 _ _ Hbn) in Elk. exact Elk.
  Qed.

End CvQct.

Print Assumptions cv_qct_main.
