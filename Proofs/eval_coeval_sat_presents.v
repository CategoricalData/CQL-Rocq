(* Proofs for piece eval-coeval-sat-presents. Statement: Spec/eval_coeval_sat_presents.v
  . Proved: eval_coeval_sat_presents_proof (Print Assumptions closed).
   Method: coeval_tables_ok_iff_proof gives P, C = sigma_collage P' (P' = P with
   equations reordered) and the saturate run; coeval_tables_schema_proof gives
   inst_sch P = q_src Q; saturate_correct_sigma (sigma_sat_presents_core) gives
   sat_presents for P' (it reads only the equations en_eqs_of_col reads, so the
   ss_variable stop of saturate_inst does not arise); sat_presents_perm moves it
   from P' to P: provable/sort_of agree since the symbol tables are lookup-equal
   and the equations are equal as sets (permutation). *)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.base_decide_free Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_decide_sound
  Spec.base_diverge_guard Spec.base_saturate_correct Spec.eval_coeval.
From CqlCoq Require Import Spec.eval_coeval_sat_presents.
From CqlCoq Require Import Proofs.base_term Proofs.sigma_tables Proofs.sigma_sat_presents_core Proofs.eval_coeval.
From CqlCoq Require Import Proofs.base_talg_simplify.
From Stdlib Require Import Sorting.Permutation.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_decide_cong Spec.sigma_tables Spec.base_talg_simplify.

Scheme esp_ind := Induction for provable Sort Prop
  with esp_args_ind := Induction for provable_args Sort Prop.

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section PermTheory.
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

  Lemma esp_provable_mono (th1 th2 : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (Hso : forall c t, sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th1 c t = sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th2 c t) (Ht : kb_tys th1 = kb_tys th2)
    (He : forall e, In e (kb_eqs th1) -> In e (kb_eqs th2)) :
    forall c t u, provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th1 c t u -> provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th2 c t u.
  Proof.
    assert (Hcd : forall c, ctx_declared th1 c -> ctx_declared th2 c).
    { intros c H x s Hin. rewrite <- Ht. exact (H x s Hin). }
    assert (Hcm : forall g g' sg, ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th1 g g' sg -> ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th2 g g' sg).
    { intros g g' sg Hm x s Hx. rewrite <- Hso in Hx. rewrite <- Hso. apply Hm. exact Hx. }
    intros c t u H. revert c t u H.
    apply esp_ind with
      (P := fun c t u _ => provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th2 c t u)
      (P0 := fun c ts us _ => provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th2 c ts us).
    - intros; simpl; eapply pv_refl; [apply Hcd; assumption | rewrite <- Hso; eassumption].
    - intros; simpl; eapply pv_symm; eassumption.
    - intros; simpl; eapply pv_trans; eassumption.
    - intros; simpl; eapply pv_ax; [apply He; eassumption | apply Hcd; assumption | rewrite <- Hso; eassumption | rewrite <- Hso; eassumption].
    - intros; simpl; eapply pv_sym; [apply Hcd; assumption | assumption | rewrite <- Hso; eassumption | rewrite <- Hso; eassumption].
    - intros; simpl; eapply pv_att; [eassumption | rewrite <- Hso; eassumption | rewrite <- Hso; eassumption].
    - intros; simpl; eapply pv_fk; [eassumption | rewrite <- Hso; eassumption | rewrite <- Hso; eassumption].
    - intros; simpl; eapply pv_subst; [eassumption | apply Hcd; assumption | apply Hcm; assumption].
    - intros; simpl; eapply pa_nil.
    - intros; simpl; eapply pa_cons; [assumption | assumption].
  Qed.

  (* ---- lookup-equivalent symbol tables give the same sorts ---- *)
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation SLk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KSo := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma kb_sort_look (l1 l2 : list (hd * (list (Ty + En) * (Ty + En))))
    (H : forall h, SLk h l1 = SLk h l2) :
    forall c t, KSo l1 c t = KSo l2 c t.
  Proof.
    intro c.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              (fun t => KSo l1 c t = KSo l2 c t) _ _ _ _ _ _ _).
    - intros x; reflexivity.
    - intros f args HF. cbn [kb_sort]. rewrite H.
      destruct (SLk (h_sym f) l2) as [[ss r]|]; [|reflexivity].
      match goal with |- (if ?a then _ else _) = (if ?b then _ else _) =>
        assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
      revert ss. induction HF as [|u l Hu HF IH]; intros ss; destruct ss as [|s0 ss]; cbn; try reflexivity.
      rewrite Hu. destruct (KSo l2 c u); [|reflexivity]. f_equal. apply IH.
    - intros a u IH. cbn [kb_sort]. rewrite H.
      destruct (SLk (h_att a) l2) as [[ss r]|]; [|reflexivity].
      destruct ss as [|s0 [|s1 ss]]; try reflexivity. rewrite IH. reflexivity.
    - intros a u IH. cbn [kb_sort]. rewrite H.
      destruct (SLk (h_fk a) l2) as [[ss r]|]; [|reflexivity].
      destruct ss as [|s0 [|s1 ss]]; try reflexivity. rewrite IH. reflexivity.
    - intros g. cbn [kb_sort]. rewrite H. reflexivity.
    - intros g. cbn [kb_sort]. rewrite H. reflexivity.
    - intros o ty. cbn [kb_sort]. rewrite H. reflexivity.
  Qed.

  Lemma sym_lookup_app (h : hd) (A R : list (hd * (list (Ty + En) * (Ty + En)))) :
    SLk h (A ++ R) = match SLk h A with Some e => Some e | None => SLk h R end.
  Proof.
    induction A as [|[h' e] A IH]; cbn; [reflexivity|].
    destruct (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h'); [reflexivity|exact IH].
  Qed.

  Definition objf (p : Obj * Ty) : hd * (list (Ty + En) * (Ty + En)) :=
    (h_obj (fst p) (snd p), ([], inl (snd p))).

  Lemma look_objf_none (h : hd) (L : list (Obj * Ty)) :
    (forall o ty, h <> h_obj o ty) -> SLk h (map objf L) = None.
  Proof.
    intro Hn. induction L as [|[o ty] L IH]; cbn; [reflexivity|].
    destruct h as [f|k|a|g|s|o' ty']; cbn; try exact IH.
    exfalso. exact (Hn o' ty' eq_refl).
  Qed.

  Lemma look_objf_in (o : Obj) (ty : Ty) (L : list (Obj * Ty)) :
    In (o, ty) L -> SLk (h_obj o ty) (map objf L) = Some ([], inl ty).
  Proof.
    induction L as [|[o' ty'] L IH]; cbn; [intro H; contradiction|].
    intros [H|H].
    - injection H as E1 E2. subst o' ty'. destruct (Ty_eq_dec ty ty); [|congruence].
      destruct (Obj_eq_dec o o); [reflexivity|congruence].
    - specialize (IH H). destruct (Ty_eq_dec ty ty'); [|exact IH].
      destruct (Obj_eq_dec o o'); [|exact IH]. subst. reflexivity.
  Qed.

  Lemma look_objf_out (o : Obj) (ty : Ty) (L : list (Obj * Ty)) :
    ~ In (o, ty) L -> SLk (h_obj o ty) (map objf L) = None.
  Proof.
    induction L as [|[o' ty'] L IH]; cbn; [reflexivity|].
    intro H. assert (Hn : ~ In (o, ty) L) by (intro H'; apply H; right; exact H').
    specialize (IH Hn).
    destruct (Ty_eq_dec ty ty'); [|exact IH].
    destruct (Obj_eq_dec o o'); [|exact IH]. subst. exfalso. apply H. left. reflexivity.
  Qed.

  Lemma look_objf_same (L1 L2 : list (Obj * Ty)) (HL : forall x, In x L1 <-> In x L2)
    (R : list (hd * (list (Ty + En) * (Ty + En)))) (h : hd) :
    SLk h (map objf L1 ++ R) = SLk h (map objf L2 ++ R).
  Proof.
    rewrite !sym_lookup_app.
    destruct h as [f|k|a|g|s|o ty];
      try (rewrite !look_objf_none by (intros; discriminate); reflexivity).
    assert (Hd : forall x y : Obj * Ty, {x = y} + {x <> y}).
    { intros [a b] [c d]. destruct (Obj_eq_dec a c); [|right; congruence].
      destruct (Ty_eq_dec b d); [left; congruence|right; congruence]. }
    destruct (in_dec Hd (o, ty) L1) as [H1|H1].
    - rewrite (look_objf_in _ _ _ H1), (look_objf_in _ _ _ (proj1 (HL _) H1)). reflexivity.
    - rewrite (look_objf_out _ _ _ H1), (look_objf_out _ _ _ (fun H => H1 (proj2 (HL _) H))). reflexivity.
  Qed.

  (* ---- two instance presentations with the same equations as sets ---- *)
  Lemma inst_theory_same
    (P P' : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (Hsch : inst_sch P' = inst_sch P) (Hg : inst_gens P' = inst_gens P)
    (Hk : inst_sks P' = inst_sks P)
    (He : forall e, In e (inst_eqs P') <-> In e (inst_eqs P)) :
    (forall c t, sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory (inst_collage P')) c t
                 = sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory (inst_collage P)) c t)
    /\ kb_tys (col_theory (inst_collage P')) = kb_tys (col_theory (inst_collage P))
    /\ (forall e, In e (kb_eqs (col_theory (inst_collage P'))) <-> In e (kb_eqs (col_theory (inst_collage P)))).
  Proof.
    destruct P as [S g k es], P' as [S' g' k' es']. cbn in *. subst.
    assert (Hce : forall e, In e (col_eqs (inst_collage (Build_inst_pres S g k es'))) <->
                            In e (col_eqs (inst_collage (Build_inst_pres S g k es)))).
    { intro e. cbn. rewrite !in_app_iff, !in_map_iff. split.
      - intros [H|(x & Hx & Hin)]; [left; exact H|right; exists x; split; [exact Hx|apply He; exact Hin]].
      - intros [H|(x & Hx & Hin)]; [left; exact H|right; exists x; split; [exact Hx|apply He; exact Hin]]. }
    split; [|split].
    - intros c t. unfold sort_of. apply kb_sort_look. intro h.
      unfold col_theory, col_to_kb. cbn [kb_syms].
      unfold kb_syms_of, kb_obj_entries.
      refine (look_objf_same _ _ _ _ h).
      intro x. rewrite !in_flat_map. split; intros (e & He1 & Hx); exists e; split; [apply (proj1 (Hce _)); exact He1 | exact Hx | apply (proj2 (Hce _)); exact He1 | exact Hx].
    - reflexivity.
    - intro e. cbn [col_to_kb col_theory kb_eqs]. rewrite !in_map_iff. split;
        intros (x & Hx & Hin); exists x; split; [exact Hx|apply (proj1 (Hce _)); exact Hin | exact Hx | apply (proj2 (Hce _)); exact Hin].
  Qed.

  Lemma sat_presents_perm
    (P P' : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (Hsch : inst_sch P' = inst_sch P) (Hg : inst_gens P' = inst_gens P)
    (Hk : inst_sks P' = inst_sks P)
    (He : forall e, In e (inst_eqs P') <-> In e (inst_eqs P))
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P' T ->
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P T.
  Proof.
    intros Hs. destruct (inst_theory_same P P' Hsch Hg Hk He) as [Hso [Ht Hee]].
    assert (HPP : forall t u,
      pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P' t u <->
      pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P t u).
    { intros t u. unfold pres_provable. split; intro H.
      - exact (esp_provable_mono _ _ Hso Ht (fun e => proj1 (Hee e)) _ _ _ H).
      - exact (esp_provable_mono _ _ (fun c t => eq_sym (Hso c t)) (eq_sym Ht) (fun e => proj2 (Hee e)) _ _ _ H). }
    assert (HEN : forall en t,
      pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P' en t <->
      pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P en t).
    { intros en t. unfold pres_en_term. rewrite Hso. reflexivity. }
    destruct Hs as (h1 & h2 & h3 & h4 & h5 & h6).
    refine (conj h1 (conj _ (conj _ (conj _ (conj _ _))))).
    - intros x en r Hin. apply HEN. exact (h2 x en r Hin).
    - intros en t Ht'. destruct (h3 en t (proj2 (HEN _ _) Ht')) as (x & r & H1 & H2 & H3).
      exists x, r. split; [exact H1|split; [exact H2|apply HPP; exact H3]].
    - intros x y en en' r r' H1 H2 H3. exact (h4 x y en en' r r' H1 H2 (proj2 (HPP _ _) H3)).
    - intros x en e2 r k Hin Hte. destruct (h5 x en e2 r k Hin (proj2 (HEN _ _) Hte)) as (y & r' & H1 & H2 & H3).
      exists y, r'. split; [exact H1|split; [exact H2|apply HPP; exact H3]].
    - intros g en Hte. destruct (h6 g en (proj2 (HEN _ _) Hte)) as (x & r & H1 & H2 & H3).
      exists x, r. split; [exact H1|split; [exact H2|apply HPP; exact H3]].
  Qed.

End PermTheory.

Lemma eval_coeval_sat_presents_proof : eval_coeval_sat_presents.
Proof.
  unfold eval_coeval_sat_presents.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
    o d fuel order reduction require fast XJ XQ JS JT JA Q out Hd H2.
  set (GD := Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) in *.
  set (KD := Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec) in *.
  pose proof (coeval_tables_ok_iff_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q out) as Hok.
  pose proof (coeval_tables_schema_proof TE IM OK OV NM RT OX V Ty Sym En1 Fk1
    Att1 En2 Fk2 Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
    NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q out) as Hsc.
  cbv zeta in Hok, Hsc.
  pose proof (proj1 Hok H2) as (P & C & T & A & R & Hout & _ & HC & _ & Hsat & _).
  pose proof (Hsc H2) as HS.
  subst out. cbn in HS |- *.
  unfold coeval_collage, Spec.base_talg_simplify.ts_inst_in_order in HC.
  destruct (Spec.base_talg_simplify.ts_reorder order (inst_eqs P)) as [es|] eqn:Hre;
    [|discriminate HC].
  injection HC as <-.
  pose proof (ts_reorder_perm_proof _ _ _ _ Hre) as Hperm.
  rewrite <- HS in Hsat.
  set (P' := Build_inst_pres (inst_sch P) (inst_gens P) (inst_sks P) es) in *.
  unfold saturate in Hsat.
  destruct (sat_en_collage (inst_sch P) (Spec.sigma_tables.sigma_collage P')) as [Z|w] eqn:HZ;
    [|discriminate Hsat].
  destruct (d fuel Z) as [q|why] eqn:Hdq; [|discriminate Hsat].
  assert (Hpres : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD
            Obj_eq_dec En1_eq_dec P' T).
  { eapply (saturate_correct_sigma V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
            Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec d fuel P' Z q T HZ Hdq).
    - exact (Hd fuel Z q Hdq).
    - change (inst_sch P') with (inst_sch P). unfold saturate. rewrite HZ, Hdq. exact Hsat. }
  assert (Hiff : forall e, In e (inst_eqs P') <-> In e (inst_eqs P)).
  { intro e. cbn. split; intro H.
    - exact (Permutation_in e (Permutation_sym Hperm) H).
    - exact (Permutation_in e Hperm H). }
  exact (sat_presents_perm V Ty En1 Sym Fk1 Att1 _ _ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec GD KD Obj_eq_dec En1_eq_dec P P' eq_refl eq_refl eq_refl Hiff T Hpres).
Qed.

Print Assumptions eval_coeval_sat_presents_proof.
