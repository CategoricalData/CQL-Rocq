(* Helper file for sub-step sbc4_back_hom (piece sigma-by-chase): congruence facts for lit_provable in any theory.
     sort inversion   a sorted t_fk / t_att / t_sym has sorted arguments;
     path congruence  apply_path ks preserves lit_provable equality;
     subst1 congruence  T[v:= l] = T[v:= r] from l = r, when T[v:= l]
                      has a sort. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.sigma_pointwise.
From CqlCoq Require Proofs.dlt_h_ax_ent_core Spec.base_translate Spec.base_term_type Spec.lit_bridge Proofs.lit_bridge
  Proofs.lit_bridge_b3.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Cong.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation KT := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation SO := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation KS := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation LP := (lit_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation LS := (lit_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma lc_args_sorted syms c (ts : list tm) ss :
    Proofs.lit_bridge_b3.lb3_args V Ty En Sym Fk Att Gen Sk Obj
      Vd Tyd Symd Fkd Attd Gend Skd Objd End syms c ts ss = true ->
    Forall (fun u => exists s, KS syms c u = Some s) ts.
  Proof.
    revert ss. induction ts as [|u ts IH]; intros ss H; [constructor|].
    destruct ss as [|s ss]; cbn in H; [discriminate|].
    destruct (KS syms c u) as [s'|] eqn:E; [|discriminate].
    apply andb_true_iff in H as [_ H].
    constructor; [exists s'; exact E | exact (IH _ H)].
  Qed.

  Lemma lc_sym_inv (th : KT) lok c f (ts : list tm) s :
    LS th lok c (t_sym f ts) s -> Forall (fun u => exists s', LS th lok c u s') ts.
  Proof.
    intros [L [HL Hs]]. unfold sort_of in Hs.
    rewrite Proofs.lit_bridge_b3.lb3_KS_sym in Hs.
    destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|]; [|discriminate].
    destruct (Proofs.lit_bridge_b3.lb3_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      eqn:Ea; [|discriminate].
    apply lc_args_sorted in Ea.
    eapply Forall_impl; [|exact Ea].
    intros u [s' Hu]. exists s', L. split; [exact HL | exact Hu].
  Qed.

  Lemma lc_fk_inv (th : KT) lok c k (u : tm) s :
    LS th lok c (t_fk k u) s -> exists s', LS th lok c u s'.
  Proof.
    intros [L [HL Hs]]. unfold sort_of in Hs. cbn [kb_sort] in Hs.
    destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _) as [[[|s0 [|]] r]|]; try discriminate.
    destruct (KS _ c u) as [s1|] eqn:E; [|discriminate].
    exists s1, L. split; [exact HL | exact E].
  Qed.

  Lemma lc_att_inv (th : KT) lok c a (u : tm) s :
    LS th lok c (t_att a u) s -> exists s', LS th lok c u s'.
  Proof.
    intros [L [HL Hs]]. unfold sort_of in Hs. cbn [kb_sort] in Hs.
    destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _) as [[[|s0 [|]] r]|]; try discriminate.
    destruct (KS _ c u) as [s1|] eqn:E; [|discriminate].
    exists s1, L. split; [exact HL | exact E].
  Qed.

  Lemma lc_path_inv (th : KT) lok c (ks : list Fk) (u : tm) s :
    LS th lok c (Spec.base_translate.apply_path ks u) s -> exists s', LS th lok c u s'.
  Proof.
    revert u s. induction ks as [|k ks IH]; intros u s H; [exists s; exact H|].
    cbn in H. destruct (IH _ _ H) as [s1 H1].
    exact (lc_fk_inv th lok c k u s1 H1).
  Qed.

  Lemma lc_path_cong (th : KT) lok c (ks : list Fk) (u u' : tm) s :
    LP th lok c u u' ->
    LS th lok c (Spec.base_translate.apply_path ks u) s ->
    LP th lok c (Spec.base_translate.apply_path ks u)
                (Spec.base_translate.apply_path ks u').
  Proof.
    revert u u' s. induction ks as [|k ks IH]; intros u u' s H Hs; [exact H|].
    cbn in Hs |- *.
    destruct (lc_path_inv th lok c ks (t_fk k u) s Hs) as [s1 H1].
    apply (IH _ _ s); [|exact Hs].
    exact (Proofs.lit_bridge.lit_provable_cong_fk_proof _ _ _ _ _ _ _ _ _
      Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c k u u' s1 H H1).
  Qed.

  Lemma lc_subst1_cong (th : KT) lok c (v : V) (l r : tm) (T : tm) :
    ctx_declared th c ->
    LP th lok c l r ->
    forall s, LS th lok c (Spec.base_translate.term_subst1 Vd v l T) s ->
    LP th lok c (Spec.base_translate.term_subst1 Vd v l T)
                (Spec.base_translate.term_subst1 Vd v r T).
  Proof.
    intros Hd Hlr.
    induction T as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Hs; cbn in Hs |- *.
    - destruct (Vd v y) as [_|_]; [exact Hlr|].
      exact (Proofs.lit_bridge.lit_provable_refl_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c _ s Hd Hs).
    - apply (Proofs.lit_bridge.lit_provable_cong_sym_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c f _ _ s Hd); [|exact Hs].
      apply lc_sym_inv in Hs.
      clear s. induction IHa as [|u args Hu _ IHr]; cbn; [constructor|].
      inversion Hs as [|? ? [s1 Hs1] Hs']; subst.
      constructor; [exact (Hu s1 Hs1) | exact (IHr Hs')].
    - destruct (lc_att_inv th lok c a _ s Hs) as [s1 H1].
      exact (Proofs.lit_bridge.lit_provable_cong_att_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c a _ _ s (IH s1 H1) Hs).
    - destruct (lc_fk_inv th lok c k _ s Hs) as [s1 H1].
      exact (Proofs.lit_bridge.lit_provable_cong_fk_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c k _ _ s (IH s1 H1) Hs).
    - exact (Proofs.lit_bridge.lit_provable_refl_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c _ s Hd Hs).
    - exact (Proofs.lit_bridge.lit_provable_refl_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c _ s Hd Hs).
    - exact (Proofs.lit_bridge.lit_provable_refl_proof _ _ _ _ _ _ _ _ _
        Vd Tyd Symd Fkd Attd Gend Skd Objd End th lok c _ s Hd Hs).
  Qed.

  (* ---------------- substitution facts ---------------- *)

  Lemma lc_tm_subst_sym (sg : V -> tm) f (args : list tm) :
    tm_subst sg (t_sym f args) = t_sym f (map (tm_subst sg) args).
  Proof.
    induction args as [|a l IH].
    - reflexivity.
    - cbn [tm_subst map] in IH |- *. congruence.
  Qed.

  Lemma lc_closed syms (sg : V -> tm) (t : tm) :
    forall s, KS syms [] t = Some s -> tm_subst sg t = t.
  Proof.
    induction t as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Hs.
    - cbn in Hs. discriminate.
    - rewrite lc_tm_subst_sym. f_equal.
      rewrite Proofs.lit_bridge_b3.lb3_KS_sym in Hs.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|]; [|discriminate].
      destruct (Proofs.lit_bridge_b3.lb3_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
        eqn:Ea; [|discriminate].
      apply lc_args_sorted in Ea. clear Hs.
      induction IHa as [|a l Ha _ IHl]; [reflexivity|].
      inversion Ea as [|? ? [s1 Hs1] Ea']; subst.
      cbn. rewrite (Ha s1 Hs1), (IHl Ea'). reflexivity.
    - cbn in Hs |- *.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _) as [[[|s0 [|]] r]|]; try discriminate.
      destruct (KS syms [] u) as [s1|] eqn:E; [|discriminate].
      rewrite (IH s1 ltac:(first [exact E | reflexivity])). reflexivity.
    - cbn in Hs |- *.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _) as [[[|s0 [|]] r]|]; try discriminate.
      destruct (KS syms [] u) as [s1|] eqn:E; [|discriminate].
      rewrite (IH s1 ltac:(first [exact E | reflexivity])). reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma lc_subst_path (sg : V -> tm) (ks : list Fk) (p : tm) :
    tm_subst sg (Spec.base_translate.apply_path ks p)
    = Spec.base_translate.apply_path ks (tm_subst sg p).
  Proof.
    revert p. induction ks as [|k ks IH]; intro p; [reflexivity|].
    unfold Spec.base_translate.apply_path in *. cbn [fold_left].
    rewrite IH. reflexivity.
  Qed.

  Lemma lc_maps1 {K X : Type} (k k' : K) (x x' : X) :
    Spec.base_term_type.maps_to [(k, x)] k' x' -> k' = k.
  Proof.
    intros (l1 & l2 & H & _). destruct l1 as [|q l1].
    - injection H as -> _. reflexivity.
    - destruct l1; discriminate.
  Qed.

  Lemma lc_maps0 {K X : Type} (k : K) (x : X) :
    Spec.base_term_type.maps_to [] k x -> False.
  Proof. intros (l1 & l2 & H & _). destruct l1; discriminate. Qed.

  Lemma lc_subst_subst1 {Cls : Type} (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Empty_set Empty_set Cls)
      (v : V) (e : En) (sg : V -> tm) (p : tm)
      (T : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
    forall s, Spec.base_term_type.has_sort obj_test D [] [(v, e)] T s ->
    tm_subst sg (Spec.base_translate.term_subst1 Vd v p (Spec.base_translate.sch_term_lift T))
    = Spec.base_translate.term_subst1 Vd v (tm_subst sg p)
        (Spec.base_translate.sch_term_lift T).
  Proof.
    induction T as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s Hs.
    - inversion Hs as [y' ty Hm| y' en Hm| | | | | |]; subst.
      + destruct (lc_maps0 _ _ Hm).
      + apply lc_maps1 in Hm. subst y. cbn.
        destruct (Vd v v) as [_|n]; [reflexivity|destruct (n eq_refl)].
    - inversion Hs as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
      rewrite lc_tm_subst_sym. f_equal.
      rewrite !map_map.
      clear Hs Hm Hd. revert dom HF.
      induction IHa as [|a l Ha _ IHl]; intros dom HF; [reflexivity|].
      inversion HF as [|? d ? dom' Had HF']; subst.
      cbn. rewrite (Ha _ Had), (IHl dom' HF'). reflexivity.
    - inversion Hs; subst. cbn. f_equal. eapply IH; eassumption.
    - inversion Hs; subst. cbn. f_equal. eapply IH; eassumption.
    - destruct g.
    - destruct sk0.
    - reflexivity.
  Qed.

  (* ---------------- kb_sort inversions ---------------- *)

  Local Abbreviation SLk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma lc_look_in h syms e : SLk h syms = Some e -> In (h, e) syms.
  Proof.
    induction syms as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct (head_eqb _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h') eqn:E.
    - intro H. injection H as <-. left.
      rewrite (Proofs.dlt_h_ax_ent_core.head_eqb_true _ _ _ _ _ _ _ _ _ E).
      reflexivity.
    - intro H. right. exact (IH H).
  Qed.

  Lemma lc_KS_gen syms c g s : KS syms c (t_gen g) = Some s ->
    In (h_gen g, ([], s)) syms.
  Proof.
    cbn [kb_sort]. destruct (SLk (h_gen g) syms) as [[[|] r]|] eqn:E; try discriminate.
    intro H. injection H as <-. exact (lc_look_in _ _ _ E).
  Qed.

  Lemma lc_KS_sk syms c k s : KS syms c (t_sk k) = Some s ->
    In (h_sk k, ([], s)) syms.
  Proof.
    cbn [kb_sort]. destruct (SLk (h_sk k) syms) as [[[|] r]|] eqn:E; try discriminate.
    intro H. injection H as <-. exact (lc_look_in _ _ _ E).
  Qed.

  Lemma lc_KS_att syms c a (u : tm) s : KS syms c (t_att a u) = Some s ->
    exists s1, KS syms c u = Some s1.
  Proof.
    cbn [kb_sort].
    destruct (SLk (h_att a) syms) as [[[|s0 [|]] r]|]; try discriminate.
    destruct (KS syms c u) as [s1|]; [|discriminate]. intros _. exists s1. reflexivity.
  Qed.

  Lemma lc_KS_fk syms c k (u : tm) s : KS syms c (t_fk k u) = Some s ->
    exists s1, KS syms c u = Some s1.
  Proof.
    cbn [kb_sort].
    destruct (SLk (h_fk k) syms) as [[[|s0 [|]] r]|]; try discriminate.
    destruct (KS syms c u) as [s1|]; [|discriminate]. intros _. exists s1. reflexivity.
  Qed.

  Lemma lc_KS_sym syms c f (ts : list tm) s : KS syms c (t_sym f ts) = Some s ->
    Forall (fun u => exists s1, KS syms c u = Some s1) ts.
  Proof.
    rewrite Proofs.lit_bridge_b3.lb3_KS_sym.
    destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[ss r]|]; [|discriminate].
    destruct (Proofs.lit_bridge_b3.lb3_args _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      eqn:Ea; [|discriminate].
    intros _. exact (lc_args_sorted _ _ _ _ Ea).
  Qed.

End Cong.
