(* Helper file for piece lit-bridge, parts B2 and B2'.

   All five are proved.
   - lit_bridge_lit_ok_iff_proof: lit_bridge_lit_ok_iff (unconditional).
   - lit_bridge_col_eq_proof_from:
       lit_bridge_declare_provable -> lit_bridge_col_eq.
   - lit_bridge_col_eq_iff_proof_from:
       lit_bridge_declare_provable -> lit_bridge_col_eq_iff.
   - lit_bridge_pu_eq_proof_from:
       lit_bridge_declare_provable -> lit_bridge_dec_collage_provable
       -> lit_bridge_pu_eq.
   - lit_bridge_pu_sort_proof_from:
       lit_bridge_dec_collage_sort -> lit_bridge_pu_sort.
   Helpers: lb_sort_mono (sort restriction, via ks_ext of
   Proofs/base_inst_model_sound_part1.v), lb_wl_mono_prov, lb_lit_ok_acc.
   The sch_collage / col_sig check is definitional (conversion). No other
   hypotheses.

   Statements: Spec/lit_bridge.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.lit_bridge Spec.base_term Spec.base_term_type
  Spec.base_sig Spec.base_typeside Spec.base_schema Spec.base_schema_check
  Spec.sigma_pointwise Spec.pi_universal Spec.base_collage
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_decide_free
  Spec.base_saturate_correct Spec.base_instance Spec.pi_inst
  Spec.map_respects_lits Spec.declare_monotone.
From CqlCoq Require Import Proofs.base_inst_model_sound_part1.
From CqlCoq Require Proofs.declare_monotone.

Set Warnings "-register-all".

(* mem_dec finds every member of the list. *)
Lemma lb_mem_dec_of_in (X : Type) (dec : forall x y : X, {x = y} + {x <> y})
    (x : X) (l : list X) :
  In x l -> Spec.base_term_type.mem_dec dec x l = true.
Proof.
  induction l as [|y l IH]; simpl; intro H.
  - contradiction.
  - destruct H as [H | H].
    + subst y. destruct (dec x x) as [_ | n]; [reflexivity | contradiction n; reflexivity].
    + destruct (dec x y) as [_ | _]; [reflexivity | apply IH; exact H].
Qed.

(* mem_dec true gives membership. *)
Lemma lb_in_of_mem_dec (X : Type) (dec : forall x y : X, {x = y} + {x <> y})
    (x : X) (l : list X) :
  Spec.base_term_type.mem_dec dec x l = true -> In x l.
Proof.
  induction l as [|y l IH]; simpl; intro H.
  - discriminate H.
  - destruct (dec x y) as [e | ne].
    + left. symmetry. exact e.
    + right. apply IH. exact H.
Qed.

(* The first entry of l for k gives maps_to. *)
Lemma lb_maps_to_of_assoc (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  Spec.base_term_type.assoc_lookup dec k l = Some v ->
  Spec.base_term_type.maps_to l k v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H.
  - discriminate H.
  - destruct (dec k k') as [e | ne].
    + injection H as <-. subst k'.
      exists [], l. split; [reflexivity|].
      intros w [].
    + destruct (IH H) as (l1 & l2 & E & Hn).
      exists ((k', v') :: l1), l2. split.
      * rewrite E. reflexivity.
      * intros w [Hin | Hin].
        -- injection Hin as Hk _. exact (ne (eq_sym Hk)).
        -- exact (Hn w Hin).
Qed.

(* A maps_to entry is the first entry for its key. *)
Lemma lb_assoc_of_maps_to (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  Spec.base_term_type.maps_to l k v ->
  Spec.base_term_type.assoc_lookup dec k l = Some v.
Proof.
  intros (l1 & l2 & E & Hn). subst l.
  induction l1 as [|[k' v'] l1 IH]; simpl.
  - destruct (dec k k) as [_ | n]; [reflexivity | contradiction n; reflexivity].
  - destruct (dec k k') as [e | ne].
    + exfalso. apply (Hn v'). left. rewrite e. reflexivity.
    + apply IH. intros w Hin. apply (Hn w). right. exact Hin.
Qed.

Lemma lit_bridge_lit_ok_iff_proof : Spec.lit_bridge.lit_bridge_lit_ok_iff.
Proof.
  unfold Spec.lit_bridge.lit_bridge_lit_ok_iff.
  intros V Ty En Sym Fk Att Obj Cls java_tys obj_test Ty_eq_dec S p.
  unfold Spec.sigma_pointwise.lit_ok, Spec.lit_bridge.lb_accepted,
    Spec.pi_universal.pu_obj_accepted.
  destruct p as [o ty]; simpl.
  split.
  - intro H.
    inversion H; subst; try discriminate.
    match goal with
    | Hmt : Spec.base_term_type.maps_to _ _ _ |- _ => rename Hmt into Hmt'
    end.
    match goal with
    | Hd : Spec.base_term_type.sort_declared _ _ |- _ => rename Hd into Hdecl
    end.
    match goal with
    | Hv : obj_test _ _ = _ |- _ => rename Hv into Hobj
    end.
    apply Bool.andb_true_iff. split.
    + apply lb_mem_dec_of_in. exact Hdecl.
    + assert (Hl : Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys = Some c)
        by exact (lb_assoc_of_maps_to _ _ Ty_eq_dec _ _ _ Hmt').
      rewrite Hl.
      rewrite Hobj. reflexivity.
  - intro H.
    apply Bool.andb_true_iff in H as [Hmem Hmatch].
    destruct (Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys) as [c|] eqn:Hl;
      [| discriminate Hmatch].
    destruct (obj_test c o) eqn:Hv; try discriminate Hmatch.
    eapply Spec.base_term_type.hs_obj.
    + exact (lb_maps_to_of_assoc _ _ Ty_eq_dec _ _ _ Hl).
    + exact Hv.
    + exact (lb_in_of_mem_dec _ Ty_eq_dec _ _ Hmem).
Qed.


(* ------------------------------------------------------------------ *)
(* Sort restriction: a term's sort reads only its own external values. *)
(* ------------------------------------------------------------------ *)

Section Restrict.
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

  Local Abbreviation SL := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Local Definition lent (L : list (Obj * Ty)) :
      list (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))) :=
    map (fun p : Obj * Ty =>
            (Spec.base_term.h_obj Ty Sym Fk Att Gen Sk Obj (fst p) (snd p),
             (@nil (Ty + En), @inl Ty En (snd p)))) L.

  Lemma lb_sl_app h S R :
    SL h (S ++ R) = match SL h S with Some e => Some e | None => SL h R end.
  Proof.
    induction S as [|[h' e'] S IH]; cbn.
    - reflexivity.
    - destruct (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h');
        [reflexivity | exact IH].
  Qed.

  Lemma lb_sl_lent_some h L e :
    SL h (lent L) = Some e ->
    exists o ty, h = Spec.base_term.h_obj Ty Sym Fk Att Gen Sk Obj o ty /\ In (o, ty) L /\ e = ([], inl ty).
  Proof.
    induction L as [|[o ty] L IH]; cbn; intro H.
    - discriminate H.
    - destruct (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h
        (Spec.base_term.h_obj Ty Sym Fk Att Gen Sk Obj o ty)) eqn:E.
      + injection H as <-.
        destruct h; try discriminate E.
        cbn in E.
        destruct (Ty_eq_dec ty0 ty) as [e1|]; [|discriminate E].
        destruct (Obj_eq_dec o0 o) as [e2|]; [|discriminate E].
        subst. exists o, ty. split; [reflexivity|]. split; [left; reflexivity|reflexivity].
      + destruct (IH H) as (o' & ty' & E1 & E2 & E3).
        exists o', ty'. split; [exact E1|]. split; [right; exact E2|exact E3].
  Qed.

  Lemma lb_sl_lent_in o ty L :
    In (o, ty) L -> SL (Spec.base_term.h_obj Ty Sym Fk Att Gen Sk Obj o ty) (lent L) = Some ([], inl ty).
  Proof.
    induction L as [|[o1 ty1] L IH]; cbn; intro H.
    - contradiction.
    - destruct (Ty_eq_dec ty ty1) as [e1|n1]; destruct (Obj_eq_dec o o1) as [e2|n2];
        cbn; try (subst; reflexivity);
        (apply IH; destruct H as [H|H]; [|exact H];
         injection H as <- <-; exfalso; first [exact (n1 eq_refl) | exact (n2 eq_refl)]).
  Qed.

  Lemma lb_sort_mono
      (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
      (L L2 : list (Obj * Ty))
      (c : Spec.base_decide.dp_ctx V Ty En)
      (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En) :
    (forall p, In p (Spec.base_collage.term_objs u) -> In p L -> In p L2) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits th L) c u = Some s ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits th L2) c u = Some s.
  Proof.
    intros Hq. unfold Spec.base_decide_sound.sort_of.
    refine (ks_ext V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L))
      (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L2))
      (fun p => In p L -> In p L2) _ _ u Hq c s).
    - intros h Hn e H.
      change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L))
        with (Spec.base_decide_free.kb_syms th ++ lent L) in H.
      change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L2))
        with (Spec.base_decide_free.kb_syms th ++ lent L2).
      rewrite lb_sl_app in H |- *.
      destruct (SL h (Spec.base_decide_free.kb_syms th)) as [e0|]; [exact H|].
      exfalso. apply lb_sl_lent_some in H as (o & ty & E & _).
      exact (Hn o ty E).
    - intros o ty Hq2 e H.
      change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L))
        with (Spec.base_decide_free.kb_syms th ++ lent L) in H.
      change (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L2))
        with (Spec.base_decide_free.kb_syms th ++ lent L2).
      rewrite lb_sl_app in H |- *.
      destruct (SL _ (Spec.base_decide_free.kb_syms th)) as [e0|]; [exact H|].
      apply lb_sl_lent_some in H as (o' & ty' & E & Hin & E3).
      injection E as <- <-. subst e.
      rewrite (lb_sl_lent_in o ty L2 (Hq2 Hin)). reflexivity.
  Qed.

End Restrict.

(* ------------------------------------------------------------------ *)
(* with_lits is monotone in the declared list (through B1).            *)
(* ------------------------------------------------------------------ *)

Lemma lb_wl_mono_prov (Hdp : Spec.lit_bridge.lit_bridge_declare_provable)
    (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (Endd : forall x y : En, {x = y} + {x <> y})
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (L1 L2 : list (Obj * Ty)) c u v :
  incl L1 L2 ->
  Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L1) c u v ->
  Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L2) c u v.
Proof.
  intros Hi H.
  apply (proj1 (Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C L2 c u v)).
  apply (Proofs.declare_monotone.declare_monotone_provable_proof V Ty En Sym Fk Att Gen Sk Obj
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C L1 L2 c u v Hi).
  apply (proj2 (Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C L1 c u v)).
  exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* B2'.                                                                *)
(* ------------------------------------------------------------------ *)

Lemma lit_bridge_col_eq_proof_from :
  Spec.lit_bridge.lit_bridge_declare_provable ->
  Spec.lit_bridge.lit_bridge_col_eq.
Proof.
  intros Hdp.
  unfold Spec.lit_bridge.lit_bridge_col_eq.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C c u v H.
  unfold Spec.map_respects_lits.col_eq_lits, Spec.map_respects_lits.col_th_lits in H.
  exists (Spec.pi_universal.pu_term_values java_tys obj_test Tyd
            (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig C)) [u; v]).
  split.
  - apply Forall_forall. intros p Hp.
    apply filter_In in Hp as [_ Hp]. exact Hp.
  - apply (proj1 (Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C _ c u v)).
    exact H.
Qed.

Lemma lit_bridge_col_eq_iff_proof_from :
  Spec.lit_bridge.lit_bridge_declare_provable ->
  Spec.lit_bridge.lit_bridge_col_eq_iff.
Proof.
  intros Hdp.
  unfold Spec.lit_bridge.lit_bridge_col_eq_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C c u v. split.
  - intros (L & HF & Hp).
    exists L. split; [exact HF|].
    unfold Spec.map_respects_lits.col_eq_lits, Spec.map_respects_lits.col_th_lits.
    rewrite (Proofs.declare_monotone.declare_monotone_app_proof V Ty En Sym Fk Att Gen Sk Obj C L).
    apply (proj2 (Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C _ c u v)).
    eapply (lb_wl_mono_prov Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C L).
    + apply incl_appl. apply incl_refl.
    + exact Hp.
  - intros (L & HF & Hp).
    unfold Spec.map_respects_lits.col_eq_lits, Spec.map_respects_lits.col_th_lits in Hp.
    rewrite (Proofs.declare_monotone.declare_monotone_app_proof V Ty En Sym Fk Att Gen Sk Obj C L) in Hp.
    eexists. split.
    + apply Forall_app. split; [exact HF|].
      apply Forall_forall. intros p Hq.
      apply filter_In in Hq as [_ Hq]. exact Hq.
    + apply (proj1 (Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd C _ c u v)).
      exact Hp.
Qed.

(* ------------------------------------------------------------------ *)
(* B2: pu_eq, pu_sort.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma lb_lit_ok_acc {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) p :
  Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch P) p <->
  Spec.pi_universal.pu_obj_accepted java_tys obj_test Tyd
    (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) p = true.
Proof.
  exact (lit_bridge_lit_ok_iff_proof V Ty En Sym Fk Att Obj Cls java_tys obj_test Tyd
           (Spec.base_instance.inst_sch P) p).
Qed.

Lemma lit_bridge_pu_eq_proof_from :
  Spec.lit_bridge.lit_bridge_declare_provable ->
  Spec.lit_bridge.lit_bridge_dec_collage_provable ->
  Spec.lit_bridge.lit_bridge_pu_eq.
Proof.
  intros Hdp Hdcp.
  unfold Spec.lit_bridge.lit_bridge_pu_eq.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P u v. split.
  - intros (L & HF & Hp).
    exists L. split; [exact HF|].
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
    apply (proj2 (Hdcp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P _ [] u v)).
    eapply (lb_wl_mono_prov Hdp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
      (Spec.base_collage.inst_collage P) L).
    + apply incl_appl. apply incl_refl.
    + exact Hp.
  - intros (js & HF & Hp).
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Hp.
    eexists. split.
    + apply Forall_app. split; [exact HF|].
      apply Forall_forall. intros p Hq.
      apply filter_In in Hq as [_ Hq]. apply lb_lit_ok_acc with (Tyd := Tyd). exact Hq.
    + apply (proj1 (Hdcp V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P _ [] u v)).
      exact Hp.
Qed.

Lemma lit_bridge_pu_sort_proof_from :
  Spec.lit_bridge.lit_bridge_dec_collage_sort ->
  Spec.lit_bridge.lit_bridge_pu_sort.
Proof.
  intros Hdcs.
  unfold Spec.lit_bridge.lit_bridge_pu_sort.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js u s Hjs.
  pose proof (Hdcs V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P
    (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Tyd
       (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) [u])
    [] u) as E.
  split.
  - intros (L & HL & Hs).
    unfold Spec.pi_universal.pu_sort_with, Spec.pi_universal.pu_th_with.
    refine (eq_trans E _).
    refine (lb_sort_mono V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
      _ L _ [] u s _ Hs).
    intros p Hu Hl. apply in_or_app. right.
    apply filter_In. split.
    + cbn. rewrite app_nil_r. exact Hu.
    + apply lb_lit_ok_acc with (Tyd := Tyd). eapply Forall_forall; [exact HL|exact Hl].
  - intro H.
    exists (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Tyd
       (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) [u]).
    split.
    + apply Forall_app. split; [exact Hjs|].
      apply Forall_forall. intros p Hq.
      apply filter_In in Hq as [_ Hq]. apply lb_lit_ok_acc with (Tyd := Tyd). exact Hq.
    + exact (eq_trans (eq_sym E) H).
Qed.
