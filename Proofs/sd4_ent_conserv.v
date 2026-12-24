(* Piece ent-conserv-lits, claim A: entity conservativity of
   provable equality when external values are declared.
   An entity-sorted equation provable over inst_collage P with values
   declared (with_vals, pi_dec_collage, pu_th_with) is provable over
   inst_collage P itself, in the same context.
     ec_ent_conserv_ctx   conclusion in ent_ctx c (entity variables only),
                          for any collage whose equations are ec_ent_ok;
     ec_inst_ok           inst_collage P is ec_ent_ok;
     ec_F1, ec_F1_ent, ec_F2, ec_F2_pu   the claims, as closed Props.
   Proof-internal row: there is no spec; the claims are stated
   here as Definitions and proved as <name>_proof. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema
  Spec.base_collage Spec.base_decide Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_instance
  Spec.sigma_types_iff Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Proofs.base_term Proofs.base_decide_sound
  Proofs.map_trans_respects_tables Proofs.declare_monotone
  Proofs.sd_nat_gap_dt_finishes Proofs.sd_univ_lits_entity.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section EC.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context (Vd   : forall x y : V,   {x = y} + {x <> y}).
  Context (Tyd  : forall x y : Ty,  {x = y} + {x <> y}).
  Context (Symd : forall x y : Sym, {x = y} + {x <> y}).
  Context (Fkd  : forall x y : Fk,  {x = y} + {x <> y}).
  Context (Attd : forall x y : Att, {x = y} + {x <> y}).
  Context (Gend : forall x y : Gen, {x = y} + {x <> y}).
  Context (Skd  : forall x y : Sk,  {x = y} + {x <> y}).
  Context (Objd : forall x y : Obj, {x = y} + {x <> y}).
  Context (End  : forall x y : En,  {x = y} + {x <> y}).

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation SO := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation lookup := (ctx_lookup V Ty En Vd).
  Local Abbreviation KS C := (ksort (kb_syms (col_to_kb C))).

  (* ---------------------------------------------------------------- *)
  (* Contexts restricted to their entity variables.                    *)
  (* ---------------------------------------------------------------- *)

  Definition ec_keep (c : ctx) (x : V) : bool :=
    match lookup x c with Some (inr _) => true | _ => false end.

  Definition ent_ctx (c : ctx) : ctx :=
    filter (fun p : V * srt => ec_keep c (fst p)) c.

  Lemma ec_lookup_filter (f : V -> bool) (c : ctx) (x : V) :
    lookup x (filter (fun p : V * srt => f (fst p)) c)
    = if f x then lookup x c else None.
  Proof.
    induction c as [|[y s] c IH]; cbn [filter fst].
    - destruct (f x); reflexivity.
    - destruct (f y) eqn:Fy; cbn [ctx_lookup];
        destruct (Vd x y) as [->|Hn].
      + rewrite Fy. reflexivity.
      + exact IH.
      + rewrite IH, Fy. reflexivity.
      + exact IH.
  Qed.

  Lemma ec_ent_lookup (c : ctx) (x : V) :
    lookup x (ent_ctx c)
    = match lookup x c with Some (inr e) => Some (inr e) | _ => None end.
  Proof.
    unfold ent_ctx. rewrite ec_lookup_filter. unfold ec_keep.
    destruct (lookup x c) as [[a|e]|]; reflexivity.
  Qed.

  Lemma ec_lookup_in (c : ctx) (x : V) (s : srt) :
    lookup x c = Some s -> In (x, s) c.
  Proof.
    induction c as [|[y s'] c IH]; cbn [ctx_lookup]; [discriminate|].
    destruct (Vd x y) as [->|Hn].
    - intro E. injection E as <-. left. reflexivity.
    - intro E. right. exact (IH E).
  Qed.

  Lemma ec_declared (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) (c : ctx) :
    ctx_declared th c -> ctx_declared th (ent_ctx c).
  Proof.
    intros H x s Hin. unfold ent_ctx in Hin. apply filter_In in Hin.
    exact (H x s (proj1 Hin)).
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Identity substitution.                                            *)
  (* ---------------------------------------------------------------- *)

  Lemma ec_tsub_sym (sigma : V -> tm) f args :
    tm_subst sigma (t_sym f args) = t_sym f (map (tm_subst sigma) args).
  Proof.
    induction args as [|u args IH]; [reflexivity|]. cbn in *. congruence.
  Qed.

  Lemma ec_subst_id (t : tm) : tm_subst (fun x => t_var x) t = t.
  Proof.
    revert t.
    apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
             (fun t => tm_subst (fun x => t_var x) t = t)).
    - intro x. reflexivity.
    - intros f args HF. rewrite ec_tsub_sym. f_equal.
      induction HF as [|u l Hu _ IH]; [reflexivity|].
      cbn [map]. rewrite Hu, IH. reflexivity.
    - intros a u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. rewrite IH. reflexivity.
    - intro g. reflexivity.
    - intro s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Shapes: which terms of a collage's theory can be entity-sorted.   *)
  (* ---------------------------------------------------------------- *)

  Lemma ec_ns_sym (C : col) c f args e :
    KS C c (t_sym f args) <> Some (inr e).
  Proof.
    intro H.
    destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
      as [ss [Hl _]].
    apply Proofs.map_trans_respects_tables.lk_in in Hl.
    destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sym_shape C f ss (inr e) Hl)
      as [d [c0 [_ E]]].
    discriminate E.
  Qed.

  Lemma ec_ns_att (C : col) c a u e :
    KS C c (t_att a u) <> Some (inr e).
  Proof.
    intro H.
    destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
      as [s0 [Hl _]].
    apply Proofs.map_trans_respects_tables.lk_in in Hl.
    destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_att_shape C a [s0] (inr e) Hl)
      as [e0 [ty0 [_ [E _]]]].
    discriminate E.
  Qed.

  Lemma ec_ns_sk (C : col) c s e :
    KS C c (t_sk s) <> Some (inr e).
  Proof.
    intro H. cbn [kb_sort] in H.
    destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (kb_syms (col_to_kb C)))
      as [[[|s1 ss] r]|] eqn:E; try discriminate H.
    injection H as ->.
    apply Proofs.map_trans_respects_tables.lk_in in E.
    destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sk_shape C s _ _ E)
      as [ty0 [E2 _]].
    discriminate E2.
  Qed.

  Lemma ec_ns_obj (C : col) c o ty e :
    KS C c (t_obj o ty) <> Some (inr e).
  Proof.
    intro H.
    apply Proofs.map_trans_respects_tables.ksort_obj_inv in H.
    apply Proofs.map_trans_respects_tables.lk_obj_out in H.
    destruct H as [E _]. discriminate E.
  Qed.

  (* The argument of an entity-sorted foreign key is entity-sorted. *)
  Lemma ec_fk_inv (C : col) c k u e :
    KS C c (t_fk k u) = Some (inr e) ->
    exists e0,
      sym_lookup _ _ _ _ _ _ _ _ Tyd Symd Fkd Attd Gend Skd Objd
        (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms (col_to_kb C))
      = Some ([inr e0], inr e)
      /\ KS C c u = Some (inr e0).
  Proof.
    intro H.
    destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
      as [s0 [Hl Hu]].
    assert (Hl' := Hl).
    apply Proofs.map_trans_respects_tables.lk_in in Hl'.
    assert (Hs0 : exists e', s0 = inr e').
    { cbn [col_to_kb kb_syms] in Hl'. unfold kb_syms_of in Hl'.
      rewrite !in_app_iff in Hl'.
      unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
        kb_gen_entries, kb_sk_entries in Hl'.
      destruct Hl' as [Q|[Q|[Q|[Q|[Q|Q]]]]];
        apply in_map_iff in Q; destruct Q as [p [Heq _]];
        inversion Heq; subst; eexists; reflexivity. }
    destruct Hs0 as [e0 ->]. exists e0. split; assumption.
  Qed.

  (* An entity-sorted term keeps its sort in the entity part of the
     context. *)
  Lemma ec_ent_restrict (C : col) c (t : tm) e :
    KS C c t = Some (inr e) -> KS C (ent_ctx c) t = Some (inr e).
  Proof.
    revert e. induction t as [x|f args|a u IHu|k u IHu|g|s|o ty]; intros e H.
    - cbn [kb_sort] in *. rewrite ec_ent_lookup, H. reflexivity.
    - exfalso. exact (ec_ns_sym C c f args e H).
    - exfalso. exact (ec_ns_att C c a u e H).
    - destruct (ec_fk_inv C c k u e H) as [e0 [Hl Hu]].
      apply (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ (inr e0)).
      + exact Hl.
      + exact (IHu e0 Hu).
    - cbn [kb_sort] in *. exact H.
    - exfalso. exact (ec_ns_sk C c s e H).
    - exfalso. exact (ec_ns_obj C c o ty e H).
  Qed.

  (* A lifted typeside term in a typeside context is never entity-sorted. *)
  Lemma ec_ts_ctx_lookup (c0 : ts_ctx V Ty) x e :
    lookup x (ts_ctx_to_col (En := En) c0) <> Some (inr e).
  Proof.
    induction c0 as [|[y ty] c0 IH]; cbn [ts_ctx_to_col map ctx_lookup fst snd];
      [discriminate|].
    destruct (Vd x y); [discriminate | exact IH].
  Qed.

  Lemma ec_ts_lhs (C : col) (c0 : ts_ctx V Ty) (t0 : ts_term V Ty Sym Obj) e :
    KS C (ts_ctx_to_col c0) (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen)
                               (Sk := Sk) t0) <> Some (inr e).
  Proof.
    destruct t0 as [y|f args|a u|k u|g|s|o ty].
    - cbn [col_ts_lift kb_sort]. apply ec_ts_ctx_lookup.
    - cbn [col_ts_lift]. apply ec_ns_sym.
    - destruct a.
    - destruct k.
    - destruct g.
    - destruct s.
    - cbn [col_ts_lift]. apply ec_ns_obj.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The shape of the equations the induction needs.                   *)
  (* ---------------------------------------------------------------- *)

  (* Every equation either has an entity-only context, or a left side
     that is never entity-sorted in its context. *)
  Definition ec_ent_ok (C : col) : Prop :=
    forall e, In e (col_eqs C) ->
      (forall x s, In (x, s) (ceq_ctx e) -> exists en, s = inr en)
      \/ (forall en, KS C (ceq_ctx e) (ceq_lhs e) <> Some (inr en)).

  Lemma ec_inst_ok (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    ec_ent_ok (inst_collage P).
  Proof.
    intros e He. cbn [inst_collage col_eqs sch_collage] in He.
    rewrite !in_app_iff in He.
    destruct He as [[He|He]|He]; apply in_map_iff in He;
      destruct He as [q [<- _]].
    - left. cbn [sch_eq_to_col ceq_ctx]. intros x s [E|[]].
      injection E as _ <-. eexists; reflexivity.
    - right. intro en. cbn [ts_eq_to_col ceq_ctx ceq_lhs]. apply ec_ts_lhs.
    - left. cbn [inst_eq_to_col ceq_ctx]. intros x s [].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The main induction.                                               *)
  (* ---------------------------------------------------------------- *)

  Lemma ec_ws (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) c t t' :
    PV th c t t' ->
    ctx_declared th c /\ exists s, SO th c t = Some s /\ SO th c t' = Some s.
  Proof.
    intro H.
    exact (Proofs.base_decide_sound.provable_well_sorted_proof
             V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
             th c t t' H).
  Qed.

  Lemma ec_ent_sort (C : col) l c t e :
    SO (col_to_kb (with_vals C l)) c t = Some (inr e) ->
    SO (col_to_kb C) (ent_ctx c) t = Some (inr e).
  Proof.
    unfold sort_of. intro H. apply ec_ent_restrict.
    exact (Proofs.sd_univ_lits_entity.sdule_ent_sort
             Vd Tyd Symd Fkd Attd Gend Skd Objd End C l c t e H).
  Qed.

  Lemma ec_ent_conserv_ctx (C : col) (l : list (Obj * Ty)) :
    ec_ent_ok C ->
    forall c t t',
      PV (col_to_kb (with_vals C l)) c t t' ->
      forall en, SO (col_to_kb (with_vals C l)) c t = Some (inr en) ->
      PV (col_to_kb C) (ent_ctx c) t t'.
  Proof.
    intros Hok c t t' H.
    induction H as [c t s Hd Hs | c t t' Hp IH | c t t' t'' Hp1 IH1 Hp2 IH2
                   | c lh rh s Hin Hd H1 H2 | c f ts us s Hd _ H1 H2
                   | c a u u' s _ _ H1 H2 | c k u u' s Hp IH H1 H2
                   | gamma theta t t' sigma Hp IH Hd Hm];
      intros en He.
    - (* refl *)
      apply pv_refl with (s := inr en).
      + exact (ec_declared _ c Hd).
      + exact (ec_ent_sort C l c t en He).
    - (* symm *)
      destruct (ec_ws _ _ _ _ Hp) as [_ [s [Es Es']]].
      rewrite He in Es'. injection Es' as <-.
      apply pv_symm. exact (IH en Es).
    - (* trans *)
      destruct (ec_ws _ _ _ _ Hp1) as [_ [s [Es Es']]].
      rewrite He in Es. injection Es as <-.
      eapply pv_trans; [exact (IH1 en He) | exact (IH2 en Es')].
    - (* axiom *)
      rewrite He in H1. injection H1 as <-.
      cbn [col_to_kb kb_eqs with_vals col_eqs] in Hin.
      rewrite map_app, in_app_iff in Hin.
      destruct Hin as [Hin|Hin].
      + apply in_map_iff in Hin. destruct Hin as [e [Heq HeC]].
        destruct (Hok e HeC) as [Hent|Hnot].
        * destruct e as [c0 l0 r0]. cbn [col_eq_to_kb] in Heq.
          injection Heq as -> -> ->. cbn [ceq_ctx] in Hent.
          assert (Hax : PV (col_to_kb C) c lh rh).
          { apply pv_ax with (s := inr en).
            - cbn [col_to_kb kb_eqs]. apply in_map_iff.
              exists (Build_col_eq c lh rh). split; [reflexivity | exact HeC].
            - exact Hd.
            - unfold sort_of in *.
              exact (Proofs.sd_univ_lits_entity.sdule_ent_sort
                       Vd Tyd Symd Fkd Attd Gend Skd Objd End C l c lh en He).
            - unfold sort_of in *.
              exact (Proofs.sd_univ_lits_entity.sdule_ent_sort
                       Vd Tyd Symd Fkd Attd Gend Skd Objd End C l c rh en H2). }
          rewrite <- (ec_subst_id lh), <- (ec_subst_id rh).
          apply pv_subst with (theta := c).
          -- exact Hax.
          -- exact (ec_declared _ c Hd).
          -- intros x s0 Hx. unfold sort_of in *. cbn [kb_sort] in *.
             rewrite ec_ent_lookup, Hx.
             destruct (Hent x s0 (ec_lookup_in c x s0 Hx)) as [e1 ->].
             reflexivity.
        * exfalso. apply (Hnot en).
          destruct e as [c0 l0 r0]. cbn [col_eq_to_kb] in Heq.
          injection Heq as -> -> ->. cbn [ceq_ctx ceq_lhs].
          unfold sort_of in He.
          exact (Proofs.sd_univ_lits_entity.sdule_ent_sort
                   Vd Tyd Symd Fkd Attd Gend Skd Objd End C l c lh en He).
      + exfalso. rewrite map_map in Hin. apply in_map_iff in Hin.
        destruct Hin as [p [Heq _]]. destruct p as [o ty].
        cbn [val_eq col_eq_to_kb ceq_ctx ceq_lhs ceq_rhs fst snd] in Heq.
        injection Heq as <- <- <-.
        exact (ec_ns_obj (with_vals C l) [] o ty en He).
    - (* function symbol *)
      exfalso. exact (ec_ns_sym (with_vals C l) c f ts en He).
    - (* attribute *)
      exfalso. exact (ec_ns_att (with_vals C l) c a u en He).
    - (* foreign key *)
      rewrite He in H1. injection H1 as <-.
      unfold sort_of in He.
      destruct (ec_fk_inv (with_vals C l) c k u en He) as [e0 [_ Hu]].
      apply pv_fk with (s := inr en).
      + exact (IH e0 Hu).
      + exact (ec_ent_sort C l c (t_fk k u) en He).
      + exact (ec_ent_sort C l c (t_fk k u') en H2).
    - (* substitution *)
      destruct (ec_ws _ _ _ _ Hp) as [_ [s [Es _]]].
      pose proof (Proofs.base_decide_sound.sort_subst
                    V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
                    Objd End _ gamma theta sigma Hm t) as Hsub.
      rewrite Es in Hsub. rewrite (Hsub ltac:(discriminate)) in He.
      injection He as ->.
      apply pv_subst with (theta := ent_ctx theta).
      + exact (IH en Es).
      + exact (ec_declared _ gamma Hd).
      + intros x s0 Hx. unfold sort_of in Hx. cbn [kb_sort] in Hx.
        rewrite ec_ent_lookup in Hx.
        destruct (lookup x theta) as [[a|e1]|] eqn:Ex; try discriminate Hx.
        injection Hx as <-.
        assert (Hm' : SO (col_to_kb (with_vals C l)) gamma (sigma x)
                      = Some (inr e1)).
        { apply Hm. unfold sort_of. cbn [kb_sort]. exact Ex. }
        exact (ec_ent_sort C l gamma (sigma x) e1 Hm').
  Qed.

  (* Back from the entity part of the context to the whole context. *)
  Lemma ec_weaken (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) c t t' :
    ctx_declared th c ->
    PV th (ent_ctx c) t t' -> PV th c t t'.
  Proof.
    intros Hd H.
    rewrite <- (ec_subst_id t), <- (ec_subst_id t').
    apply pv_subst with (theta := ent_ctx c); [exact H | exact Hd |].
    intros x s0 Hx. unfold sort_of in *. cbn [kb_sort] in *.
    rewrite ec_ent_lookup in Hx.
    destruct (lookup x c) as [[a|e1]|]; try discriminate Hx. exact Hx.
  Qed.

  Lemma ec_ent_conserv (C : col) (l : list (Obj * Ty)) :
    ec_ent_ok C ->
    forall c t t' en,
      SO (col_to_kb (with_vals C l)) c t = Some (inr en) ->
      PV (col_to_kb (with_vals C l)) c t t' ->
      PV (col_to_kb C) c t t'.
  Proof.
    intros Hok c t t' en Hs H.
    apply ec_weaken.
    - exact (proj1 (ec_ws _ _ _ _ H)).
    - exact (ec_ent_conserv_ctx C l Hok c t t' H en Hs).
  Qed.

End EC.

(* ------------------------------------------------------------------ *)
(* The claims, as closed propositions.                                 *)
(* ------------------------------------------------------------------ *)

Definition ec_F1_ent : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Vd   : forall x y : V,   {x = y} + {x <> y})
         (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
         (Symd : forall x y : Sym, {x = y} + {x <> y})
         (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
         (Attd : forall x y : Att, {x = y} + {x <> y})
         (Gend : forall x y : Gen, {x = y} + {x <> y})
         (Skd  : forall x y : Sk,  {x = y} + {x <> y})
         (Objd : forall x y : Obj, {x = y} + {x <> y})
         (End  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (l : list (Obj * Ty)) (c : dp_ctx V Ty En)
         (t t' : term V Ty Sym Fk Att Gen Sk Obj) (en : En),
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (with_vals (inst_collage P) l)) c t = Some (inr en) ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (with_vals (inst_collage P) l)) c t t' ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (inst_collage P)) (ent_ctx Vd c) t t'.

Definition ec_F1 : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Vd   : forall x y : V,   {x = y} + {x <> y})
         (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
         (Symd : forall x y : Sym, {x = y} + {x <> y})
         (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
         (Attd : forall x y : Att, {x = y} + {x <> y})
         (Gend : forall x y : Gen, {x = y} + {x <> y})
         (Skd  : forall x y : Sk,  {x = y} + {x <> y})
         (Objd : forall x y : Obj, {x = y} + {x <> y})
         (End  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (l : list (Obj * Ty)) (c : dp_ctx V Ty En)
         (t t' : term V Ty Sym Fk Att Gen Sk Obj) (en : En),
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (with_vals (inst_collage P) l)) c t = Some (inr en) ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (with_vals (inst_collage P) l)) c t t' ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (inst_collage P)) c t t'.

Definition ec_F2 : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Vd   : forall x y : V,   {x = y} + {x <> y})
         (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
         (Symd : forall x y : Sym, {x = y} + {x <> y})
         (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
         (Attd : forall x y : Att, {x = y} + {x <> y})
         (Gend : forall x y : Gen, {x = y} + {x <> y})
         (Skd  : forall x y : Sk,  {x = y} + {x <> y})
         (Objd : forall x y : Obj, {x = y} + {x <> y})
         (End  : forall x y : En,  {x = y} + {x <> y})
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty)) (c : dp_ctx V Ty En)
         (t t' : term V Ty Sym Fk Att Gen Sk Obj) (en : En),
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (pi_dec_collage P js)) c t = Some (inr en) ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (pi_dec_collage P js)) c t t' ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_to_kb (inst_collage P)) c t t'.

Definition ec_F2_pu : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (Vd   : forall x y : V,   {x = y} + {x <> y})
         (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
         (Symd : forall x y : Sym, {x = y} + {x <> y})
         (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
         (Attd : forall x y : Att, {x = y} + {x <> y})
         (Gend : forall x y : Gen, {x = y} + {x <> y})
         (Skd  : forall x y : Sk,  {x = y} + {x <> y})
         (Objd : forall x y : Obj, {x = y} + {x <> y})
         (End  : forall x y : En,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> obj_verdict)
         (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty)) (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
         (t t' : term V Ty Sym Fk Att Gen Sk Obj) (en : En),
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (pu_th_with java_tys obj_test Tyd P js ts) [] t = Some (inr en) ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (pu_th_with java_tys obj_test Tyd P js ts) [] t t' ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_theory (inst_collage P)) [] t t'.

Lemma ec_F1_ent_proof : ec_F1_ent.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    P l c t t' en Hs H.
  exact (ec_ent_conserv_ctx Vd Tyd Symd Fkd Attd Gend Skd Objd End
           (inst_collage P) l (ec_inst_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P)
           c t t' H en Hs).
Qed.

Lemma ec_F1_proof : ec_F1.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    P l c t t' en Hs H.
  exact (ec_ent_conserv Vd Tyd Symd Fkd Attd Gend Skd Objd End
           (inst_collage P) l (ec_inst_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P)
           c t t' en Hs H).
Qed.

Lemma ec_F2_proof : ec_F2.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    P js c t t' en Hs H.
  destruct js as [|p js].
  - exact H.
  - exact (ec_F1_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend
             Skd Objd End P (p :: js) c t t' en Hs H).
Qed.

Lemma ec_F2_pu_proof : ec_F2_pu.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls Vd Tyd Symd Fkd Attd Gend Skd Objd End
    java_tys obj_test P js ts t t' en Hs H.
  rewrite Proofs.declare_monotone.dm_pu_th in Hs, H.
  unfold col_theory in *.
  exact (ec_F1_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend
           Skd Objd End P _ [] t t' en Hs H).
Qed.

Print Assumptions ec_F1_proof.
Print Assumptions ec_F1_ent_proof.
Print Assumptions ec_F2_proof.
Print Assumptions ec_F2_pu_proof.
