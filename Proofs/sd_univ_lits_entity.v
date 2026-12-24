(* sd-universal-lits: entity sorts do not
   see declared literals.
     sdule_ent_sort   an entity-sorted term over C with external values
                      declared has the same sort over C;
     sdule_pu_ent     the same for pu_th_with against inst_collage P.
   No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_instance
  Spec.sigma_types_iff Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Proofs.map_trans_respects_tables Proofs.declare_monotone
  Proofs.sd_nat_gap_dt_finishes.

Set Warnings "-register-all".

Section sdule.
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

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma sdule_ent_sort : forall (C : col) (l : list (Obj * Ty)) c
      (t : term V Ty Sym Fk Att Gen Sk Obj) en,
    ksort (kb_syms (col_to_kb (with_vals C l))) c t = Some (inr en) ->
    ksort (kb_syms (col_to_kb C)) c t = Some (inr en).
  Proof.
    intros C l c t. induction t as [x|f args|a u IHu|k u IHu|g|s|o ty];
      intros en H.
    - exact H.
    - destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [Hl _]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sym_shape
                  (with_vals C l) f ss (inr en) Hl) as [d [c0 [_ E]]].
      discriminate E.
    - destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s0 [Hl _]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_att_shape
                  (with_vals C l) a [s0] (inr en) Hl)
        as [e0 [ty0 [_ [E _]]]].
      discriminate E.
    - destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s0 [Hl Hu]].
      assert (Hl' := Hl).
      apply Proofs.map_trans_respects_tables.lk_in in Hl'.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_fk_shape
                  (with_vals C l) k [s0] (inr en) Hl') as [e1 _].
      assert (Hs0 : exists e, s0 = inr e).
      { cbn [col_to_kb kb_syms] in Hl'. unfold kb_syms_of in Hl'.
        rewrite !in_app_iff in Hl'.
        unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
          kb_gen_entries, kb_sk_entries in Hl'.
        destruct Hl' as [Q|[Q|[Q|[Q|[Q|Q]]]]];
          apply in_map_iff in Q; destruct Q as [p [Heq _]];
          inversion Heq; subst; eexists; reflexivity. }
      destruct Hs0 as [e0 ->].
      apply (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ (inr e0)).
      + rewrite <- (Proofs.map_trans_respects_tables.lk_nonobj_wv C l)
          by (intros; reflexivity).
        exact Hl.
      + exact (IHu e0 Hu).
    - cbn [kb_sort] in H |- *.
      rewrite (Proofs.map_trans_respects_tables.lk_nonobj_wv C l) in H
        by (intros; reflexivity).
      exact H.
    - cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (kb_syms (col_to_kb (with_vals C l))))
        as [[[|s1 ss] r]|] eqn:E; try discriminate H.
      injection H as ->.
      apply Proofs.map_trans_respects_tables.lk_in in E.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sk_shape
                  (with_vals C l) s _ _ E) as [ty0 [E2 _]].
      discriminate E2.
    - apply Proofs.map_trans_respects_tables.ksort_obj_inv in H.
      apply Proofs.map_trans_respects_tables.lk_obj_out in H.
      destruct H as [E _]. discriminate E.
  Qed.

  Lemma sdule_pu_ent : forall (Cls : Type) (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> obj_verdict)
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (js : list (Obj * Ty)) (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
      c (t : term V Ty Sym Fk Att Gen Sk Obj) en,
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (pu_th_with java_tys obj_test Tyd P js ts) c t = Some (inr en) ->
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_theory (inst_collage P)) c t = Some (inr en).
  Proof.
    intros Cls java_tys obj_test P js ts c t en H.
    rewrite Proofs.declare_monotone.dm_pu_th in H.
    unfold sort_of, col_theory in *.
    exact (sdule_ent_sort (inst_collage P) _ c t en H).
  Qed.
End sdule.
