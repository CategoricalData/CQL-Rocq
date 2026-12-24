(* Helpers for pi_fk_sound (piece pi-fk-sound):
   U1, the two paths of a path equation of T send each row of y(t') to
   one row of y(t). Route (as ytab_nf_compose_b): the equation, taken as
   an axiom of y(t)'s collage and substituted at the generator, makes
   ks1(gen) and ks2(gen) provably equal in y(t); sat_presents (from
   saturate_correct) puts them in one row; reading rep = p(gen) after
   either path then gives the same row (sat_nf is computed outward along
   p). No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.pi_repr.
From CqlCoq Require Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Proofs.ytab_nf_compose_b.

Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.

Section U1.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
Local Abbreviation COL := (collage V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation ed := empty_set_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

Lemma u1_fk_path_app (a b : list Fk) (w : TM) :
  fk_path (a ++ b) w = fk_path b (fk_path a w).
Proof. unfold fk_path. apply fold_left_app. Qed.

Lemma u1_nf_path (T : TAB) (p : list Fk) (w1 w2 : TM) :
  sat_nf Fk_eq_dec ud T w1 = sat_nf Fk_eq_dec ud T w2 ->
  sat_nf Fk_eq_dec ud T (fk_path p w1) = sat_nf Fk_eq_dec ud T (fk_path p w2).
Proof.
  revert w1 w2. induction p as [| k p IH]; intros w1 w2 H.
  - exact H.
  - unfold fk_path. cbn [fold_left]. apply IH. cbn [sat_nf]. rewrite H. reflexivity.
Qed.

Lemma u1_sort_path syms (c1 c2 : list (V * (Ty + En))) (p : list Fk) (w1 w2 : TM) :
  kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec
    En_eq_dec syms c1 w1
  = kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec
      En_eq_dec syms c2 w2 ->
  kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec
    En_eq_dec syms c1 (fk_path p w1)
  = kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec
      En_eq_dec syms c2 (fk_path p w2).
Proof.
  revert w1 w2. induction p as [| k p IH]; intros w1 w2 H.
  - exact H.
  - unfold fk_path. cbn [fold_left]. apply IH. cbn [kb_sort]. rewrite H. reflexivity.
Qed.

Lemma u1_subst_path (sg : V -> TM) (p : list Fk) (w : TM) :
  tm_subst sg (fk_path p w) = fk_path p (tm_subst sg w).
Proof.
  revert w. induction p as [| k p IH]; intro w.
  - reflexivity.
  - unfold fk_path in *. cbn [fold_left]. rewrite IH. reflexivity.
Qed.

Lemma u1_lift_path (v : V) (u : sch_term V Ty Sym Fk Att Obj) (ks : list Fk) :
  Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec v u = Some ks ->
  @col_sch_lift V Ty Sym Fk Att unit Empty_set Obj u = fk_path ks (t_var v).
Proof.
  revert ks. induction u; intros ks H; cbn [Spec.pi_fk_path_comp.pfc_path_fks] in H;
    try discriminate H.
  - destruct (V_eq_dec x v) as [-> | _]; [| discriminate H].
    injection H as <-. reflexivity.
  - destruct (Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec v u) as [ks0 |] eqn:E;
      [| discriminate H].
    injection H as <-. cbn [col_sch_lift]. rewrite (IHu ks0 eq_refl).
    rewrite u1_fk_path_app. reflexivity.
Qed.

Variable d : decider V Ty En Sym Fk Att unit Empty_set Obj COL.
Variable fuel : nat.

Lemma u1_core (S : SCH) (t t' : En) (YT YT' : TAB)
    (se : sch_eq V Ty En Sym Fk Att Obj) (ks1 ks2 : list Fk) (xn : nat) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t' = rr_ok YT' ->
  (forall (Z : COL) (q : question_fn V Ty En Sym Fk Att unit Empty_set Obj),
     d fuel Z = built_ok q ->
     answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
       Obj_eq_dec En_eq_dec (col_theory Z) q) ->
  In se (sch_eqs S) -> sch_eq_en se = t -> In t (sch_ens S) ->
  Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec (sch_eq_var se) (sch_eq_lhs se) = Some ks1 ->
  Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec (sch_eq_var se) (sch_eq_rhs se) = Some ks2 ->
  Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S t ks1 = Some t' ->
  Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S t ks2 = Some t' ->
  match sat_repr YT' xn with
  | None => None
  | Some rep => talg_nf Fk_eq_dec ud YT (Spec.pi_fk_path_comp.pfc_shift ks1 rep)
  end
  = match sat_repr YT' xn with
    | None => None
    | Some rep => talg_nf Fk_eq_dec ud YT (Spec.pi_fk_path_comp.pfc_shift ks2 rep)
    end.
Proof.
  intros HT HT' Hans Hse Hen Hent Hf1 Hf2 He1 He2.
  destruct (sat_repr YT' xn) as [rep |] eqn:Hrep; [| reflexivity].
  destruct (Proofs.ytab_nf_compose_b.yb_repr_in _ _ _ _ _ _ _ YT' xn rep Hrep)
    as [e0 Hin0].
  destruct (Proofs.ytab_nf_compose_b.yb_path_row _ _ _ _ _ _ _ Fk_eq_dec En_eq_dec
              d fuel S t' YT' xn e0 rep HT' Hin0) as [p [-> _]].
  rewrite !Proofs.ytab_nf_compose_b.yb_shift, !Proofs.ytab_nf_compose_b.yb_nf.
  rewrite !u1_fk_path_app. apply u1_nf_path.
  subst t.
  set (t := sch_eq_en se) in *.
  set (v := sch_eq_var se) in *.
  set (th := col_theory (inst_collage
               (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t))).
  pose proof (Proofs.ytab_nf_compose_b.yb_presents _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel S t YT HT
                (fun Z q _ Hq => Hans Z q Hq)) as SP.
  destruct SP as [_ [_ [Tt [Dist _]]]].
  rewrite Proofs.ytab_nf_compose_b.yb_pend in He1, He2.
  pose proof (Proofs.ytab_nf_compose_b.yb_sort _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S t ks1 t' He1) as Hs1.
  pose proof (Proofs.ytab_nf_compose_b.yb_sort _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S t ks2 t' He2) as Hs2.
  pose proof (Proofs.ytab_nf_compose_b.yb_sort _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec S t [] t eq_refl) as Hs0.
  cbn [fk_path fold_left] in Hs0.
  assert (Hax : In ([(v, inr t)], @col_sch_lift V Ty Sym Fk Att unit Empty_set Obj (sch_eq_lhs se),
                    @col_sch_lift V Ty Sym Fk Att unit Empty_set Obj (sch_eq_rhs se))
                  (kb_eqs th)).
  { unfold th, col_theory, col_to_kb. cbn [kb_eqs].
    apply in_map_iff. exists (sch_eq_to_col se). split; [reflexivity |].
    cbn [inst_collage col_eqs]. apply in_or_app. left.
    cbn [sch_collage col_eqs inst_sch repr_pres]. apply in_or_app. left.
    apply in_map. exact Hse. }
  assert (Hdecl : ctx_declared th [(v, inr t)]).
  { intros x s [Hx | []]. injection Hx as _ <-.
    unfold th, col_theory, col_to_kb. cbn [kb_tys]. unfold kb_tys_of.
    apply in_or_app. right. apply in_map.
    cbn [inst_collage col_ens sch_collage inst_sch repr_pres]. exact Hent. }
  assert (Hvar : sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
                   Obj_eq_dec En_eq_dec th [(v, inr t)] (t_var v) = Some (inr t)).
  { unfold sort_of. cbn [kb_sort ctx_lookup].
    destruct (V_eq_dec v v) as [_ | N]; [reflexivity | contradiction]. }
  rewrite (u1_lift_path v _ ks1 Hf1) in Hax.
  rewrite (u1_lift_path v _ ks2 Hf2) in Hax.
  assert (Hsl : sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
                  Obj_eq_dec En_eq_dec th [(v, inr t)] (fk_path ks1 (t_var v))
                = Some (inr t')).
  { rewrite <- Hs1. unfold sort_of. apply u1_sort_path.
    exact (eq_trans Hvar (eq_sym Hs0)). }
  assert (Hsr : sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
                  Obj_eq_dec En_eq_dec th [(v, inr t)] (fk_path ks2 (t_var v))
                = Some (inr t')).
  { rewrite <- Hs2. unfold sort_of. apply u1_sort_path.
    exact (eq_trans Hvar (eq_sym Hs0)). }
  assert (Hp : provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
                 Obj_eq_dec En_eq_dec th [(v, inr t)]
                 (fk_path ks1 (t_var v)) (fk_path ks2 (t_var v))).
  { eapply pv_ax; [exact Hax | exact Hdecl | exact Hsl | exact Hsr]. }
  assert (H12 : provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
                  Obj_eq_dec En_eq_dec th []
                  (tm_subst (fun _ => gen) (fk_path ks1 (t_var v)))
                  (tm_subst (fun _ => gen) (fk_path ks2 (t_var v)))).
  { apply pv_subst with (theta := [(v, inr t)]); [exact Hp | intros x s [] |].
    intros x s Hx. unfold sort_of in Hx. cbn [kb_sort ctx_lookup] in Hx.
    destruct (V_eq_dec x v) as [_ | _]; [| discriminate Hx].
    injection Hx as <-. exact Hs0. }
  rewrite !u1_subst_path in H12. cbn [tm_subst] in H12.
  destruct (Tt t' _ Hs1) as [x1 [r1 [Hx1 [Hin1 Hp1]]]].
  destruct (Tt t' _ Hs2) as [x2 [r2 [Hx2 [Hin2 Hp2]]]].
  assert (E12 : x1 = x2).
  { apply (Dist x1 x2 t' t' r1 r2 Hin1 Hin2).
    unfold pres_provable in *.
    eapply pv_trans; [apply pv_symm; exact Hp1 |].
    eapply pv_trans; [exact H12 | exact Hp2]. }
  rewrite Hx1, Hx2, E12. reflexivity.
Qed.

End U1.

Print Assumptions u1_core.
