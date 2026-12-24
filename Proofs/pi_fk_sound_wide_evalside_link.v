(* Helpers for pfsw_obs_eval_side (piece pi-fk-sound-wide): the link between the attribute case of a side
   and the path row of pi_fk_path_comp.

   - esl_subst_path: subst1 at the variable commutes with a path.
   - esl_tx_att: the reference translation (trans_x of the side with its
     variable replaced by the generator) of t_att att p, p a path ks of
     the variable, is the null inr (nf(ks(gen)), att).
   - esl_link: nf_{y(t)}(ks(gen)) is the path row of nf_{y(t')}(gen)
     (Proofs.delta_pres_shift_eqs_gap_att.dga_nf_shift at p = []).
   No Admitted, no Axiom, no Parameter. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_talg Spec.base_saturate Spec.base_schema
  Spec.base_collage Spec.pi_repr Spec.pi_inst Spec.pi_fk_path_comp
  Spec.delta_pres_shift_eqs Spec.base_decide Spec.base_decide_sound
  Spec.base_saturate_correct.
From CqlCoq Require Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_gap_att
  Proofs.pi_fk_sound_u1.

Set Warnings "-register-all".

Section Link.
Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
Variable d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
               (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj).
Variable fuel : nat.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
Local Abbreviation TAB := (Spec.base_saturate.sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).
Local Abbreviation RT S t := (Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t).
Local Abbreviation ANS := (forall Z q, d fuel Z = Spec.base_decide.built_ok q ->
  Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec ud Spec.base_talg.empty_set_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory Z) q).

Lemma esl_subst_path (x : V) (r : TM) (ks : list Fk) (w : TM) :
  Spec.base_talg.subst1 V_eq_dec x r (Spec.pi_repr.fk_path ks w)
  = Spec.pi_repr.fk_path ks (Spec.base_talg.subst1 V_eq_dec x r w).
Proof.
  revert w. induction ks as [|k ks IH]; intro w.
  - reflexivity.
  - unfold Spec.pi_repr.fk_path in *. cbn [fold_left]. rewrite IH. reflexivity.
Qed.

Lemma esl_tx_att (T : TAB) (x : V) (att : Att)
    (p : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) (ks : list Fk) (y : nat) :
  Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec x p = Some ks ->
  Spec.base_talg.talg_nf Fk_eq_dec ud T (Spec.pi_repr.fk_path ks gen) = Some y ->
  Spec.base_talg.trans_x Fk_eq_dec ud T
    (Spec.base_talg.subst1 V_eq_dec x gen
       (Spec.base_collage.col_sch_lift (t_att att p)))
  = Spec.base_talg.ta_ok (t_sk (inr (y, att))).
Proof.
  intros Hks Hy.
  cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1].
  erewrite Proofs.pi_fk_sound_u1.u1_lift_path; [|exact Hks].
  rewrite esl_subst_path. cbn [Spec.base_talg.subst1].
  destruct (V_eq_dec x x) as [_|n]; [|contradiction n; reflexivity].
  cbn [Spec.base_talg.trans_x]. rewrite Hy. reflexivity.
Qed.

Lemma esl_link (S : SCH) (t t' : En) (YT YT' : TAB) (ks : list Fk) (xg : nat) :
  ANS ->
  RT S t = Spec.pi_repr.rr_ok YT ->
  RT S t' = Spec.pi_repr.rr_ok YT' ->
  Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S t ks = Some t' ->
  Spec.base_talg.talg_nf Fk_eq_dec ud YT' gen = Some xg ->
  Spec.base_talg.talg_nf Fk_eq_dec ud YT (Spec.pi_repr.fk_path ks gen)
  = Spec.delta_pres_shift_eqs.dpse_row Fk_eq_dec YT YT' ks xg.
Proof.
  intros Hans HT HT' Hend Hxg.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En Sym Fk Att Obj V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel
                S t _ HT (fun Z q _ Hq => Hans Z q Hq)) as SP.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En Sym Fk Att Obj V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel
                S t' _ HT' (fun Z q _ Hq => Hans Z q Hq)) as SP'.
  rewrite Proofs.ytab_nf_compose_b.yb_pend in Hend.
  pose proof (Proofs.delta_pres_shift_eqs_gap_att.dga_nf_shift V Ty En Sym Fk Att Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                d fuel S t t' YT YT' ks [] t' xg HT HT' SP SP' Hend eq_refl Hxg) as H.
  rewrite app_nil_r in H. exact H.
Qed.

End Link.

Print Assumptions esl_link.
Print Assumptions esl_tx_att.
