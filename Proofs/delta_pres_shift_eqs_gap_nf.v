(* Step B of piece delta-pres-shift-eqs:
   the normal form in y(tm)'s tables commutes with pfc_shift ks and
   dpse_row. By induction on the term: the generator case is Step A
   (dga_nf_shift with the empty path), the foreign-key case is
   st_step of Proofs/delta_pres_shift_eqs_gap_fk.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.pi_repr.
From CqlCoq Require Spec.delta_pres_shift_eqs Spec.pi_fk_path_comp Spec.pi_inst
  Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_gap_att
  Proofs.delta_pres_shift_eqs_gap_fk.

Set Warnings "-register-all".

Module YB := Proofs.ytab_nf_compose_b.

Section GapNf.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

Variable d : Spec.base_decide.decider V Ty En Sym Fk Att unit Empty_set Obj
               (Spec.base_collage.collage V Ty En Sym Fk Att unit Empty_set Obj).
Variable fuel : nat.
Variables (S : SCH) (t tm : En) (YT YTm : TAB) (ks : list Fk).

Hypothesis HT : repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT.
Hypothesis HTm : repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt tm = rr_ok YTm.
Hypothesis SP : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
  empty_set_eq_dec Obj_eq_dec En_eq_dec
  (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t) YT.
Hypothesis SPm : sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud
  empty_set_eq_dec Obj_eq_dec En_eq_dec
  (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt tm) YTm.
Hypothesis Hks : fk_path_end En_eq_dec Fk_eq_dec S t ks = Some tm.

Lemma gnf_shift_fk (ks0 : list Fk) (k : Fk) (a : TM) :
  Spec.pi_fk_path_comp.pfc_shift ks0 (t_fk k a)
  = t_fk k (Spec.pi_fk_path_comp.pfc_shift ks0 a).
Proof.
  induction ks0 as [|k0 ks' IH].
  - reflexivity.
  - change (Spec.pi_inst.pi_shift V Ty Sym Fk Att Obj k0
              (Spec.pi_fk_path_comp.pfc_shift ks' (t_fk k a))
            = t_fk k (Spec.pi_inst.pi_shift V Ty Sym Fk Att Obj k0
                        (Spec.pi_fk_path_comp.pfc_shift ks' a))).
    rewrite IH. reflexivity.
Qed.

Lemma gnf_main (u : TM) :
  forall y, talg_nf Fk_eq_dec ud YTm u = Some y ->
  exists x, Spec.delta_pres_shift_eqs.dpse_row Fk_eq_dec YT YTm ks y = Some x /\
    talg_nf Fk_eq_dec ud YT (Spec.pi_fk_path_comp.pfc_shift ks u) = Some x.
Proof.
  induction u as [v|f args|a arg IH|k arg IH|g|s|o ty]; intros y Hy;
    try discriminate Hy.
  - cbn [talg_nf] in Hy.
    destruct (talg_nf Fk_eq_dec ud YTm arg) as [z|] eqn:Ez; [|discriminate Hy].
    destruct (IH z eq_refl) as [x [Hx Hn]].
    destruct (Proofs.delta_pres_shift_eqs_gap_fk.st_step V Ty En Sym Fk Att Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
                En_eq_dec d fuel S t tm YT YTm ks HTm SP SPm Hks k z y x Hy Hx)
      as [y' [Hy' Hr]].
    exists y'. split; [exact Hr|].
    rewrite gnf_shift_fk. cbn [talg_nf]. rewrite Hn. exact Hy'.
  - destruct g.
    pose proof (Proofs.delta_pres_shift_eqs_gap_att.dga_nf_shift V Ty En Sym Fk
                  Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Obj_eq_dec En_eq_dec d fuel S t tm YT YTm ks [] tm y
                  HT HTm SP SPm Hks eq_refl Hy) as E.
    rewrite app_nil_r in E.
    pose proof SP as SP'. destruct SP' as [_ [_ [Tt _]]].
    destruct (Tt tm _ (YB.yb_sort V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec
                         Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                         S t ks tm Hks))
      as [x1 [r1 [Hx1 _]]].
    rewrite <- YB.yb_nf in Hx1.
    exists x1. split.
    + rewrite <- E. exact Hx1.
    + pose proof (YB.yb_shift V Ty Sym Fk Att Obj ks []) as Es.
      rewrite app_nil_r in Es. rewrite <- Hx1.
      exact (f_equal (talg_nf Fk_eq_dec ud YT) Es).
Qed.

Lemma gnf_eq (u : TM) (y : nat) :
  talg_nf Fk_eq_dec ud YTm u = Some y ->
  talg_nf Fk_eq_dec ud YT (Spec.pi_fk_path_comp.pfc_shift ks u)
  = Spec.delta_pres_shift_eqs.dpse_row Fk_eq_dec YT YTm ks y.
Proof.
  intro H. destruct (gnf_main u y H) as [x [E1 E2]]. rewrite E1, E2. reflexivity.
Qed.

End GapNf.

Print Assumptions gnf_main.
Print Assumptions gnf_eq.
