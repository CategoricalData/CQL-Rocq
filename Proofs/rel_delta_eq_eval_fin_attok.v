(* Piece rel-delta-eq-eval, step att_ok: success twin of rde_att_val.
   Proves rdef_step_att_ok. No axioms, nothing admitted. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Spec.base_schema Spec.rel_toquery Spec.eval_inst
  Spec.delta_inst_valid.
From CqlCoq Require Proofs.eval_id_law Proofs.base_term Proofs.rel_delta_eq_eval_fin_iface.
From CqlCoq Require Proofs.rel_delta_eq_eval_iso.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section AttOk.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
  (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
  (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
  (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
  (JA : talg V Ty Sym Sk Att2 Obj)
  (v : V).

Local Abbreviation run X :=
  (Spec.eval_inst.eval_run V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj X).
Local Abbreviation ok := (@Spec.eval_inst.ev_ok V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj).
Local Abbreviation QTM := (Spec.rel_query.q_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TM := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation TTM := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation STM := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation ROW := (Spec.eval_inst.eval_row V Ty En1 Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation rowof := (@Proofs.eval_id_law.rowof V Ty Sym En1 Fk2 Att2 Gen Sk Obj v).
Local Abbreviation T1X := (Spec.eval_inst.ev_trans1x V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                             Gen Sk Obj V_eq_dec JT).
Local Abbreviation ITY := (Spec.eval_inst.ev_intoY V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1
                             Gen Sk Obj Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JT JA).
Local Abbreviation TEV := (Spec.delta_inst_valid.tables_eval Fk2_eq_dec Att2_eq_dec
                             Sk_eq_dec JT JA).

Definition goT1 (r : ROW) : list QTM -> run (list TM) :=
  fix go ts := match ts with
    | [] => ok []
    | u :: us => Spec.eval_inst.ev_bind (T1X r u) (fun u' =>
                   Spec.eval_inst.ev_bind (go us) (fun us' => ok (u' :: us')))
    end.
Lemma T1X_sym r f args : T1X r (t_sym f args)
  = Spec.eval_inst.ev_bind (goT1 r args) (fun a => ok (t_sym f a)).
Proof. reflexivity. Qed.

Definition goY : list TM -> run (list TTM) :=
  fix go ts := match ts with
    | [] => ok []
    | u :: us => Spec.eval_inst.ev_bind (ITY u) (fun u' =>
                   Spec.eval_inst.ev_bind (go us) (fun us' => ok (u' :: us')))
    end.
Lemma ITY_sym f args : ITY (t_sym f args)
  = Spec.eval_inst.ev_bind (goY args) (fun a => ok (t_sym f a)).
Proof. reflexivity. Qed.

Definition goE (x : nat) : list STM -> option (list TTM) :=
  fix go ts := match ts with
    | [] => Some []
    | u :: us => match TEV u x with
                 | Some (inr w) => match go us with Some ws => Some (w :: ws) | None => None end
                 | _ => None end
    end.
Lemma TEV_sym f args x : TEV (t_sym f args) x =
  match goE x args with Some ws => Some (inr (t_sym f ws)) | None => None end.
Proof. reflexivity. Qed.

Context (Hrepr : forall i u, sat_repr JT i = Some u ->
                   talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some i).

Lemma rde_cell_v' e x : Spec.eval_inst.ev_cell V Ty Sym En2 Fk2 Att2 En1 Fk1 Att1 Gen Sk Obj
    V_eq_dec (rowof e x) v = ok (inl x).
Proof.
  unfold Spec.eval_inst.ev_cell, Proofs.eval_id_law.rowof.
  cbn [Spec.eval_inst.er_cells Spec.base_term_type.assoc_lookup].
  destruct (V_eq_dec v v) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

Lemma rde_att_ok (e : En1) (x : nat) (xv : V)
  (Hx : exists u0, sat_repr JT x = Some u0) : forall t : STM,
  Spec.delta_inst_valid.only_var V_eq_dec xv t = true ->
  forall c, TEV t x = Some c ->
  exists u,
    T1X (rowof e x) (Spec.rel_toquery.tq_att_term V_eq_dec xv v t) = ok u /\
    match c with
    | inl y => talg_nf Fk2_eq_dec Gen_eq_dec JT u = Some y
    | inr w => ITY u = ok w
    end.
Proof.
  refine (Proofs.base_term.term_induction_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  - intros y Hov c Hc. cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.rel_toquery.tq_att_term].
    destruct (V_eq_dec y xv) as [_|N]; [|discriminate Hov].
    cbn in Hc. injection Hc as <-.
    destruct Hx as [u0 Hu].
    exists u0. split.
    + cbn [Spec.eval_inst.ev_trans1x].
      unfold Spec.eval_inst.ev_cell_row. rewrite rde_cell_v'.
      cbn [Spec.eval_inst.ev_bind]. unfold Spec.eval_inst.ev_repr.
      rewrite Hu. reflexivity.
    + exact (Hrepr x u0 Hu).
  - intros f args HF Hov c Hc.
    cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.rel_toquery.tq_att_term]. rewrite T1X_sym.
    rewrite TEV_sym in Hc.
    destruct (goE x args) as [ws|] eqn:Hws; [|discriminate Hc].
    injection Hc as <-.
    enough (E : exists us, goT1 (rowof e x)
        (map (Spec.rel_toquery.tq_att_term V_eq_dec xv v) args) = ok us
        /\ goY us = ok ws).
    { destruct E as [us [H1 H2]]. exists (t_sym f us). split.
      - rewrite H1. reflexivity.
      - rewrite ITY_sym, H2. reflexivity. }
    revert ws Hws Hov. induction HF as [|a args Ha HF IH]; intros ws Hws Hov.
    + cbn in Hws. injection Hws as <-. exists []. split; reflexivity.
    + cbn [forallb] in Hov. apply andb_prop in Hov. destruct Hov as [Hov1 Hov2].
      cbn [goE] in Hws. fold (goE x) in Hws.
      destruct (TEV a x) as [[y1|w1]|] eqn:Ha1; try discriminate Hws.
      destruct (goE x args) as [ws1|] eqn:Hws1; [|discriminate Hws].
      injection Hws as <-.
      destruct (Ha Hov1 (inr w1) eq_refl) as [u1 [Hu1 K]]. cbv beta iota in K.
      destruct (IH ws1 eq_refl Hov2) as [us1 [Hus1 K2]].
      exists (u1 :: us1). split.
      * cbn [map goT1]. fold (goT1 (rowof e x)). rewrite Hu1.
        cbn [Spec.eval_inst.ev_bind]. rewrite Hus1. reflexivity.
      * cbn [goY]. fold goY. rewrite K. cbn [Spec.eval_inst.ev_bind].
        rewrite K2. reflexivity.
  - intros a arg IH Hov c Hc.
    cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.delta_inst_valid.tables_eval] in Hc.
    destruct (TEV arg x) as [[y0|w0]|] eqn:Ha; try discriminate Hc.
    destruct (talg_att_value Att2_eq_dec Sk_eq_dec JA y0 a) as [w|] eqn:Hw;
      cbn in Hc; [|discriminate Hc].
    injection Hc as <-.
    destruct (IH Hov (inl y0) eq_refl) as [u0 [Hu0 K]]. cbv beta iota in K.
    exists (t_att a u0). split.
    + cbn [Spec.rel_toquery.tq_att_term Spec.eval_inst.ev_trans1x].
      rewrite Hu0. reflexivity.
    + cbn [Spec.eval_inst.ev_intoY]. rewrite K.
      cbn [Spec.eval_inst.ev_of_option Spec.eval_inst.ev_bind]. rewrite Hw. reflexivity.
  - intros k arg IH Hov c Hc.
    cbn [Spec.delta_inst_valid.only_var] in Hov.
    cbn [Spec.delta_inst_valid.tables_eval] in Hc.
    destruct (TEV arg x) as [[y0|w0]|] eqn:Ha; try discriminate Hc.
    destruct (sat_fk Fk2_eq_dec JT k y0) as [y|] eqn:Hy; cbn in Hc; [|discriminate Hc].
    injection Hc as <-.
    destruct (IH Hov (inl y0) eq_refl) as [u0 [Hu0 K]]. cbv beta iota in K.
    exists (t_fk k u0). split.
    + cbn [Spec.rel_toquery.tq_att_term Spec.eval_inst.ev_trans1x].
      rewrite Hu0. reflexivity.
    + cbn [talg_nf]. rewrite K. exact Hy.
  - intros g. destruct g.
  - intros s. destruct s.
  - intros o ty _ c Hc. cbn in Hc. injection Hc as <-.
    exists (t_obj o ty). split; reflexivity.
Qed.
End AttOk.

Lemma rdef_step_att_ok_proof : Proofs.rel_delta_eq_eval_fin_iface.rdef_step_att_ok.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec JT JA v xv e x t w Hrepr Hx Hov Hte.
  destruct (@rde_att_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JT JA v
    Hrepr e x xv Hx t Hov (inr w) Hte) as [u [H1 H2]].
  exists u. split; [exact H1|exact H2].
Qed.

Print Assumptions rdef_step_att_ok_proof.
