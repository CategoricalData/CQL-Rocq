(* Step ecl_pth_side_value (Proofs/eval_comp_law_path_iface.v), part ren
. The last move of qc_trans: a path over the
   FROM generators of Q1's block of e', whose value in the sub-row R_v of
   the composite tuple r is c, is renamed by the fresh names of v into a
   path over the composite FROM whose value in r is c. Nothing is
   assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_inst.
From CqlCoq Require Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_s_fk_commute_gen.
From CqlCoq Require Proofs.eval_comp_law_s_split Proofs.eval_comp_law_s_where_q2
  Proofs.eval_comp_law_s_where_q_terms Proofs.eval_comp_law_path_iface.
Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* Renaming forward: each generator of the path renames to one whose
   value in r is its value in s. *)
Lemma ecl_pth_side_value_ren_fwd {V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Ea Fa Aa Eb Fb Ab EB FB AB EA FA AA Cls : Type}
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (A : talg V Ty Sym Sk Att1 Obj)
    (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym EB FB AB EA FA AA Obj Cls)
    (P P' : V -> Prop)
    (s : eval_row V Ty Ea Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty Eb Sym Fk1 Att1 Gen Sk Obj) :
  (forall g, P g -> exists w, f g = inl w /\ P' w /\ forall c,
     ev_trans2 V Ty Sym En1 Fk1 Att1 Ea Fa Aa Gen Sk Obj V_eq_dec Fk1_eq_dec
       Att1_eq_dec Sk_eq_dec T A s (t_gen g) = ev_ok c ->
     ev_trans2 V Ty Sym En1 Fk1 Att1 Eb Fb Ab Gen Sk Obj V_eq_dec Fk1_eq_dec
       Att1_eq_dec Sk_eq_dec T A r (t_gen w) = ev_ok c) ->
  forall t : q_term V Ty Sym Fk1 Att1 Obj, ecl_fkc_path P t ->
  exists t', Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls
      false f t = inl t' /\ ecl_fkc_path P' t' /\ forall c,
    ev_trans2 V Ty Sym En1 Fk1 Att1 Ea Fa Aa Gen Sk Obj V_eq_dec Fk1_eq_dec
      Att1_eq_dec Sk_eq_dec T A s t = ev_ok c ->
    ev_trans2 V Ty Sym En1 Fk1 Att1 Eb Fb Ab Gen Sk Obj V_eq_dec Fk1_eq_dec
      Att1_eq_dec Sk_eq_dec T A r t' = ev_ok c.
Proof.
  intros Hg t. induction t as [x|f0 args|a arg IH|k arg IH|g|s0|o ty];
    intros Hp; cbn in Hp; try contradiction.
  - destruct (IH Hp) as (a' & Eqa & Hpa & Hv). exists (t_fk k a').
    cbn [Spec.eval_query_comp.qc_rename]. rewrite Eqa.
    split; [reflexivity|]. split; [exact Hpa|].
    intros c Hc. exact (ecl_fkc_fk_step V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
      T A s r k arg a' c Hv Hc).
  - destruct (Hg g Hp) as (w & Ew & Hw & Hv). exists (t_gen w).
    cbn [Spec.eval_query_comp.qc_rename]. rewrite Ew.
    split; [reflexivity|]. split; [exact Hw|exact Hv].
Qed.

Section Ren.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}).
Context (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (A : talg V Ty Sym Sk Att1 Obj)
  (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
  (nm : nat -> V) (ps : list ((V * V) * (En1 + Ty)))
  (e : En3) (r : eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj)
  (v : V) (e' : En2) (bg : q_block V Ty En1 Sym Fk1 Att1 Obj).

Local Abbreviation ISO := (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps).
Local Abbreviation FB := (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps).
Local Abbreviation RV := (ecl_sub_row V_eq_dec En2_eq_dec Q1 ISO v e' r).

Hypothesis Hps : NoDup (map fst ps).
Hypothesis Hnd : NoDup (map fst FB).
Hypothesis Hfit : ecl_fits En1_eq_dec T FB e r.
Hypothesis Hbg : q_block_of En2_eq_dec Q1 e' = Some bg.
Hypothesis Hndg : NoDup (map fst (qb_from bg)).
Hypothesis HKv : forall u s, In ((v, u), s) ps <-> In (u, s) (qb_from bg).

Lemma ecl_pth_side_value_ren_gen g :
  In g (map fst (qb_gens_of (qb_from bg))) ->
  exists w, Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v g = Some w
    /\ In w (map fst FB) /\ forall c,
    ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
      Att1_eq_dec Sk_eq_dec T A RV (t_gen g) = ev_ok c ->
    ev_trans2 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk1_eq_dec
      Att1_eq_dec Sk_eq_dec T A r (t_gen w) = ev_ok c.
Proof.
  intro Hg. apply in_map_iff in Hg as ([g' en] & Eg & Hg). cbn in Eg. subst g'.
  apply Proofs.eval_comp_law_s_where_q_terms.ecl_s_where_q_gens_in in Hg.
  apply HKv in Hg.
  destruct (Proofs.eval_comp_law_s_split.ecs_pos_fwd _ _ _ nm V_eq_dec ps Hps v g
              (inl en) Hg) as (w & Hw & Ew).
  destruct (Proofs.eval_comp_law_s_where_q2.wq_cells V_eq_dec En1_eq_dec T FB e r
              Hnd Hfit w en Hw) as (m & Hm & _).
  exists w. split; [exact Ew|]. split; [exact (in_map fst _ _ Hw)|].
  intros c Hc. cbn [ev_trans2] in Hc |- *. unfold ev_cell in Hc |- *.
  rewrite Hm. unfold ecl_sub_row in Hc. rewrite Hbg in Hc. cbn [er_cells] in Hc.
  rewrite (Proofs.eval_comp_law_s_split.ecs_lookup_rev V_eq_dec g
    (inl (ecl_cell_at V_eq_dec (er_cells r)
       (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v g with
        | Some w0 => w0 | None => g end)) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) in Hc.
  - cbn [ev_of_option] in Hc. rewrite Ew in Hc. cbv beta iota in Hc.
    rewrite (Proofs.eval_comp_law_path_iface.ecl_pth_cell_at V_eq_dec _ w m Hm) in Hc.
    injection Hc as <-. reflexivity.
  - rewrite map_map. cbn. rewrite map_id. exact Hndg.
  - apply in_map_iff. exists g. split; [reflexivity|].
    apply HKv in Hg. exact (in_map fst _ _ Hg).
Qed.

Lemma ecl_pth_side_value_ren
    (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls) :
  (forall u w, Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u = Some w ->
     f u = inl w) ->
  forall (t : q_term V Ty Sym Fk1 Att1 Obj) c,
  ecl_fkc_path (fun g => In g (map fst (qb_gens_of (qb_from bg)))) t ->
  ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec
    Att1_eq_dec Sk_eq_dec T A RV t = ev_ok c ->
  exists x, Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
      Obj Cls false f t = inl x
    /\ ecl_fkc_path (fun g => In g (map fst FB)) x
    /\ ev_trans2 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec Fk1_eq_dec
         Att1_eq_dec Sk_eq_dec T A r x = ev_ok c.
Proof.
  intros Hf t c Hp Hc.
  destruct (ecl_pth_side_value_ren_fwd (Fa := Fk2) (Aa := Att2) (Fb := Fk3) (Ab := Att3)
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A f
    (fun g => In g (map fst (qb_gens_of (qb_from bg)))) (fun g => In g (map fst FB))
    RV r) with (t := t) as (x & Ex & Hx & Hv).
  - intros g Hg. destruct (ecl_pth_side_value_ren_gen g Hg) as (w & Ew & Hw & Hv).
    exists w. split; [exact (Hf g w Ew)|]. split; assumption.
  - exact Hp.
  - exists x. split; [exact Ex|]. split; [exact Hx|exact (Hv c Hc)].
Qed.

End Ren.

Print Assumptions ecl_pth_side_value_ren.
