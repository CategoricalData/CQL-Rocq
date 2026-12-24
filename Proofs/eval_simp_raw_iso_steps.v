(* Interface for piece eval-simp-raw-iso: the steps the four claims
   (esr_same_fks, esr_fwd_bwd_provable, esr_fwd_respects,
   esr_bwd_respects) are assembled from. Each step is a closed Prop
   stated here as a Definition; its proof is in its own file
   Proofs/eval_simp_raw_iso_step_<name>.v (step_fwd_sorts_proof is put
   together in Proofs/eval_simp_raw_iso.v). The assembly (how the claims
   follow from the steps) is Proofs/eval_simp_raw_iso_assembly.v.
   Statement: Spec/eval_simp_raw_iso.v (not edited).
   Generated from a template: the binder block
   and hypotheses of each claim-context step are copied verbatim from
   the claims, so a step's hypotheses are named as there
   (H_simp, H_raw,...). Each step takes only the hypotheses listed.
   Difficulty tags: "mechanical" = unfolding and list bookkeeping,
   "moderate" = one real invariant, "hard" = the provability work. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso.
From CqlCoq Require Spec.base_term Spec.base_instance Spec.base_transform
  Spec.base_transform_id_comp Spec.base_transform_check Spec.base_talg
  Spec.base_talg_simplify Spec.base_saturate Spec.base_saturate_correct
  Spec.base_decide Spec.base_decide_sound Spec.rel_query Spec.eval_inst
  Spec.eval_inst_simp Spec.eval_trans Spec.base_collage Spec.sigma_pointwise.
Set Warnings "-register-all".
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* A row all of whose cells are row numbers (inl), as the rows that
   eval_inst.ev_block lists are (it stops at type-sorted FROM
   variables). *)
Definition esr_row_inl {V Ty En2 Sym Fk1 Att1 Gen Sk Obj : Type}
    (r : Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  forall v c, In (v, c) (Spec.eval_inst.er_cells r) -> exists n, c = inl n.

(* ================================================================== *)
(* For esr_same_fks.                                                   *)
(* ================================================================== *)

(* step_fks_related -- mechanical.
   File: eval_simp_raw_iso_step_fks_related.v.
   The two runs list foreign-key values for the same rows and the same
   foreign keys, in the same order; a value of the raw run whose cells
   are all row numbers is also the value of the simplified run.
   Idea: unfold both runs as in esr_same_rows_proof (same ens, same
   rows, same ev_fks_from lists); per foreign key, eval_fk and eis_fk
   compute cells by ev_trans2 / eis_trans2 over the same FROM vars;
   an inl cell comes only from gen/sk cell reads and fk chains, which
   never read A or R, so ev_trans2 = ev_ok (inl n) gives
   eis_trans2 = ev_ok (inl n) (induction on the term, as
   Proofs/eval_inst_simp.v trans2_eq but without its no-defs
   hypothesis). Uses: ev_map facts of Proofs/eval_iso_invariance.v. *)
Definition step_fks_related : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj)),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    Forall2 (fun p1 p2 =>
        fst p1 = fst p2 /\
        Forall2 (fun kr1 kr2 =>
            fst kr1 = fst kr2 /\
            (esr_row_inl (snd kr1) -> snd kr1 = snd kr2))
          (snd p1) (snd p2))
      (Spec.eval_inst.evo_fks o1) (Spec.eval_inst.evo_fks o2).

(* step_fk_targets_inl -- mechanical.
   File: eval_simp_raw_iso_step_fk_targets_inl.v.
   Every foreign-key value of the raw run is a row of all row numbers.
   Idea: (k, y) in the fks of row r gives the equation
   t_fk k (t_gen r) = t_gen y in e1 (eval_row_eqs; eval_keep keeps it,
   the sides differ; combine loses nothing, evo_fks and evo_atts have
   the rows' length); H_closed makes y a generator of P1, i.e. a row
   of evo_ens o1; rows of ev_block hold only inl cells. *)
Definition step_fk_targets_inl : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj)),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    forall r kys k y,
      In (r, kys) (Spec.eval_inst.evo_fks o1) -> In (k, y) kys ->
      esr_row_inl y.

(* ================================================================== *)
(* For esr_bwd_respects.                                               *)
(* ================================================================== *)

(* step_bwd_apply_id -- mechanical (proved: eval_simp_raw_iso_step_bwd_apply_id.v).
   esr_bwd P2 P1 sends every term whose names are declared in P2 to
   itself. Idea: term induction; gens and nulls of P2 are looked up in
   the identity-shaped maps of esr_bwd. *)
Definition step_bwd_apply_id : Prop :=
  forall (V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (P2 P1 : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj)
         (t : Spec.base_term.term V Ty Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 t = true ->
    Spec.base_transform.tf_apply
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
      (esr_bwd P2 P1) t = inl t.

(* step_P2_closed -- moderate.
   File: eval_simp_raw_iso_step_P2_closed.v.
   P2 is closed. Idea: P2's generators are P1's (same rows); fk and att
   equations of P2 name generators only through rows that are also in
   P1's matching equations (step_fks_related, same att rows); talg
   equations of P2 and att values name only nulls kept by R: the
   simplification only ever puts in A-equation material (H_closed
   bounds A's equation nulls to talg_sks A) with removed nulls
   substituted away (Proofs/base_talg_simplify.v
   talg_simplify_removed_gone_proof, talg_simplify_partition_proof).
   Hint: state "every null in ts_defs ranges and in ts_talg R's eqs is
   in talg_sks (ts_talg R)" as a talg-level lemma by tsp_rounds_inv. *)
Definition step_P2_closed : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj)),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_simp *)
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_eqs2 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o2 = inl e2 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 = true.

(* step_bwd_provable -- hard.
   File: eval_simp_raw_iso_step_bwd_provable.v.
   Every equation of P2 is provable in P1. Idea: fk equations of P2 are
   equations of P1 (same fks, step_fks_related with
   step_fk_targets_inl): pv_ax. An att equation t_att a (t_gen x) =
   reprT v2 of P2 has v2 = ts_simpl D v1 for the raw value v1
   (eval_att / eis_att read A / R the same way, R's value is A's value
   simplified), and P1 has t_att a (t_gen x) = reprT v1: chain with
   reprT v1 = reprT (ts_simpl D v1) in P1. A talg equation of P2 is a
   rewritten A equation. Both need the talg-level fact
   "ts_simpl D t is provably equal to t in P1, for each definition
   y:= d of D, t_sk y = reprT d is provable in P1", by tsp_rounds_inv
   over the rounds (each definition comes from an A equation whose
   reprT is an equation of P1, or is identical; congruence by pv_sym,
   sorts by provable_well_sorted on H_sorted). *)
Definition step_bwd_provable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj)),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_simp *)
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_eqs2 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o2 = inl e2 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    (* H_sorted *)
    (forall e, In e (Spec.base_instance.inst_eqs P1) ->
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         En2_eq_dec P1 (Spec.base_instance.ieq_lhs e)
         (Spec.base_instance.ieq_rhs e)) ->
    forall e, In e (Spec.base_instance.inst_eqs P2) ->
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
        En2_eq_dec P1 (Spec.base_instance.ieq_lhs e)
        (Spec.base_instance.ieq_rhs e).

(* ================================================================== *)
(* For esr_fwd_bwd_provable.                                           *)
(* ================================================================== *)

(* step_sorted_closed -- moderate, generic.
   File: eval_simp_raw_iso_step_sorted_closed.v.
   A presentation whose equations are all provable is closed. Idea:
   provable_well_sorted (Proofs/base_decide_sound.v) gives both sides a
   sort in col_theory (inst_collage P); sort_of of t_gen r / t_sk y is
   Some only when r / y has an entry in the collage's gens / sks, i.e.
   in inst_gens P / inst_sks P; induction on the term (t_sym through
   its argument list). *)
Definition step_sorted_closed : Prop :=
  forall (V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (P : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    (forall e, In e (Spec.base_instance.inst_eqs P) ->
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         En2_eq_dec P (Spec.base_instance.ieq_lhs e)
         (Spec.base_instance.ieq_rhs e)) ->
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P = true.

(* step_fwd_img_names -- moderate.
   File: eval_simp_raw_iso_step_fwd_img_names.v.
   Every null image of F names only generators and nulls of P2.
   Idea: the image of y is reprT (ts_value R y): y itself when R keeps
   y (then y is in talg_sks (ts_talg R) = inst_sks P2), or reprT of
   y's definition, whose nulls are kept (the talg-level lemma of
   step_P2_closed); reprT of a talg term has no generators. *)
Definition step_fwd_img_names : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj))
         (F : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1)
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_simp *)
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_eqs2 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o2 = inl e2 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    (* H_fwd *)
    esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
    forall y u,
      Spec.base_transform.tf_sk_img ygen_dec F y = Some u ->
      esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P2 u = true.

(* step_fwd_img_provable -- hard.
   File: eval_simp_raw_iso_step_fwd_img_provable.v.
   Every null image of F is provably equal in P1 to the null. Idea:
   kept null: pv_refl (its sort from the collage's sks entry); removed
   null y:= d: the talg-level fact of step_bwd_provable
   (t_sk y = reprT d provable in P1), turned with pv_symm. *)
Definition step_fwd_img_provable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj))
         (F : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1)
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_simp *)
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_eqs2 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o2 = inl e2 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    (* H_sorted *)
    (forall e, In e (Spec.base_instance.inst_eqs P1) ->
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         En2_eq_dec P1 (Spec.base_instance.ieq_lhs e)
         (Spec.base_instance.ieq_rhs e)) ->
    (* H_fwd *)
    esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
    forall y ty u,
      In (y, ty) (Spec.base_instance.inst_sks P1) ->
      Spec.base_transform.tf_sk_img ygen_dec F y = Some u ->
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
        En2_eq_dec P1 u (Spec.base_term.t_sk y).

(* ================================================================== *)
(* For esr_fwd_respects.                                               *)
(* ================================================================== *)

(* step_fwd_images -- moderate.
   File: eval_simp_raw_iso_step_fwd_images.v.
   F carries each equation of P1 to an equation of P2 (either way
   round) or to two identical terms. Idea: F is the identity on
   generators and sends reprT t to reprT (ts_simpl D t) for t naming
   only nulls of P1 (H_closed; every such null has a value since F
   was built). fk equations: identical in P2 (step_fks_related,
   step_fk_targets_inl). att equations: eis_att's value is eval_att's
   simplified by D. talg equations a = b of A: after simplification
   either ts_simpl D a = ts_simpl D b (images identical) or
   (ts_simpl D a, ts_simpl D b) or its swap is an equation of
   ts_talg R (each round rewrites the current equations with the
   whole substitution; ts_simpl with the final D is idempotent and
   absorbs earlier ones), which eval_inst_eqs o2 lists unless the
   two reprTs are identical. *)
Definition step_fwd_images : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj))
         (F : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1)
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_simp *)
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_eqs2 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o2 = inl e2 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    (* H_fwd *)
    esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
    forall e, In e (Spec.base_instance.inst_eqs P1) ->
      exists l r,
        Spec.base_transform_check.tfc_images row_dec ygen_dec F e l r /\
        (In (Spec.base_instance.Build_inst_eq l r)
            (Spec.base_instance.inst_eqs P2) \/
         In (Spec.base_instance.Build_inst_eq r l)
            (Spec.base_instance.inst_eqs P2) \/
         l = r).

(* step_fwd_sorts -- hard.
   File: eval_simp_raw_iso_step_fwd_sorts.v.
   The two images of an equation of P1 have one sort in P2's theory
   with their external values declared. Idea: the sides have one sort
   in P1 (provable_well_sorted on H_sorted); F keeps generators (same
   gens, same schema, so same entries) and sends a kept null to itself
   (same type: talg_sks (ts_talg R) is a sublist of talg_sks A) and a
   removed null y: ty to reprT d where d has sort ty in P1 and names
   only kept nulls; values occurring in d occur in the image, so they
   are declared by the added list (sort inl ty either way: the key
   h_obj o ty carries ty). Induction on the term with sort_of. *)
Definition step_fwd_sorts : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (reduction : Z)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (o1 o2 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen Sk Obj)
         (e1 e2 : list (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2
                    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                    (Spec.base_talg.talg_gen Sk Att1) Obj))
         (F : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1)
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                (Spec.base_talg.talg_gen Sk Att1) Obj),
    let row_dec := Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec
                     En2_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                     Sk_eq_dec Obj_eq_dec in
    let ygen_dec := Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec in
    let P1 := Spec.eval_trans.eval_inst_pres Q o1 e1 in
    let P2 := Spec.eval_trans.eval_inst_pres Q o2 e2 in
    (* H_simp *)
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att1_eq_dec Sk_eq_dec Obj_eq_dec A reduction
      = Spec.base_talg_simplify.ts_ok R ->
    (* H_raw *)
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    (* H_srun *)
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_eqs2 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o2 = inl e2 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    (* H_sorted *)
    (forall e, In e (Spec.base_instance.inst_eqs P1) ->
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         En2_eq_dec P1 (Spec.base_instance.ieq_lhs e)
         (Spec.base_instance.ieq_rhs e)) ->
    (* H_fwd *)
    esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
    forall e l r,
      In e (Spec.base_instance.inst_eqs P1) ->
      Spec.base_transform_check.tfc_images row_dec ygen_dec F e l r ->
      exists s,
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec
          (Spec.sigma_pointwise.with_lits
             (Spec.base_saturate_correct.col_theory
                (Spec.base_collage.inst_collage P2))
             (Spec.base_collage.term_objs l ++ Spec.base_collage.term_objs r))
          [] l = Some s /\
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec
          (Spec.sigma_pointwise.with_lits
             (Spec.base_saturate_correct.col_theory
                (Spec.base_collage.inst_collage P2))
             (Spec.base_collage.term_objs l ++ Spec.base_collage.term_objs r))
          [] r = Some s.
