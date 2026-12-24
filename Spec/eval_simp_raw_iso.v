(* Piece eval-simp-raw-iso: the presentation of eval_Q(I) that
   eval_inst_simp.v computes (I's type algebra simplified) and the one
   eval_inst.v computes (I's type algebra A as it is) present the same
   instance, by an explicit isomorphism that is the identity on rows.
   Given a query Q: S -> T, I's tables T, I's type algebra A, I's
   decider q, a talg_reduction value `reduction`, and the result R of
   simplifying A (base_talg_simplify.talg_simplify A reduction = ts_ok R):
     o1 = eval_inst Q T A q           (the raw run)
     o2 = eval_inst_simp Q T R q      (the run through R)
     P1 = eval_inst_pres Q o1 e1, e1 = eval_inst_eqs o1
     P2 = eval_inst_pres Q o2 e2, e2 = eval_inst_eqs o2.
   Defined here, both computable:
     esr_fwd R P1 P2: P1 -> P2, a transform or an error value: each row
       (generator) goes to itself; each labelled null y of P1 (a
       generator of A) goes to the reprT of its value through R, which
       is its definition when R removed it and y itself when it remains
       (the value eval_inst_simp.v reads, base_talg_simplify.ts_value);
     esr_bwd P2 P1: P2 -> P1, a transform: each row goes to itself and
       each labelled null of P2 (a generator that remains in R) to
       itself;
     esr_closed P: bool, every generator and labelled null that an
       equation of P mentions is declared in P;
     esr_lit_provable P t u: Prop, t and u are provably equal in P's
       theory with the external values of t and u declared (each with
       its own type tag), as CQL's decider declares them when it is
       asked t = u (KBtoDP.dealWithNew); read through the sigma_pointwise.lit_provable.
   Stated here (no proofs): both runs give the same rows; with P1
   closed, the same foreign-key images; esr_fwd builds and is the
   identity on rows; esr_bwd then esr_fwd composes (tf_comp) to the
   identity of P2 exactly (tf_same); esr_fwd then esr_bwd composes to a
   transform of P1 that is the identity on rows and sends each null to
   a term provably equal to it in P1; esr_bwd respects the equations of
   P2 up to provable equality of P1
   (base_saturate_correct.pres_provable); esr_fwd respects the
   equations of P1 up to provable equality of P2 with the values of
   each judged pair declared (esr_lit_provable), because P2's theory
   can lack a symbol for an external value that only removed equations
   held. eval_simp_raw_iso bundles them.
   Not here: anything about how R is computed (base_talg_simplify.v);
   which presentation eval-unit and eval-counit use; deciders. *)

From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_instance Spec.base_transform
  Spec.base_transform_id_comp Spec.base_transform_check Spec.base_talg
  Spec.base_talg_simplify Spec.base_saturate Spec.base_saturate_correct
  Spec.base_decide Spec.rel_query Spec.eval_inst Spec.eval_inst_simp
  Spec.eval_trans Spec.base_collage Spec.sigma_pointwise.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Why esr_fwd has no answer.                                          *)
(* ------------------------------------------------------------------ *)

(* esr_no_value y      the simplification gives the labelled null y no
                       value (ts_value is None: y was neither removed
                       nor kept)
   esr_variable y b    the reprT of y's value met the variable b
                       (eval_trans.eval_reprT gives inr b) *)
Inductive esr_error (V Ty Sym Sk Att Obj : Type) : Type :=
| esr_no_value (y : Spec.base_talg.talg_gen Sk Att)
| esr_variable (y : Spec.base_talg.talg_gen Sk Att)
               (b : Spec.base_talg.talg_term V Ty Sym Sk Att Obj).

Arguments esr_no_value {V Ty Sym Sk Att Obj} y.
Arguments esr_variable {V Ty Sym Sk Att Obj} y b.

Section SimpRawIso.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation row :=
    (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation rtm :=
    (Spec.base_term.term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation pres :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation tf :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 row ygen row ygen Obj).
  Local Abbreviation simp :=
    (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation err := (esr_error V Ty Sym Sk Att1 Obj).

  (* The decisions of equality on rows and on type-algebra generators
     that eval_trans.v uses for eval_Q(I)'s presentation. *)
  Local Abbreviation row_dec :=
    (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ygen_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).

  (* The image of the labelled null y under esr_fwd: the reprT
     (eval_trans.eval_reprT, as in eval_Q(I)'s equations) of y's value
     through R (base_talg_simplify.ts_value: y's definition in ts_defs R
     when R removed y, y itself when it remains in ts_talg R). *)
  Definition esr_sk_image (R : simp) (y : ygen) : rtm + err :=
    match Spec.base_talg_simplify.ts_value Att1_eq_dec Sk_eq_dec R y with
    | None => inr (esr_no_value y)
    | Some v =>
        match (Spec.eval_trans.eval_reprT v : rtm + ttm) with
        | inr b => inr (esr_variable y b)
        | inl u => inl u
        end
    end.

  (* The images of the labelled nulls ss (each with its type), in
     order; the first failure is passed on. *)
  Fixpoint esr_sk_images (R : simp) (ss : list (ygen * Ty))
      : list (ygen * rtm) + err :=
    match ss with
    | [] => inl []
    | (y, _) :: ss' =>
        match esr_sk_image R y with
        | inr e => inr e
        | inl u =>
            match esr_sk_images R ss' with
            | inr e => inr e
            | inl l => inl ((y, u) :: l)
            end
        end
    end.

  (* The transform P1 -> P2 (raw to simplified): one entry per
     generator of P1, in P1's order, with image the generator itself;
     one entry per labelled null of P1, in P1's order, with image
     esr_sk_image. *)
  Definition esr_fwd (R : simp) (P1 P2 : pres) : tf + err :=
    match esr_sk_images R (Spec.base_instance.inst_sks P1) with
    | inr e => inr e
    | inl ss =>
        inl (Spec.base_transform.Build_transform P1 P2
               (map (fun p : row * En2 => (fst p, Spec.base_term.t_gen (fst p)))
                    (Spec.base_instance.inst_gens P1))
               ss)
    end.

  (* The transform P2 -> P1 (simplified to raw): one entry per
     generator of P2, in P2's order, with image the generator itself;
     one entry per labelled null of P2, in P2's order, with image the
     labelled null itself. *)
  Definition esr_bwd (P2 P1 : pres) : tf :=
    Spec.base_transform.Build_transform P2 P1
      (map (fun p : row * En2 => (fst p, Spec.base_term.t_gen (fst p)))
           (Spec.base_instance.inst_gens P2))
      (map (fun p : ygen * Ty => (fst p, Spec.base_term.t_sk (fst p)))
           (Spec.base_instance.inst_sks P2)).

  (* Is the row r a generator of P? *)
  Definition esr_has_gen (P : pres) (r : row) : bool :=
    existsb (fun p : row * En2 => if row_dec r (fst p) then true else false)
            (Spec.base_instance.inst_gens P).

  (* Is y a labelled null of P? *)
  Definition esr_has_sk (P : pres) (y : ygen) : bool :=
    existsb (fun p : ygen * Ty => if ygen_dec y (fst p) then true else false)
            (Spec.base_instance.inst_sks P).

  (* Every generator and labelled null in t is declared in P. A
     variable and an external value hold none. *)
  Fixpoint esr_names_ok (P : pres) (t : rtm) {struct t} : bool :=
    match t with
    | Spec.base_term.t_var _ => true
    | Spec.base_term.t_sym _ args =>
        let fix go (ts : list rtm) : bool :=
          match ts with
          | [] => true
          | u :: us => esr_names_ok P u && go us
          end in
        go args
    | Spec.base_term.t_att _ u => esr_names_ok P u
    | Spec.base_term.t_fk _ u => esr_names_ok P u
    | Spec.base_term.t_gen r => esr_has_gen P r
    | Spec.base_term.t_sk y => esr_has_sk P y
    | Spec.base_term.t_obj _ _ => true
    end.

  (* P is closed: both sides of every equation of P mention only
     generators and labelled nulls declared in P. *)
  Definition esr_closed (P : pres) : bool :=
    forallb (fun e => esr_names_ok P (Spec.base_instance.ieq_lhs e)
                      && esr_names_ok P (Spec.base_instance.ieq_rhs e))
            (Spec.base_instance.inst_eqs P).

End SimpRawIso.

Arguments esr_sk_image {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  Att1_eq_dec Sk_eq_dec R y.
Arguments esr_sk_images {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  Att1_eq_dec Sk_eq_dec R ss.
Arguments esr_fwd {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  Att1_eq_dec Sk_eq_dec R P1 P2.
Arguments esr_bwd {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} P2 P1.
Arguments esr_has_gen {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec P r.
Arguments esr_has_sk {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  Att1_eq_dec Sk_eq_dec P y.
Arguments esr_names_ok {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec P t.
Arguments esr_closed {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec P.

(* t and u are provably equal in the presentation P, in the empty
   context, in P's theory (col_theory (inst_collage P), the theory
   pres_provable reads) with the external values of t and u declared:
   some list of values, each one of the values that occur in t or u
   with its own type tag, is added to the symbol table
   (sigma_pointwise.with_lits, through sigma_pointwise.lit_provable).
   CQL: KBtoDP.eq calls dealWithNew on both sides of the question,
   which adds o: [] -> ty for each value (o, ty) of the side that has
   no symbol yet, with no class test (default
   prover_allow_fresh_constants = true). A value already in P's
   theory keeps the sort it has there (inl ty either way). *)
Definition esr_lit_provable {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (t u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory
       (Spec.base_collage.inst_collage P))
    (fun p : Obj * Ty =>
       In p (Spec.base_collage.term_objs t ++ Spec.base_collage.term_objs u))
    [] t u.

(* ------------------------------------------------------------------ *)
(* The claims.                                                         *)
(* ------------------------------------------------------------------ *)

(* Every claim below is about one input: a query Q, I's tables T, I's
   type algebra A, I's decider q, a talg_reduction value `reduction`
   and the simplification R of A; o1 and o2 are the raw and the
   simplified runs, e1 and e2 their equations, P1 and P2 their
   presentations. The hypotheses, each marked with its name:
     H_simp    R is what simplifying A with `reduction` gives;
     H_raw     eval_inst on A finishes with o1;
     H_srun    eval_inst_simp through R finishes with o2;
     H_eqs1    o1's equations are e1 (eval_trans.eval_inst_eqs);
     H_eqs2    o2's equations are e2;
     H_closed  P1 is closed (esr_closed);
     H_sorted  every equation of P1 is provable in P1 (so its two sides
               have one sort; pres_provable's rules ask for sorts);
     H_fwd     esr_fwd gave the transform F.
   Each claim takes only the hypotheses it needs. *)

(* Both runs give the same rows: the same target entities, FROM
   variables and rows, in the same order (so P1 and P2 have the same
   generators, eval_trans.eval_inst_gens). *)
Definition esr_same_rows : Prop :=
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
    Spec.eval_inst.evo_ens o1 = Spec.eval_inst.evo_ens o2.

(* With P1 closed, both runs send every row along every target foreign
   key to the same row. *)
Definition esr_same_fks : Prop :=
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
    (* H_eqs1 *)
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    (* H_closed *)
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P1 = true ->
    Spec.eval_inst.evo_fks o1 = Spec.eval_inst.evo_fks o2.

(* esr_fwd gives a transform (no error value), and it is the identity
   on rows: every generator of P1 goes to itself. *)
Definition esr_fwd_builds : Prop :=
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
    exists F,
      esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F /\
      (forall r en, In (r, en) (Spec.base_instance.inst_gens P1) ->
         Spec.base_transform.tf_gen_img row_dec F r
         = Some (Spec.base_term.t_gen r)).

(* esr_bwd P2 P1, then esr_fwd: the composite (tf_comp, the middle
   instances compared by PE_eq_dec) exists and is the identity of P2
   (tf_same with tf_id P2). *)
Definition esr_bwd_fwd_id : Prop :=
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
                (Spec.base_talg.talg_gen Sk Att1) Obj)
         (PE_eq_dec : forall I J : Spec.base_instance.inst_pres V Ty En2 Sym
                        Fk2 Att2
                        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                        (Spec.base_talg.talg_gen Sk Att1) Obj,
                      {I = J} + {I <> J}),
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
    (* H_fwd *)
    esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
    exists C,
      Spec.base_transform_id_comp.tf_comp row_dec ygen_dec row_dec ygen_dec
        PE_eq_dec (esr_bwd P2 P1) F = inl C /\
      Spec.base_transform_id_comp.tf_same row_dec ygen_dec C
        (Spec.base_transform_id_comp.tf_id P2).

(* esr_fwd, then esr_bwd P2 P1: the composite exists, goes from P1 to
   P1, is the identity on rows, and sends every labelled null y of P1
   to a term provably equal to y in P1. *)
Definition esr_fwd_bwd_provable : Prop :=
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
                (Spec.base_talg.talg_gen Sk Att1) Obj)
         (PE_eq_dec : forall I J : Spec.base_instance.inst_pres V Ty En2 Sym
                        Fk2 Att2
                        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                        (Spec.base_talg.talg_gen Sk Att1) Obj,
                      {I = J} + {I <> J}),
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
    (* H_sorted *)
    (forall e, In e (Spec.base_instance.inst_eqs P1) ->
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         En2_eq_dec P1 (Spec.base_instance.ieq_lhs e)
         (Spec.base_instance.ieq_rhs e)) ->
    (* H_fwd *)
    esr_fwd Att1_eq_dec Sk_eq_dec R P1 P2 = inl F ->
    exists C,
      Spec.base_transform_id_comp.tf_comp row_dec ygen_dec row_dec ygen_dec
        PE_eq_dec F (esr_bwd P2 P1) = inl C /\
      Spec.base_transform.tf_src C = P1 /\
      Spec.base_transform.tf_dst C = P1 /\
      (forall r en, In (r, en) (Spec.base_instance.inst_gens P1) ->
         Spec.base_transform.tf_gen_img row_dec C r
         = Some (Spec.base_term.t_gen r)) /\
      (forall y ty, In (y, ty) (Spec.base_instance.inst_sks P1) ->
         exists u,
           Spec.base_transform.tf_sk_img ygen_dec C y = Some u /\
           Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
             En2_eq_dec P1 u (Spec.base_term.t_sk y)).

(* esr_fwd respects the equations of P1 up to provable equality in
   P2: every equation of P1 carries over to two terms l, r
   (base_transform_check.tf_respects_eqs) that are provably equal in
   P2's theory with the external values of l and r declared
   (esr_lit_provable). *)
Definition esr_fwd_respects : Prop :=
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
    Spec.base_transform_check.tf_respects_eqs row_dec ygen_dec
      (esr_lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec row_dec ygen_dec Obj_eq_dec En2_eq_dec P2)
      F.

(* esr_bwd P2 P1 respects the equations of P2 up to provable equality
   in P1. *)
Definition esr_bwd_respects : Prop :=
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
    Spec.base_transform_check.tf_respects_eqs row_dec ygen_dec
      (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec
         En2_eq_dec P1)
      (esr_bwd P2 P1).

(* The whole piece. *)
Definition eval_simp_raw_iso : Prop :=
  esr_same_rows /\ esr_same_fks /\ esr_fwd_builds /\ esr_bwd_fwd_id /\
  esr_fwd_bwd_provable /\ esr_fwd_respects /\ esr_bwd_respects.
