(* Piece eval-trans-types: Eval of a transform is the identity on the
   type side (paper U o Gamma_M = U on morphisms).
   Paper: the triangle U o Gamma_M = U (8-double_cat.tex lines 101-121),
   U being restriction along the inclusion of the type side (lines
   190-192), a functor, so it also acts on transforms; the object half
   is eq:Gamma_preserves_types (line 110).
   Lean: gammaTypeIso, "Paper (38), natural in J" (S8_5.lean line 93):
   the morphism half is its naturality in J.
   CQL: EvalTransform.sks, `(sk1, t) ->
   h.dst().algebra().intoY(h.reprT(sk1)).convert()`, with
   Transform.reprT(y1) = trans(src().reprT(Term.Sk(y1))): the image of
   a null of eval_Q(I1) is what h does to that element of I1's type
   algebra, read in I2's type algebra.

   h on the type side (ett_type_term, ett_type_map): an element t of
   I1's type algebra goes to I1's representative of t (ev_reprT), then
   through h (tf_apply), then is read in I2's type algebra (ev_intoY).
   This is CQL's Transform.reprT followed by dst().algebra().intoY; it
   reads h, I1 and I2 only, never a query.

   For runs of the eval on transforms (Spec.eval_trans) that
   finish with a result o:
     eval_trans_types_talg    the type algebras of eval_Q(I1) and
                              eval_Q(I2) are those of I1 and I2;
     eval_trans_types_keys    the null map of o is listed on exactly
                              the nulls of eval_Q(I1), in their order;
     eval_trans_types_sks     the null map of o is h on the type side
                              (ett_type_map), each value cast by
                              et_convert, and h on the type side
                              finishes;
     eval_trans_types_query_free
                              two finished runs on the same h, tables
                              and type algebras, with any two queries
                              and deciders, have the same null map;
     eval_trans_types_nulls   every labelled null in an image of a null
                              is a generator of eval_Q(I2)'s type
                              algebra;
     eval_trans_types_checked a run of eval_trans_checked that answers
                              eta_ok o is a finished run of eval_trans
                              with the same o, so the five laws hold for
                              checked runs too.
   Equality, not isomorphism (paper and CQL).
   Not here: runs that stop; the row half (eto_gens); the definition of
   eval on transforms and its checks (eval-trans, eval-trans-check);
   the functor laws (eval-functor); js.reduce.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_talg
  Spec.base_saturate Spec.base_decide Spec.base_transform Spec.rel_query
  Spec.eval_inst Spec.eval_trans.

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
(* The labelled nulls occurring in a term.                             *)
(* ------------------------------------------------------------------ *)

(* Every labelled null of t, left to right, with repeats; it goes down
   every function symbol, attribute and foreign key. *)
Fixpoint ett_nulls {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) {struct t}
    : list Sk :=
  match t with
  | Spec.base_term.t_sk s => [s]
  | Spec.base_term.t_sym _ args =>
      let fix go (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
          : list Sk :=
        match ts with
        | [] => []
        | u :: us => ett_nulls u ++ go us
        end in
      go args
  | Spec.base_term.t_att _ arg => ett_nulls arg
  | Spec.base_term.t_fk _ arg => ett_nulls arg
  | Spec.base_term.t_var _ => []
  | Spec.base_term.t_gen _ => []
  | Spec.base_term.t_obj _ _ => []
  end.

(* ------------------------------------------------------------------ *)
(* h on the type side.                                                 *)
(* ------------------------------------------------------------------ *)

Section TypeSide.

  (* The type arguments of Spec.eval_trans: V, Ty, Sym, Obj shared;
     En1, Fk1, Att1 of Q's source schema (the schema of h's instances);
     En2, Fk2, Att2 of Q's target schema (they appear only in the run
     type shared with eval_trans); Gen1, Sk1 of I1 (h's source); Gen2,
     Sk2 of I2 (h's target). *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (Spec.eval_trans.eval_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen1 Sk1 Gen2 Sk2 Obj A).
  Local Abbreviation tr :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation ttm1 := (Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation ttm2 := (Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation ygen1 := (Spec.base_talg.talg_gen Sk1 Att1).

  (* What h does to the element t of I1's type algebra, as an element
     of I2's type algebra: I1's representative of t (T1, I1's tables;
     CQL src().reprT), translated by h (CQL Transform.trans), read in
     I2's type algebra A2 with I2's tables T2 (CQL
     h.dst().algebra().intoY). A step that fails stops with the reason
     Spec.eval_trans uses for it: ets_src, ets_missing, ets_dst. *)
  Definition ett_type_term (h : tr) (T1 : tables1) (T2 : tables2) (A2 : ta2)
      (t : ttm1) : run ttm2 :=
    match Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            Gen1 Sk1 Obj T1 t with
    | Spec.eval_inst.ev_stop w =>
        Spec.eval_trans.etr_stop (Spec.eval_trans.ets_src w)
    | Spec.eval_inst.ev_ok a =>
        match Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h a with
        | inr m => Spec.eval_trans.etr_stop (Spec.eval_trans.ets_missing m)
        | inl b =>
            match Spec.eval_inst.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen2 Sk2 Obj Fk1_eq_dec Att1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    T2 A2 b with
            | Spec.eval_inst.ev_stop w =>
                Spec.eval_trans.etr_stop (Spec.eval_trans.ets_dst w)
            | Spec.eval_inst.ev_ok v => Spec.eval_trans.etr_ok v
            end
        end
    end.

  (* h on the generators of I1's type algebra A1: for every entry
     (y, its type) of A1's generators, in order, the pair (y, what h
     does to y). The first step that fails is reported. *)
  Definition ett_type_map (h : tr) (T1 : tables1) (T2 : tables2)
      (A1 : ta1) (A2 : ta2) : run (list (ygen1 * ttm2)) :=
    Spec.eval_trans.et_map
      (fun p : ygen1 * Ty =>
         match ett_type_term h T1 T2 A2 (Spec.base_term.t_sk (fst p)) with
         | Spec.eval_trans.etr_stop w => Spec.eval_trans.etr_stop w
         | Spec.eval_trans.etr_ok v => Spec.eval_trans.etr_ok (fst p, v)
         end)
      (Spec.base_talg.talg_sks A1).

End TypeSide.

(* ------------------------------------------------------------------ *)
(* The laws.                                                           *)
(* ------------------------------------------------------------------ *)

(* (1) When eval of Q on h: I1 -> I2 finishes with o (T1, A1, q1 the
   tables, type algebra and decider of I1; T2, A2, q2 those of I2), the
   type algebra of its source eval_Q(I1) is A1 and that of its target
   eval_Q(I2) is A2: the result transform runs between instances whose
   type side is that of h's ends. No condition beyond the run
   finishing. *)
Definition eval_trans_types_talg : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.etr_ok o ->
    Spec.eval_inst.evo_talg (Spec.eval_trans.eto_src o) = A1
    /\ Spec.eval_inst.evo_talg (Spec.eval_trans.eto_dst o) = A2.

(* (2) When eval of Q on h finishes with o, its null map is listed on
   exactly the labelled nulls of eval_Q(I1) (the generators of
   eval_Q(I1)'s type algebra), once per entry, in the same order. No
   condition beyond the run finishing. *)
Definition eval_trans_types_keys : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.etr_ok o ->
    map fst (Spec.eval_trans.eto_sks o)
    = map fst (Spec.base_talg.talg_sks
                 (Spec.eval_inst.evo_talg (Spec.eval_trans.eto_src o))).

(* (3) The morphism half of U o Gamma = U. When eval of Q on h finishes
   with o, h on the type side (ett_type_map on A1's generators, read in
   A2) finishes with a list u, and the null map of o is u with each
   value cast into eval_Q(I2)'s presentation (Spec.eval_trans.et_convert,
   CQL's convert()): the same keys in the same order, and for each key
   the value h gives it. No condition beyond the run finishing. *)
Definition eval_trans_types_sks : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.etr_ok o ->
    exists u : list (Spec.base_talg.talg_gen Sk1 Att1
                     * Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj),
      ett_type_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
        h T1 T2 A1 A2
      = Spec.eval_trans.etr_ok u
      /\ Spec.eval_trans.eto_sks o
         = map (fun p => (fst p,
                          Spec.eval_trans.et_convert V Ty Sym Fk1 Att1 En2 Fk2
                            Att2 Gen2 Sk2 Obj (snd p)))
               u.

(* (4) The null map does not depend on the query: two finished runs of
   eval on the same h, with the same tables and type algebras of I1 and
   I2, for any queries Q, Q' (between the same kinds of schema) and any
   deciders, have the same null map. No condition beyond both runs
   finishing. *)
Definition eval_trans_types_query_free : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Q Q' : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 q1' : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 q2' : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (o o' : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.etr_ok o ->
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q' h T1 A1 q1' T2 A2 q2'
    = Spec.eval_trans.etr_ok o' ->
    Spec.eval_trans.eto_sks o = Spec.eval_trans.eto_sks o'.

(* (5) When eval of Q on h finishes with o, every labelled null
   occurring in the image of any null of eval_Q(I1) is a generator of
   the type algebra of eval_Q(I2), with some type: the null map lands
   in the type side of the target. No condition beyond the run
   finishing. *)
Definition eval_trans_types_nulls : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (y : Spec.base_talg.talg_gen Sk1 Att1)
         (t : Spec.base_term.term V Ty Sym Fk2 Att2
                (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen2 Sk2 Obj)
                (Spec.base_talg.talg_gen Sk2 Att1) Obj)
         (g : Spec.base_talg.talg_gen Sk2 Att1),
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.etr_ok o ->
    In (y, t) (Spec.eval_trans.eto_sks o) ->
    In g (ett_nulls t) ->
    exists ty, In (g, ty) (Spec.base_talg.talg_sks
                             (Spec.eval_inst.evo_talg (Spec.eval_trans.eto_dst o))).

(* (6) A checked run that answers eta_ok o is a finished run of
   eval_trans with the same o (eval_trans_checked only checks what
   eval_trans built), so (1)-(5) apply to it. No condition beyond the
   checked run answering eta_ok. *)
Definition eval_trans_types_checked : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (T1 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (A1 : Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj)
         (q1 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
         (T2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (A2 : Spec.base_talg.talg V Ty Sym Sk2 Att1 Obj)
         (q2 : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (o : Spec.eval_trans.eval_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.eval_trans.eval_trans_checked V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec Cls java_tys obj_test
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.eta_ok o ->
    Spec.eval_trans.eval_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Q h T1 A1 q1 T2 A2 q2
    = Spec.eval_trans.etr_ok o.
