(* Piece eval-inst-simp: Eval of a query on an instance whose type
   algebra has been simplified (base_talg_simplify.v).
   Given a query Q: S -> T (rel_query.v) and an instance I on S, given
   as the tables entity-side saturation made for it (base_saturate.v),
   the result R of simplifying its type algebra (base_talg_simplify.v:
   the type algebra that remains, ts_talg R, and the definitions of the
   generators removed, ts_defs R) and its decider q (base_decide.v),
   compute eval_Q(I) on T exactly as eval_inst.v does, except where a
   value of I is read:
     - every attribute value x.a and every labelled-null value s of I is
       read through the simplification: its definition when it was
       removed, the generator itself when it remains (CQL:
       I.algebra().att(a, x) and I.algebra().sk(s), which for a literal
       instance are InitialAlgebra.reprT0 = talg.simpl(Term.Sk(y));
       base_talg_simplify.ts_att_value / ts_sk_value). These reads are
       in I's intoY (attribute values of the result, and the result's
       decider on type-sort questions) and in the attribute case of
       trans2 (images of target foreign keys);
     - the type algebra of the result is ts_talg R (CQL:
       EvalAlgebra.talg0 = I.algebra().talg(), which for a literal
       instance is talg.talg.out).
   Everything that reads no value is the eval_inst.v, used as it
   is: the rows of each target entity and their WHERE checks (ev_ens,
   which asks q on terms over S), reading a query term in a row
   (ev_trans1x), I's representatives and I's reprT (ev_reprT).
   So a null that the simplification defined away still has a value
   (its definition), where eval_inst.v, given ts_talg R, would stop.
   Every lookup that can fail gives an error value, never a made-up
   answer. Nothing here loops: every recursion is structural and every
   loop is over a finite list. The one place a run may not finish is a
   WHERE question q does not decide (as in eval_inst.v).
   Not here: computing R from I (base_talg_simplify.talg_simplify_inst,
   with its equation order and talg_reduction); everything eval_inst.v
   leaves out (eval-inst-check, eval-tydom, the SQL route, aggregation,
   join reordering, js.reduce, the result's presentation); typing
   claims about this function.
   base_talg_simplify.v is used as drafted.
   Sources: CQL EvalAlgebra.att / trans2 / talg0, Algebra.intoY,
   InitialAlgebra.att / sk / reprT0 / talg0, TalgSimplifier.simpl;
   eval_inst.v; base_talg_simplify.v.*)

From Stdlib Require Import List String PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst.
From CqlCoq Require Spec.base_talg_simplify.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section EvalSimp.

  (* The same type and equality arguments as eval_inst.v. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation qry :=
    (query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation simp :=
    (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation qfn := (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation cell := (eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).

  (* The parts of eval_inst.v that read no value of I. *)
  Local Abbreviation cell_of :=
    (Spec.eval_inst.ev_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec).
  Local Abbreviation reprT :=
    (Spec.eval_inst.ev_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation mem :=
    (Spec.eval_inst.ev_mem V V_eq_dec).
  Local Abbreviation trans1x :=
    (Spec.eval_inst.ev_trans1x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec).
  Local Abbreviation ens :=
    (Spec.eval_inst.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       V_eq_dec En1_eq_dec En2_eq_dec).
  Local Abbreviation fks_from :=
    (Spec.eval_inst.ev_fks_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
       En2_eq_dec).
  Local Abbreviation atts_from :=
    (Spec.eval_inst.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
       En2_eq_dec).
  Local Abbreviation at_type :=
    (Spec.eval_inst.eval_at_type V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation row_eqb :=
    (Spec.eval_inst.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* I's values, read through the simplification.                     *)
  (* ---------------------------------------------------------------- *)

  (* The value of attribute a at row x of I: its definition when x.a
     was removed, x.a when it remains; neither: stop.  CQL:
     I.algebra().att(a, x) = reprT0(inRight(x, a)) =
     talg.simpl(Term.Sk(inRight(x, a))). *)
  Definition eis_att_value (R : simp) (x : nat) (a : Att1) : run ttm :=
    ev_of_option
      (Spec.base_talg_simplify.ts_att_value Att1_eq_dec Sk_eq_dec R x a)
      (es_no_att_value x a).

  (* The value of the labelled null s of I: its definition when s was
     removed, s when it remains; neither: stop.  CQL:
     I.algebra().sk(s) = reprT0(inLeft(s)). *)
  Definition eis_sk_value (R : simp) (s : Sk) : run ttm :=
    ev_of_option
      (Spec.base_talg_simplify.ts_sk_value Att1_eq_dec Sk_eq_dec R s)
      (es_no_sk_value s).

  (* CQL: I.algebra().intoY on a term over S of type sort, as
     eval_inst.ev_intoY, with the values above: an external value stays;
     a typeside symbol is kept, its arguments done left to right; a
     labelled null s is I's value of s; an attribute a of an entity term
     is I's value of a at the row of that term (intoX = nf,
     base_talg.talg_nf); a variable stays. A generator or a foreign key:
     CQL throws. *)
  Fixpoint eis_intoY (T : tables) (R : simp) (t : tm) {struct t} : run ttm :=
    match t with
    | t_obj o ty => ev_ok (t_obj o ty)
    | t_sym f args =>
        let fix go (ts : list tm) : run (list ttm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (eis_intoY T R u) (fun u' =>
                ev_bind (go us) (fun us' => ev_ok (u' :: us')))
          end in
        ev_bind (go args) (fun args' => ev_ok (t_sym f args'))
    | t_sk s => eis_sk_value R s
    | t_att a arg =>
        ev_bind (ev_of_option (talg_nf Fk1_eq_dec Gen_eq_dec T arg)
                              (es_no_row_of arg)) (fun x =>
          eis_att_value R x a)
    | t_var v => ev_ok (t_var v)
    | t_gen _ | t_fk _ _ => ev_stop (es_bad_term t)
    end.

  (* CQL: EvalAlgebra.trans2, as eval_inst.ev_trans2, with the value of
     att read through the simplification: a generator or labelled null x
     is x's cell; fk(t) is the row I's foreign key fk sends the row of t
     to; att(t) is I's value of att at the row of t, as a term over S
     (I.reprT(I.algebra().att(att, row))); a typeside symbol is put on
     the terms of its arguments; an external value stays. A variable,
     or a part of the wrong kind: CQL throws. *)
  Fixpoint eis_trans2 (T : tables) (R : simp) (r : row) (t : qtm) {struct t}
      : run cell :=
    match t with
    | t_gen x => cell_of r x
    | t_sk x => cell_of r x
    | t_fk k arg =>
        ev_bind (eis_trans2 T R r arg) (fun c =>
          match c with
          | inl n => ev_bind (ev_of_option (sat_fk Fk1_eq_dec T k n)
                                           (es_no_fk_row k n))
                             (fun m => ev_ok (inl m))
          | inr _ => ev_stop (es_bad_query_term t)
          end)
    | t_att a arg =>
        ev_bind (eis_trans2 T R r arg) (fun c =>
          match c with
          | inl n =>
              ev_bind (eis_att_value R n a) (fun y =>
                ev_bind (reprT T y) (fun u => ev_ok (inr u)))
          | inr _ => ev_stop (es_bad_query_term t)
          end)
    | t_sym f args =>
        let fix go (ts : list qtm) : run (list tm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (eis_trans2 T R r u) (fun c =>
                match c with
                | inr u' => ev_bind (go us) (fun us' => ev_ok (u' :: us'))
                | inl _ => ev_stop (es_bad_query_term t)
                end)
          end in
        ev_bind (go args) (fun args' => ev_ok (inr (t_sym f args')))
    | t_obj o ty => ev_ok (inr (t_obj o ty))
    | t_var _ => ev_stop (es_bad_query_term t)
    end.

  (* ---------------------------------------------------------------- *)
  (* Foreign keys and attributes of the result.                        *)
  (* ---------------------------------------------------------------- *)

  (* The row the target foreign key k: e1 -> e2 sends the row r to.
     As eval_inst.eval_fk, with eis_trans2.  CQL: EvalAlgebra.fk. *)
  Definition eis_fk (Q : qry) (T : tables) (R : simp) (k : Fk2) (r : row)
      : run row :=
    match q_fk_transform En2_eq_dec Fk2_eq_dec Q k with
    | inr m => ev_stop (es_fk_missing m)
    | inl t =>
        ev_bind (ev_of_option (assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)))
                              (es_not_fk_of_dst k)) (fun ends =>
        let e2 := snd ends in
        ev_bind (ev_of_option (q_block_of En2_eq_dec Q e2) (es_no_block e2))
          (fun b2 =>
        let src_gens := map fst (inst_gens (tf_src t)) in
        ev_bind
          (ev_map (fun v =>
             let img := if mem v src_gens
                        then assoc_lookup V_eq_dec v (tf_gens t)
                        else assoc_lookup V_eq_dec v (tf_sks t) in
             ev_bind (ev_of_option img (es_no_image k v)) (fun u =>
               ev_bind (eis_trans2 T R r u) (fun c => ev_ok (v, c))))
             (map fst (qb_from b2)))
          (fun cells => ev_ok (mk_eval_row e2 (rev cells)))))
    end.

  (* The value of the target attribute a at the row r.  As
     eval_inst.eval_att, with eis_intoY.  CQL: EvalAlgebra.att (return
     term case): l = trans1x(x, Q.atts.get(att).l, I,...); return
     js.reduce(I.algebra().intoY(l)). (js.reduce is not here.) *)
  Definition eis_att (Q : qry) (T : tables) (R : simp) (a : Att2) (r : row)
      : run ttm :=
    ev_bind (ev_of_option (q_att_of Att2_eq_dec Q a) (es_no_att a)) (fun ret =>
    ev_bind (ev_of_option (assoc_lookup Att2_eq_dec a (sch_atts (q_dst Q)))
                          (es_att_not_in_dst a)) (fun _ =>
    ev_bind (trans1x T r ret) (fun l => eis_intoY T R l))).

  (* ---------------------------------------------------------------- *)
  (* Eval.                                                             *)
  (* ---------------------------------------------------------------- *)

  (* Eval of Q on I (its tables T, the simplification R of its type
     algebra, and its decider q). As eval_inst.eval_inst: first the rows
     of every target entity (the ev_ens), then, for every row in
     that order, its foreign keys and then its attributes, with the
     values read through R; the type algebra of the result is
     ts_talg R. The first lookup that fails, or the first WHERE question
     q does not decide, is reported. *)
  Definition eval_inst_simp (Q : qry) (T : tables) (R : simp) (q : qfn)
      : run (eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :=
    ev_bind (ens Q T q) (fun es =>
    let rows := List.concat (map (fun p => snd (snd p)) es) in
    ev_bind (ev_map (fun r =>
               ev_map (fun k => ev_bind (eis_fk Q T R k r) (fun y => ev_ok (k, y)))
                      (fks_from Q (er_en r)))
                    rows) (fun fks =>
    ev_bind (ev_map (fun r =>
               ev_map (fun a => ev_bind (eis_att Q T R a r) (fun v => ev_ok (a, v)))
                      (atts_from Q (er_en r)))
                    rows) (fun atts =>
    ev_ok (mk_eval_out es (combine rows fks) (combine rows atts)
                       (Spec.base_talg_simplify.ts_talg R))))).

  (* ---------------------------------------------------------------- *)
  (* The result's decider.  As eval_inst.eval_question, reading I's   *)
  (* values through R.  CQL: EvalInstance.eq.                          *)
  (* ---------------------------------------------------------------- *)

  (* CQL: Algebra.nf / intoX for the result: a row is itself; fk(t) is
     the row the target foreign key sends the row of t to. Anything
     else: CQL throws. *)
  Fixpoint eis_intoX (Q : qry) (T : tables) (R : simp) (t : rtm) {struct t}
      : run row :=
    match t with
    | t_gen r => ev_ok r
    | t_fk k arg => ev_bind (eis_intoX Q T R arg) (fun r => eis_fk Q T R k r)
    | _ => ev_stop es_bad_result_term
    end.

  (* CQL: Algebra.intoY for the result: an external value stays; a
     typeside symbol is kept, its arguments done left to right; a
     labelled null y is y (EvalAlgebra.sk); att(t) is the result's value
     of att at the row of t; a variable stays. A generator or a foreign
     key: CQL throws. *)
  Fixpoint eis_res_intoY (Q : qry) (T : tables) (R : simp) (t : rtm) {struct t}
      : run ttm :=
    match t with
    | t_obj o ty => ev_ok (t_obj o ty)
    | t_sym f args =>
        let fix go (ts : list rtm) : run (list ttm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (eis_res_intoY Q T R u) (fun u' =>
                ev_bind (go us) (fun us' => ev_ok (u' :: us')))
          end in
        ev_bind (go args) (fun args' => ev_ok (t_sym f args'))
    | t_sk y => ev_ok (t_sk y)
    | t_att a arg =>
        ev_bind (eis_intoX Q T R arg) (fun r => eis_att Q T R a r)
    | t_var v => ev_ok (t_var v)
    | t_gen _ | t_fk _ _ => ev_stop es_bad_result_term
    end.

  (* The result's question, as eval_inst.eval_question. A non-empty
     context: "did not decide". Type sort: both sides into I's type
     algebra (values read through R) and back to terms over S (I.reprT),
     left side first, and I's decider q is asked in the empty context.
     Entity sort: both sides to rows, equal rows (Row.equals) are
     "equal", other rows "not equal". A side that cannot be read is
     "did not decide", never "not equal".  CQL: EvalInstance.eq:
     I.dp().eq(null, I.reprT(alg.intoY(lhs)), I.reprT(alg.intoY(rhs)))
     or alg.intoX(lhs).equals(alg.intoX(rhs)). *)
  Definition eval_simp_question (Q : qry) (T : tables) (R : simp) (q : qfn)
      : question_fn V Ty En2 Sym Fk2 Att2 row ygen Obj :=
    fun c l r =>
      match c with
      | _ :: _ => d_undecided (dr_cannot "eval: a question with a context"%string)
      | [] =>
          match at_type l with
          | None => d_undecided (dr_cannot "eval: the left side is a variable"%string)
          | Some true =>
              match ev_bind (eis_res_intoY Q T R l) (fun y => reprT T y) with
              | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the left side"%string)
              | ev_ok l' =>
                  match ev_bind (eis_res_intoY Q T R r) (fun y => reprT T y) with
                  | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the right side"%string)
                  | ev_ok r' => q [] l' r'
                  end
              end
          | Some false =>
              match eis_intoX Q T R l with
              | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the left side"%string)
              | ev_ok x =>
                  match eis_intoX Q T R r with
                  | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the right side"%string)
                  | ev_ok y => if row_eqb x y then d_equal else d_not_equal
                  end
              end
          end
      end.

End EvalSimp.

(* ------------------------------------------------------------------ *)
(* With no definitions, nothing changes.                               *)
(* ------------------------------------------------------------------ *)

(* When the simplification R defined nothing (ts_defs R = []) and the
   type algebra that remains, ts_talg R, is the algebra A that
   eval_inst.v is given, eval through R gives eval_inst.v's answer on
   A: the same rows, foreign keys, attribute values and type algebra,
   or the same stop. *)
Definition eval_inst_simp_no_defs : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
         (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj)
         (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_talg_simplify.ts_defs R = [] ->
    Spec.base_talg_simplify.ts_talg R = A ->
    eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
    = Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q.
