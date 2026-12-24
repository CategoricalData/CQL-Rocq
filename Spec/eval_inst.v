(* Piece eval-inst: Eval of a query on an instance.
   Given a query Q: S -> T (rel_query.v) and an instance I on S, given
   as the tables entity-side saturation made for it (base_saturate.v),
   its type algebra (base_talg.v) and its decider q (base_decide.v),
   which must decide questions on I's whole collage, entity side and
   type side: WHERE equations of either sort go to q (CQL: I.dp().eq,
   InitialAlgebra.eq; the type side is CQL's option second_prover,
   CqlOptions.java lines 37, 78, 370),
   compute the instance eval_Q(I) on T the way CQL's EvalInstance /
   EvalAlgebra does it without SQL:
     - rows: for each entity e of T, the FROM variables of the block
       Q(e) are taken in order; each partial row is extended by every
       row of I at the variable's entity, and the WHERE equations are
       checked with I's decider (EvalAlgebra.eval, extend, trans1).
       Rows are tuples and are not merged: the result is a bag;
     - foreign keys: f: e1 -> e2 of T sends a row of e1 to the row of
       e2 whose cells are the images, in that row, of Q's transform for
       f (EvalAlgebra.fk, trans2);
     - attributes: att of T at a row is Q's return term for att read in
       the row and turned into a value of I's type algebra
       (EvalAlgebra.att, trans1x; Algebra.intoY);
     - the type algebra: I's, unchanged (EvalAlgebra.talg0);
     - the result's decider (EvalInstance.eq).
   FROM variables range over entities only: a block with a type-sorted
   FROM variable is refused here (that case is the piece eval-tydom).
   Every lookup that can fail gives an error value, never a made-up
   answer. Nothing here loops: every loop is over a finite list. The
   one place a run may not finish is a WHERE question I's decider does
   not decide (its own step limit): the run stops and says so.
   Not here: refusing I on the wrong schema (eval-inst-check); the
   checks CQL runs on the result (validate, validateMore); the proof
   that the result is an instance and is the paper's defGamma
   (eval-inst-valid); type-sorted FROM variables (eval-tydom); the SQL
   route; aggregation; join reordering and indices (see statement.md);
   external (Java) functions (js.reduce); the result's presentation.
   Sources: paper defGamma, def:query,
   Example queryviaGamma, 10-impl eval paragraph; Lean Gamma, Query;
   CQL EvalInstance, EvalAlgebra, Row, Frozen, Algebra, Instance.enOrTy.*)

From Stdlib Require Import List String PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_saturate
  Spec.base_talg Spec.rel_query.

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

(* ------------------------------------------------------------------ *)
(* Rows of the result.                                                 *)
(* ------------------------------------------------------------------ *)

(* What a FROM variable holds in a row: a row of I (inl x), or a term
   over I of type sort (inr t).  CQL: Chc<X, Term<Ty, En1, Sym, Fk1,
   Att1, Gen, Sk>>, X being I's row ids (here the row ids of
   base_saturate.v). The rows built here from entity-sorted FROM
   variables hold inl cells only; inr cells can come from the image of
   a foreign key (EvalAlgebra.trans2). *)
Definition eval_cell (V Ty Sym Fk1 Att1 Gen Sk Obj : Type) : Type :=
  (nat + term V Ty Sym Fk1 Att1 Gen Sk Obj)%type.

(* A row of eval_Q(I): its target entity and its cells, the most recent
   FROM variable first.  CQL: Row<En2, X, T>, a linked list whose head
   is the last variable added (fields en2, v, x, tail); the field t (the
   sort of the variable) is not compared by Row.equals and is not kept. *)
Record eval_row (V Ty En2 Sym Fk1 Att1 Gen Sk Obj : Type) : Type :=
  mk_eval_row {
  er_en    : En2;
  er_cells : list (V * eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)
}.

Arguments eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj : clear implicits.
Arguments eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj : clear implicits.
Arguments mk_eval_row {V Ty En2 Sym Fk1 Att1 Gen Sk Obj} _ _.
Arguments er_en {V Ty En2 Sym Fk1 Att1 Gen Sk Obj} _.
Arguments er_cells {V Ty En2 Sym Fk1 Att1 Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* es_no_block e         the target entity e has no block
                         (CQL: Q.ens.get(e) is null)
   es_type_var x ty      the FROM variable x ranges over the type ty;
                         not handled here (eval-tydom)
   es_no_cell x          the row has no cell for x (CQL: Row.get,
                         Util.anomaly)
   es_cell_not_row x     the cell of x is a term where a row of I is
                         needed (CQL:.l of an inRight cell is null)
   es_cell_not_value x   the cell of x is a row of I where a term is
                         needed (CQL: trans1 / trans1x, Util.anomaly)
   es_bad_query_term t   a query term of a shape CQL throws on
                         (a variable in trans1 or trans2, or a part of
                         the wrong side: "Anomaly: please report")
   es_no_repr x          row x of I has no representative
                         (CQL: I.algebra().repr(en, x))
   es_no_fk_row k x      I's tables give no row for k at row x
                         (CQL: I.algebra().fk(k, x))
   es_no_att_value x a   x.a is not a generator of I's type algebra
                         (CQL: I.algebra().att(a, x))
   es_no_sk_value s      the labelled null s is not a generator of I's
                         type algebra (CQL: I.algebra().sk(s))
   es_no_row_of t        I's tables give no row for the entity term t
                         (CQL: intoX / nf)
   es_bad_term t         a term over S of a shape I's intoY does not
                         handle (CQL: "Anomaly: please report")
   es_bad_value y        a type-algebra term with a variable reached
                         reprT (CQL: "Please report, reprT on...")
   es_undecided l r why  I's decider did not decide l = r in a WHERE
                         check (CQL: the decider throws)
   es_fk_missing m       the transform of a target foreign key cannot
                         be built (rel_query.q_fk_transform)
   es_no_image k x       Q's clause for k has no image for the FROM
                         variable x (CQL: the transform's gens / sks
                         function gives null)
   es_no_att a           the target attribute a has no return term
                         (CQL: Q.atts.get(a) is null)
   es_att_not_in_dst a   a is not an attribute of T
                         (CQL: Q.dst.atts.get(a) is null)
   es_not_fk_of_dst k    k is not a foreign key of T
                         (CQL: Q.dst.fks.get(k) is null)
   es_bad_result_term    a term over T of a shape the result's intoX /
                         intoY does not handle *)
Inductive eval_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| es_no_block (e : En2)
| es_type_var (x : V) (ty : Ty)
| es_no_cell (x : V)
| es_cell_not_row (x : V)
| es_cell_not_value (x : V)
| es_bad_query_term (t : q_term V Ty Sym Fk1 Att1 Obj)
| es_no_repr (x : nat)
| es_no_fk_row (k : Fk1) (x : nat)
| es_no_att_value (x : nat) (a : Att1)
| es_no_sk_value (s : Sk)
| es_no_row_of (t : term V Ty Sym Fk1 Att1 Gen Sk Obj)
| es_bad_term (t : term V Ty Sym Fk1 Att1 Gen Sk Obj)
| es_bad_value (y : talg_term V Ty Sym Sk Att1 Obj)
| es_undecided (l r : term V Ty Sym Fk1 Att1 Gen Sk Obj) (why : decide_reason)
| es_fk_missing (m : q_missing En2 Fk2)
| es_no_image (k : Fk2) (x : V)
| es_no_att (a : Att2)
| es_att_not_in_dst (a : Att2)
| es_not_fk_of_dst (k : Fk2)
| es_bad_result_term.

(* A computation that gives an A or stops with a reason. *)
Inductive eval_run (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type)
  : Type :=
| ev_ok (a : A)
| ev_stop (why : eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments es_no_block {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments es_type_var {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x ty.
Arguments es_no_cell {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x.
Arguments es_cell_not_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x.
Arguments es_cell_not_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x.
Arguments es_bad_query_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
Arguments es_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x.
Arguments es_no_fk_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} k x.
Arguments es_no_att_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x a.
Arguments es_no_sk_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s.
Arguments es_no_row_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
Arguments es_bad_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} t.
Arguments es_bad_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} y.
Arguments es_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} l r why.
Arguments es_fk_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} m.
Arguments es_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} k x.
Arguments es_no_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} a.
Arguments es_att_not_in_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} a.
Arguments es_not_fk_of_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} k.
Arguments es_bad_result_term {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}.
Arguments ev_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
Arguments ev_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.

(* Go on with the value, or pass the reason on unchanged. *)
Definition ev_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (r : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B :=
  match r with
  | ev_ok a => f a
  | ev_stop w => ev_stop w
  end.

(* A value that may be missing; when it is, stop with the reason w. *)
Definition ev_of_option {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type}
    (o : option A) (w : eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A :=
  match o with
  | Some a => ev_ok a
  | None => ev_stop w
  end.

(* Apply f to each element in order; the first stop is passed on. *)
Fixpoint ev_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A)
    : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list B) :=
  match l with
  | [] => ev_ok []
  | a :: l' =>
      match f a with
      | ev_stop w => ev_stop w
      | ev_ok b =>
          match ev_map f l' with
          | ev_stop w => ev_stop w
          | ev_ok bs => ev_ok (b :: bs)
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* evo_ens    target entity |-> (its plan: the FROM variables in the
              order they were looped over; its rows, in the order they
              were made), in the order of T's entities. Equal rows may
              appear more than once.  CQL: EvalAlgebra.ens,
              Pair<List<String>, Collection<Row>>
   evo_fks    row |-> (foreign key of T out of the row's entity |-> row),
              the rows in evo_ens order, the foreign keys in the order of
              T's foreign keys.  CQL: EvalAlgebra.fk
   evo_atts   row |-> (attribute of T out of the row's entity |-> value
              in I's type algebra), in the order of T's attributes.
              CQL: EvalAlgebra.att
   evo_talg   the type algebra: I's.  CQL: EvalAlgebra.talg0 =
              I.algebra().talg() *)
Record eval_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
  mk_eval_out {
  evo_ens  : list (En2 * (list V * list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)));
  evo_fks  : list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj
                   * list (Fk2 * eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj));
  evo_atts : list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj
                   * list (Att2 * talg_term V Ty Sym Sk Att1 Obj));
  evo_talg : talg V Ty Sym Sk Att1 Obj
}.

Arguments mk_eval_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _.
Arguments evo_ens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments evo_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments evo_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments evo_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* Eval.                                                               *)
(* ------------------------------------------------------------------ *)

Section Eval.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (Q's source and
     I's schema); En2, Fk2, Att2 those of T (Q's target); Gen, Sk the
     generators and labelled nulls of I's presentation. V also names
     the FROM variables (rel_query.v). *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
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
  Local Abbreviation blk := (q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qeq := (q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation qfn := (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation cell := (eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).

  (* ---------------------------------------------------------------- *)
  (* Equality of rows.  CQL: Row.equals: same entity, and the same     *)
  (* variables and cells in the same order (Chc.equals, Term.equals);  *)
  (* the field t is not compared.                                      *)
  (* ---------------------------------------------------------------- *)

  Definition eval_cell_eqb (c d : cell) : bool :=
    match c, d with
    | inl x, inl y => Nat.eqb x y
    | inr t, inr u =>
        term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec t u
    | _, _ => false
    end.

  Fixpoint eval_cells_eqb (l m : list (V * cell)) : bool :=
    match l, m with
    | [], [] => true
    | (v, c) :: l', (w, d) :: m' =>
        (if V_eq_dec v w then true else false) && eval_cell_eqb c d
        && eval_cells_eqb l' m'
    | _, _ => false
    end.

  Definition eval_row_eqb (r s : row) : bool :=
    (if En2_eq_dec (er_en r) (er_en s) then true else false)
    && eval_cells_eqb (er_cells r) (er_cells s).

  (* ---------------------------------------------------------------- *)
  (* Reading a row.                                                    *)
  (* ---------------------------------------------------------------- *)

  (* The cell of x, the most recent one first.  CQL: Row.get. *)
  Definition ev_cell (r : row) (x : V) : run cell :=
    ev_of_option (assoc_lookup V_eq_dec x (er_cells r)) (es_no_cell x).

  (* The cell of x as a row of I.  CQL: tuple.get(x).l. *)
  Definition ev_cell_row (r : row) (x : V) : run nat :=
    ev_bind (ev_cell r x) (fun c =>
      match c with
      | inl n => ev_ok n
      | inr _ => ev_stop (es_cell_not_row x)
      end).

  (* I's representative of row x.  CQL: I.algebra().repr(en, x). The
     entity argument is not needed by base_saturate's sat_repr. *)
  Definition ev_repr (T : tables) (x : nat) : run tm :=
    ev_of_option (sat_repr T x) (es_no_repr x).

  Definition ev_mem (x : V) (l : list V) : bool :=
    existsb (fun y => if V_eq_dec x y then true else false) l.

  (* ---------------------------------------------------------------- *)
  (* I's reprT and intoY.  CQL: Algebra.reprT, Algebra.intoY with I's  *)
  (* algebra.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* CQL: I.reprT on a term of I's type algebra: a generator inl s is
     the labelled null s; a generator inr (x, a) is the term a(repr x);
     a typeside symbol is kept, its arguments done left to right; an
     external value stays. A variable: CQL throws. (js.reduce, used only
     with Java types, is not here.) *)
  Fixpoint ev_reprT (T : tables) (y : ttm) {struct y} : run tm :=
    match y with
    | t_sk (inl s) => ev_ok (t_sk s)
    | t_sk (inr (x, a)) =>
        ev_bind (ev_repr T x) (fun r => ev_ok (t_att a r))
    | t_sym f args =>
        let fix go (ts : list ttm) : run (list tm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (ev_reprT T u) (fun u' =>
                ev_bind (go us) (fun us' => ev_ok (u' :: us')))
          end in
        ev_bind (go args) (fun args' => ev_ok (t_sym f args'))
    | t_obj o ty => ev_ok (t_obj o ty)
    | t_var _ => ev_stop (es_bad_value y)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* CQL: I.algebra().intoY on a term over S of type sort: an external
     value stays; a typeside symbol is kept, its arguments done left to
     right; a labelled null s is I's value of s; an attribute a of an
     entity term is I's value of a at the row of that term (intoX = nf,
     base_talg.talg_nf); a variable stays. A generator or a foreign key:
     CQL throws. *)
  Fixpoint ev_intoY (T : tables) (A : ta) (t : tm) {struct t} : run ttm :=
    match t with
    | t_obj o ty => ev_ok (t_obj o ty)
    | t_sym f args =>
        let fix go (ts : list tm) : run (list ttm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (ev_intoY T A u) (fun u' =>
                ev_bind (go us) (fun us' => ev_ok (u' :: us')))
          end in
        ev_bind (go args) (fun args' => ev_ok (t_sym f args'))
    | t_sk s =>
        ev_of_option (talg_sk_value Att1_eq_dec Sk_eq_dec A s) (es_no_sk_value s)
    | t_att a arg =>
        ev_bind (ev_of_option (talg_nf Fk1_eq_dec Gen_eq_dec T arg)
                              (es_no_row_of arg)) (fun x =>
          ev_of_option (talg_att_value Att1_eq_dec Sk_eq_dec A x a)
                       (es_no_att_value x a))
    | t_var v => ev_ok (t_var v)
    | t_gen _ | t_fk _ _ => ev_stop (es_bad_term t)
    end.

  (* ---------------------------------------------------------------- *)
  (* Reading a query term in a row.                                    *)
  (* ---------------------------------------------------------------- *)

  (* CQL: EvalAlgebra.trans1, a term of a block read in a partial row.
     `done` is the list of FROM variables bound so far. None ("not yet
     bound") when a FROM variable met is not in `done`; otherwise the
     term over S: a generator x is I's representative of x's row, a
     labelled null x is the term in x's cell, an external value stays,
     a foreign key or attribute is put on the reading of its argument,
     a typeside symbol on the readings of its arguments (left to right,
     stopping at the first argument not yet bound). A variable: CQL
     throws. *)
  Fixpoint ev_trans1 (T : tables) (r : row) (done : list V) (t : qtm)
      {struct t} : run (option tm) :=
    match t with
    | t_gen x =>
        if ev_mem x done
        then ev_bind (ev_cell_row r x) (fun n =>
               ev_bind (ev_repr T n) (fun u => ev_ok (Some u)))
        else ev_ok None
    | t_sk x =>
        if ev_mem x done
        then ev_bind (ev_cell r x) (fun c =>
               match c with
               | inr u => ev_ok (Some u)
               | inl _ => ev_stop (es_cell_not_value x)
               end)
        else ev_ok None
    | t_obj o ty => ev_ok (Some (t_obj o ty))
    | t_fk k arg =>
        ev_bind (ev_trans1 T r done arg) (fun o =>
          match o with
          | None => ev_ok None
          | Some u => ev_ok (Some (t_fk k u))
          end)
    | t_att a arg =>
        ev_bind (ev_trans1 T r done arg) (fun o =>
          match o with
          | None => ev_ok None
          | Some u => ev_ok (Some (t_att a u))
          end)
    | t_sym f args =>
        let fix go (ts : list qtm) : run (option (list tm)) :=
          match ts with
          | [] => ev_ok (Some [])
          | u :: us =>
              ev_bind (ev_trans1 T r done u) (fun o =>
                match o with
                | None => ev_ok None
                | Some u' =>
                    ev_bind (go us) (fun o' =>
                      match o' with
                      | None => ev_ok None
                      | Some us' => ev_ok (Some (u' :: us'))
                      end)
                end)
          end in
        ev_bind (go args) (fun o =>
          match o with
          | None => ev_ok None
          | Some args' => ev_ok (Some (t_sym f args'))
          end)
    | t_var _ => ev_stop (es_bad_query_term t)
    end.

  (* CQL: EvalAlgebra.trans1x, a term of a block read in a finished row:
     as trans1, but every variable is bound, and a variable of the term
     stays as it is. *)
  Fixpoint ev_trans1x (T : tables) (r : row) (t : qtm) {struct t} : run tm :=
    match t with
    | t_var v => ev_ok (t_var v)
    | t_gen x =>
        ev_bind (ev_cell_row r x) (fun n => ev_repr T n)
    | t_sk x =>
        ev_bind (ev_cell r x) (fun c =>
          match c with
          | inr u => ev_ok u
          | inl _ => ev_stop (es_cell_not_value x)
          end)
    | t_obj o ty => ev_ok (t_obj o ty)
    | t_fk k arg =>
        ev_bind (ev_trans1x T r arg) (fun u => ev_ok (t_fk k u))
    | t_att a arg =>
        ev_bind (ev_trans1x T r arg) (fun u => ev_ok (t_att a u))
    | t_sym f args =>
        let fix go (ts : list qtm) : run (list tm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (ev_trans1x T r u) (fun u' =>
                ev_bind (go us) (fun us' => ev_ok (u' :: us')))
          end in
        ev_bind (go args) (fun args' => ev_ok (t_sym f args'))
    end.

  (* CQL: EvalAlgebra.trans2, the image of a FROM variable under a
     foreign key's transform, read in a row: a generator or labelled
     null x is x's cell; fk(t) is the row I's foreign key fk sends the
     row of t to; att(t) is I's value of att at the row of t, as a term
     over S (I.reprT); a typeside symbol is put on the terms of its
     arguments; an external value stays. A variable, or a part of the
     wrong kind (a term where a row is needed or the other way round):
     CQL throws. (js.reduce and I.model are not here.) *)
  Fixpoint ev_trans2 (T : tables) (A : ta) (r : row) (t : qtm) {struct t}
      : run cell :=
    match t with
    | t_gen x => ev_cell r x
    | t_sk x => ev_cell r x
    | t_fk k arg =>
        ev_bind (ev_trans2 T A r arg) (fun c =>
          match c with
          | inl n => ev_bind (ev_of_option (sat_fk Fk1_eq_dec T k n)
                                           (es_no_fk_row k n))
                             (fun m => ev_ok (inl m))
          | inr _ => ev_stop (es_bad_query_term t)
          end)
    | t_att a arg =>
        ev_bind (ev_trans2 T A r arg) (fun c =>
          match c with
          | inl n =>
              ev_bind (ev_of_option (talg_att_value Att1_eq_dec Sk_eq_dec A n a)
                                    (es_no_att_value n a)) (fun y =>
                ev_bind (ev_reprT T y) (fun u => ev_ok (inr u)))
          | inr _ => ev_stop (es_bad_query_term t)
          end)
    | t_sym f args =>
        let fix go (ts : list qtm) : run (list tm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (ev_trans2 T A r u) (fun c =>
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
  (* The rows of one target entity.  CQL: EvalAlgebra.eval, extend.    *)
  (* ---------------------------------------------------------------- *)

  (* The WHERE check of one row (CQL: the inner loop of extend), the
     equations in order. For each equation both sides are read (left
     first, trans1); if either side is not yet bound the row is kept and
     the remaining equations are not looked at; otherwise I's decider q
     is asked in the empty context (CQL passes null): "equal" goes on to
     the next equation, "not equal" drops the row, "did not decide"
     stops the run. All equations equal: the row is kept.
     The order is the list order, fixed. CQL's order (a THashSet keyed
     on identity hash codes) can change between runs, and with the
     early accept above it decides whether the run stops at all: a bound
     equation the decider cannot answer, listed after an unbound one, is
     never asked if a later FROM variable has no rows. With CQL's
     eval_reorder_joins = false and eval_use_indices = false, the answer
     here is always one of CQL's possible answers; under CQL's default
     join reordering and indices, whether a run stops on an undecided
     question can also differ. With a decider that answers every
     question asked, the order changes nothing. *)
  Fixpoint ev_where (T : tables) (q : qfn) (r : row) (done : list V)
      (eqs : list qeq) : run bool :=
    match eqs with
    | [] => ev_ok true
    | e :: es =>
        ev_bind (ev_trans1 T r done (ieq_lhs e)) (fun ol =>
        ev_bind (ev_trans1 T r done (ieq_rhs e)) (fun orr =>
          match ol, orr with
          | Some l, Some rr =>
              match q [] l rr with
              | d_equal => ev_where T q r done es
              | d_not_equal => ev_ok false
              | d_undecided why => ev_stop (es_undecided l rr why)
              end
          | _, _ => ev_ok true
          end))
    end.

  (* One FROM variable v of entity en added to every partial row, in
     order: for each partial row, for each row x of I at en (in I's
     order: base_saturate.sat_en; CQL: I.enOrTy, entity branch =
     I.algebra().en(en)), the row with the cell (v, inl x) put in front,
     kept when the WHERE check keeps it. `done` already holds v.
     CQL: EvalAlgebra.extend without indices. *)
  Definition ev_extend (T : tables) (q : qfn) (b : blk) (done : list V)
      (v : V) (en : En1) (tuples : list row) : run (list row) :=
    ev_bind
      (ev_map (fun tuple =>
         ev_bind
           (ev_map (fun x =>
              let r := mk_eval_row (er_en tuple) ((v, inl x) :: er_cells tuple) in
              ev_bind (ev_where T q r done (qb_where b)) (fun keep =>
                ev_ok (if keep then [r] else [])))
              (sat_en En1_eq_dec T en))
           (fun ls => ev_ok (List.concat ls)))
         tuples)
      (fun ls => ev_ok (List.concat ls)).

  (* The loop over the plan (CQL: the for loop of EvalAlgebra.eval):
     each variable is added in turn, with `done` the variables before it
     and itself. A type-sorted variable stops the run (eval-tydom). *)
  Fixpoint ev_loop (T : tables) (q : qfn) (b : blk)
      (plan : list (V * (En1 + Ty))) (done : list V) (tuples : list row)
      : run (list row) :=
    match plan with
    | [] => ev_ok tuples
    | (v, inl en) :: plan' =>
        ev_bind (ev_extend T q b (v :: done) v en tuples) (fun ts =>
          ev_loop T q b plan' (v :: done) ts)
    | (v, inr ty) :: _ => ev_stop (es_type_var v ty)
    end.

  (* The first type-sorted FROM variable of a block, if any. *)
  Definition ev_first_type_var (b : blk) : option (V * Ty) :=
    match qb_sks_of (qb_from b) with
    | [] => None
    | p :: _ => Some p
    end.

  (* The plan and the rows of the target entity e with block b.
     Plan: the FROM variables in their declared order (Frozen.order;
     see statement.md on reordering). Start: one empty row of e (CQL:
     ret.add(new Row<>(en2))); an empty FROM clause gives that one row,
     with no WHERE equation checked. A block with a type-sorted FROM
     variable is refused before any row is made. *)
  Definition ev_block (T : tables) (q : qfn) (e : En2) (b : blk)
      : run (list V * list row) :=
    match ev_first_type_var b with
    | Some (x, ty) => ev_stop (es_type_var x ty)
    | None =>
        ev_bind (ev_loop T q b (qb_from b) [] [mk_eval_row e []]) (fun rs =>
          ev_ok (map fst (qb_from b), rs))
    end.

  (* Every target entity, in the order of T's entities, with its plan
     and rows. An entity with no block stops the run. *)
  Definition ev_ens (Q : qry) (T : tables) (q : qfn)
      : run (list (En2 * (list V * list row))) :=
    ev_map (fun e =>
      ev_bind (ev_of_option (q_block_of En2_eq_dec Q e) (es_no_block e)) (fun b =>
        ev_bind (ev_block T q e b) (fun pr => ev_ok (e, pr))))
      (sch_ens (q_dst Q)).

  (* ---------------------------------------------------------------- *)
  (* Foreign keys and attributes of the result.                        *)
  (* ---------------------------------------------------------------- *)

  (* The row the target foreign key k: e1 -> e2 sends the row r to.
     CQL: EvalAlgebra.fk: t = Q.fks.get(k); for each variable v of the
     plan of e2, in order, the cell of v is trans2 of v's image under t
     in r (the gens image when v is an entity-sorted variable of t's
     source block, else the sks image). The new row has entity e2. *)
  Definition eval_fk (Q : qry) (T : tables) (A : ta) (k : Fk2) (r : row)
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
             let img := if ev_mem v src_gens
                        then assoc_lookup V_eq_dec v (tf_gens t)
                        else assoc_lookup V_eq_dec v (tf_sks t) in
             ev_bind (ev_of_option img (es_no_image k v)) (fun u =>
               ev_bind (ev_trans2 T A r u) (fun c => ev_ok (v, c))))
             (map fst (qb_from b2)))
          (fun cells => ev_ok (mk_eval_row e2 (rev cells)))))
    end.

  (* The value of the target attribute a at the row r, in I's type
     algebra.  CQL: EvalAlgebra.att (return term case):
       l = trans1x(x, Q.atts.get(att).l, I,...);
       return js.reduce(I.algebra().intoY(l));
     (js.reduce is not here.) *)
  Definition eval_att (Q : qry) (T : tables) (A : ta) (a : Att2) (r : row)
      : run ttm :=
    ev_bind (ev_of_option (q_att_of Att2_eq_dec Q a) (es_no_att a)) (fun ret =>
    ev_bind (ev_of_option (assoc_lookup Att2_eq_dec a (sch_atts (q_dst Q)))
                          (es_att_not_in_dst a)) (fun _ =>
    ev_bind (ev_trans1x T r ret) (fun l => ev_intoY T A l))).

  (* The foreign keys of T out of e, in T's order.  CQL: fksFrom. *)
  Definition ev_fks_from (Q : qry) (e : En2) : list Fk2 :=
    map fst (filter (fun p => if En2_eq_dec (fst (snd p)) e then true else false)
                    (sch_fks (q_dst Q))).

  (* The attributes of T out of e, in T's order.  CQL: attsFrom. *)
  Definition ev_atts_from (Q : qry) (e : En2) : list Att2 :=
    map fst (filter (fun p => if En2_eq_dec (fst (snd p)) e then true else false)
                    (sch_atts (q_dst Q))).

  (* ---------------------------------------------------------------- *)
  (* Eval.                                                             *)
  (* ---------------------------------------------------------------- *)

  (* Eval of Q on I (its tables T, type algebra A and decider q).
     First the rows of every target entity (CQL: the EvalAlgebra
     constructor), then, for every row in that order, its foreign keys
     and then its attributes. The first lookup that fails, or the first
     WHERE question q does not decide, is reported. *)
  Definition eval_inst (Q : qry) (T : tables) (A : ta) (q : qfn)
      : run (eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) :=
    ev_bind (ev_ens Q T q) (fun ens =>
    let rows := List.concat (map (fun p => snd (snd p)) ens) in
    ev_bind (ev_map (fun r =>
               ev_map (fun k => ev_bind (eval_fk Q T A k r) (fun y => ev_ok (k, y)))
                      (ev_fks_from Q (er_en r)))
                    rows) (fun fks =>
    ev_bind (ev_map (fun r =>
               ev_map (fun a => ev_bind (eval_att Q T A a r) (fun v => ev_ok (a, v)))
                      (ev_atts_from Q (er_en r)))
                    rows) (fun atts =>
    ev_ok (mk_eval_out ens (combine rows fks) (combine rows atts) A)))).

  (* ---------------------------------------------------------------- *)
  (* The result's decider.  CQL: EvalInstance.eq, with EvalAlgebra's   *)
  (* gen = identity, sk(y) = Term.Sk(y) and the inherited Algebra.nf,  *)
  (* intoX, intoY.                                                     *)
  (* ---------------------------------------------------------------- *)

  (* CQL: Algebra.nf / intoX for the result: a row is itself; fk(t) is
     the row the target foreign key sends the row of t to. Anything
     else: CQL throws. *)
  Fixpoint eval_intoX (Q : qry) (T : tables) (A : ta) (t : rtm) {struct t}
      : run row :=
    match t with
    | t_gen r => ev_ok r
    | t_fk k arg => ev_bind (eval_intoX Q T A arg) (fun r => eval_fk Q T A k r)
    | _ => ev_stop es_bad_result_term
    end.

  (* CQL: Algebra.intoY for the result: an external value stays; a
     typeside symbol is kept, its arguments done left to right; a
     labelled null y is y (EvalAlgebra.sk); att(t) is the result's value
     of att at the row of t; a variable stays. A generator or a foreign
     key: CQL throws. *)
  Fixpoint eval_intoY (Q : qry) (T : tables) (A : ta) (t : rtm) {struct t}
      : run ttm :=
    match t with
    | t_obj o ty => ev_ok (t_obj o ty)
    | t_sym f args =>
        let fix go (ts : list rtm) : run (list ttm) :=
          match ts with
          | [] => ev_ok []
          | u :: us =>
              ev_bind (eval_intoY Q T A u) (fun u' =>
                ev_bind (go us) (fun us' => ev_ok (u' :: us')))
          end in
        ev_bind (go args) (fun args' => ev_ok (t_sym f args'))
    | t_sk y => ev_ok (t_sk y)
    | t_att a arg =>
        ev_bind (eval_intoX Q T A arg) (fun r => eval_att Q T A a r)
    | t_var v => ev_ok (t_var v)
    | t_gen _ | t_fk _ _ => ev_stop es_bad_result_term
    end.

  (* CQL: EvalInstance.atType: an external value, labelled null,
     attribute or typeside symbol is of type sort (Some true); a
     generator or foreign key is not (Some false); a variable: CQL
     throws (None). Only the left side is looked at, as in CQL. *)
  Definition eval_at_type (t : rtm) : option bool :=
    match t with
    | t_obj _ _ | t_sk _ | t_att _ _ | t_sym _ _ => Some true
    | t_gen _ | t_fk _ _ => Some false
    | t_var _ => None
    end.

  (* The result's question. A non-empty context: CQL throws
     (Util.anomaly), here "did not decide". Type sort: both sides into
     I's type algebra and back to terms over S (intoY, then I.reprT, left
     side first), and I's decider q is asked in the empty context.
     Entity sort: both sides to rows (intoX), equal rows (Row.equals)
     are "equal", other rows "not equal". A side that cannot be read is
     "did not decide" (CQL throws inside eq), never "not equal". *)
  Definition eval_question (Q : qry) (T : tables) (A : ta) (q : qfn)
      : question_fn V Ty En2 Sym Fk2 Att2 row ygen Obj :=
    fun c l r =>
      match c with
      | _ :: _ => d_undecided (dr_cannot "eval: a question with a context"%string)
      | [] =>
          match eval_at_type l with
          | None => d_undecided (dr_cannot "eval: the left side is a variable"%string)
          | Some true =>
              match ev_bind (eval_intoY Q T A l) (fun y => ev_reprT T y) with
              | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the left side"%string)
              | ev_ok l' =>
                  match ev_bind (eval_intoY Q T A r) (fun y => ev_reprT T y) with
                  | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the right side"%string)
                  | ev_ok r' => q [] l' r'
                  end
              end
          | Some false =>
              match eval_intoX Q T A l with
              | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the left side"%string)
              | ev_ok x =>
                  match eval_intoX Q T A r with
                  | ev_stop _ => d_undecided (dr_cannot "eval: cannot read the right side"%string)
                  | ev_ok y => if eval_row_eqb x y then d_equal else d_not_equal
                  end
              end
          end
      end.

End Eval.
