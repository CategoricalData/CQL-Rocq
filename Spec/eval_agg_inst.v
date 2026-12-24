(* Piece eval-agg-inst: Eval of an aggregating query on an instance.
   Given an aggregating query A: S -> T (eval_agg_query.v) and an
   instance I on S, given as in eval_inst.v (its saturated tables T,
   its type algebra Ta, its decider q), compute eval_A(I) the way CQL's
   EvalAlgebra does it without SQL:
     - rows, foreign keys and the attributes given by return terms: the
       eval_inst on the base query (aq_base A);
     - the aggregate table (EvalAlgebra constructor, the loop that fills
       `aggs`): for each aggregate attribute a, with entity e in the
       full target, and each row r of e:
         1. the extended block (Agg.toFrozen, Util.putAllSafely):
            eval_agg_query.qa_ext_block; a collision stops the run;
         2. the local rows: starting from [r], each local FROM variable
            in turn (in the plan order po, see below) is added by eval_inst's ev_extend (EvalAlgebra.extend
            without indices), with the extended block's WHERE, `done`
            starting with the block's own entity-sorted variables;
         3. zero read with no row (trans1x(null, zero)), then each local
            row (in the row order ro, see below) read at its return term (trans1x(x, ret)), each turned into a value
            of I's type algebra (Algebra.intoY);
         4. the list zero-then-returns, with the external values
            (Term.obj() != null) moved ahead, keeping order otherwise;
         5. op read with no row, turned into a value;
         6. the left fold from the first element of the list: result:=
            op with ctx.first:= result, ctx.second:= next element, at
            once (Term.subst with a two-entry map);
     - every attribute of the full target at every row (EvalAlgebra.att):
       a return term is read by eval_inst's eval_att; an aggregate is
       read from the table.
   The two orders. The value is a left fold, and with no external
   functions its text depends on the order of the local rows. That
   order comes from the order of the local FROM variables (CQL: the
   key order of a hash map) and the order in which I's rows are listed
   (CQL: I.algebra().en). No source fixes either. So both are inputs:
     po: list (V * En1) -> list (V * En1)
          the plan order: given the local FROM variables in written
          order (first entry per name), the order CQL takes them in;
     ro: row -> list row -> list row
          the row order: given the outer row and its local rows as
          ev_extend lists them (sat_en order, for the plan po), the order
          CQL folds them in.
   The contract (ag_plan_order_ok, ag_row_order_ok): each returns a
   permutation of its list. For orders that are CQL's, agg_eval_ord
   says what CQL computes. agg_eval is agg_eval_ord with both orders
   the identity (written order, sat_en order): a default only, not
   CQL's order.
   js.reduce is the identity here (no external functions in this slice).
   Every lookup that can fail gives an error value, never a made-up
   answer. Nothing here loops: every loop is over a finite list; the one
   place a run may not finish is a WHERE question I's decider does not
   decide (its own step limit), and the run stops and says so.
   Not here: external functions (js.reduce, base-typeside-ext); the SQL
   route; every check (eval-agg-check); the proof that the result is an
   instance; reading the literal syntax.
   Sources: CQL EvalAlgebra constructor,
   att, extend, trans1x; Algebra.intoY; Query.Agg, toFrozen;
   Util.putAllSafely; Row; Term.subst; eval_inst.v,
   eval_agg_query.v.*)

From Stdlib Require Import List PeanoNat Bool Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_agg_query.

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

Section EvalAgg.

  (* The same type parameters as eval_inst.v: V, Ty, Sym, Obj shared;
     En1, Fk1, Att1 those of S; En2, Fk2, Att2 those of T; Gen, Sk the
     generators and labelled nulls of I's presentation. *)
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

  Local Abbreviation estop :=
    (eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation erun A :=
    (eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
  Local Abbreviation eout :=
    (eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation aqry :=
    (agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation agg := (q_agg V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation blk := (q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tables := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation qfn := (question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* Why there is no answer.                                           *)
  (* ---------------------------------------------------------------- *)

  (* ags_eval w          a stop of eval_inst.v's functions, unchanged
                         (the base eval, an undecided WHERE question in
                         the local extension, a failed read of zero, a
                         return term or op, a missing entry)
     ags_collision a c   the extended block of the aggregate attribute a
                         cannot be made: a local FROM variable is already
                         a block variable of another entity
                         (CQL: Util.putAllSafely, "Collision on...")
     ags_no_first a      the list to fold is empty (CQL: it.next()
                         throws); it always holds zero, so this is not
                         reached
     ags_no_value a      the aggregate table has no value of a at the
                         row (CQL: aggs.get(att).get(x) is null) *)
  Inductive agg_stop : Type :=
  | ags_eval (w : estop)
  | ags_collision (a : Att2) (c : agg_collision V En1)
  | ags_no_first (a : Att2)
  | ags_no_value (a : Att2).

  (* A computation that gives an X or stops with a reason. *)
  Inductive agg_run (X : Type) : Type :=
  | ag_ok (x : X)
  | ag_stop (why : agg_stop).

  Definition ag_bind {X Y : Type} (r : agg_run X) (f : X -> agg_run Y)
      : agg_run Y :=
    match r with
    | ag_ok _ x => f x
    | ag_stop _ w => ag_stop Y w
    end.

  (* A run of eval_inst.v's functions, its stop kept as it is. *)
  Definition ag_of_ev {X : Type} (r : erun X) : agg_run X :=
    match r with
    | ev_ok x => ag_ok X x
    | ev_stop w => ag_stop X (ags_eval w)
    end.

  Definition ag_of_option {X : Type} (o : option X) (w : agg_stop)
      : agg_run X :=
    match o with
    | Some x => ag_ok X x
    | None => ag_stop X w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint ag_map {X Y : Type} (f : X -> agg_run Y) (l : list X)
      : agg_run (list Y) :=
    match l with
    | [] => ag_ok (list Y) []
    | x :: l' =>
        ag_bind (f x) (fun y =>
        ag_bind (ag_map f l') (fun ys => ag_ok (list Y) (y :: ys)))
    end.

  (* ---------------------------------------------------------------- *)
  (* The local FROM loop.  CQL: the `for (String v: plan)` loop of    *)
  (* the aggregate loop, with EvalAlgebra.extend.                      *)
  (* ---------------------------------------------------------------- *)

  (* The entries of a list held for a map, the first entry of each key
     kept, in list order.  CQL: lgens is a Map<String, En1>; its keys,
     each with lgens.get(v). *)
  Fixpoint ag_first_entries (seen : list V) (l : list (V * En1))
      : list (V * En1) :=
    match l with
    | [] => []
    | (v, en) :: l' =>
        if existsb (fun w => if V_eq_dec v w then true else false) seen
        then ag_first_entries seen l'
        else (v, en) :: ag_first_entries (v :: seen) l'
    end.

  (* The plan: the local FROM variables, each with its entity.
     CQL: new LinkedList<>(agg.lgens.keySet()), x = lgens.get(v). *)
  Definition ag_plan (g : agg) : list (V * En1) :=
    ag_first_entries [] (qa_lgens g).

  (* Each local variable added in turn by ev_extend, with `done` the
     variables before it and itself.  CQL:
       ret = EvalAlgebra.extend(ret, v, ddd, I, false, x, done,...);
       done.add(v); *)
  Fixpoint ag_local_loop (T : tables) (q : qfn) (b' : blk)
      (plan : list (V * En1)) (done : list V) (ret : list row)
      : erun (list row) :=
    match plan with
    | [] => ev_ok ret
    | (v, en) :: plan' =>
        ev_bind (ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   V_eq_dec En1_eq_dec T q b' (v :: done) v en ret)
          (fun ret' => ag_local_loop T q b' plan' (v :: done) ret')
    end.

  (* The local rows of the row r: r extended over the local FROM, with
     the WHERE of the extended block b'; `done` starts with the
     entity-sorted FROM variables of the block b.  CQL: ret.add(row);
     done.addAll(this.Q.ens.get(en2).gens.keySet()); the plan loop. *)
  Definition ag_local_rows_ord (po : list (V * En1) -> list (V * En1))
      (T : tables) (q : qfn) (b b' : blk) (g : agg)
      (r : row) : erun (list row) :=
    ag_local_loop T q b' (po (ag_plan g))
      (map fst (qb_gens_of (qb_from b))) [r].

  (* The same with the plan in written order. *)
  Definition ag_local_rows (T : tables) (q : qfn) (b b' : blk) (g : agg)
      (r : row) : erun (list row) :=
    ag_local_rows_ord (fun l => l) T q b b' g r.

  (* ---------------------------------------------------------------- *)
  (* The two orders and their contract.                                *)
  (* ---------------------------------------------------------------- *)

  (* A plan order may only reorder the plan: CQL's plan is the key set
     of lgens, each key once. *)
  Definition ag_plan_order_ok (po : list (V * En1) -> list (V * En1))
      : Prop :=
    forall l, Permutation l (po l).

  (* A row order may only reorder a group: CQL folds over the rows
     extend made, each once. *)
  Definition ag_row_order_ok (ro : row -> list row -> list row) : Prop :=
    forall r l, Permutation l (ro r l).

  (* The defaults: the written plan order; the rows as ev_extend lists
     them (sat_en order). Not CQL's order: no source gives that. *)
  Definition ag_plan_as_written : list (V * En1) -> list (V * En1) :=
    fun l => l.

  Definition ag_rows_as_found : row -> list row -> list row :=
    fun _ l => l.

  (* ---------------------------------------------------------------- *)
  (* Reading zero, return terms and op.                                *)
  (* ---------------------------------------------------------------- *)

  (* A block term read in the row r and turned into a value of I's type
     algebra.  CQL: I.algebra().intoY(trans1x(x, t, I,...)), then
     js.reduce (the identity here). *)
  Definition ag_read_in (T : tables) (Ta : ta) (r : row) (t : qtm)
      : erun ttm :=
    ev_bind (ev_trans1x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
               V_eq_dec T r t)
      (fun l => ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T Ta l).

  (* The same with no row (CQL: trans1x(null, t,...)), for zero and op:
     a row of the entity e with no cells, so a generator or labelled
     null of the block stops the run (es_no_cell), where CQL throws. *)
  Definition ag_read_null (T : tables) (Ta : ta) (e : En2) (t : qtm)
      : erun ttm :=
    ag_read_in T Ta (mk_eval_row e []) t.

  (* ---------------------------------------------------------------- *)
  (* The sort and the fold.                                            *)
  (* ---------------------------------------------------------------- *)

  (* CQL: a.obj() != null, an external value. *)
  Definition ag_is_obj (t : ttm) : bool :=
    match t with
    | t_obj _ _ => true
    | _ => false
    end.

  (* CQL: list.sort with the comparator Integer.compare(bb, aa): the
     external values first, the others after, each part in its order. *)
  Definition ag_sort (l : list ttm) : list ttm :=
    filter ag_is_obj l ++ filter (fun t => negb (ag_is_obj t)) l.

  (* op with ctx.first:= x and ctx.second:= y, at once; with the two
     names equal, the name gets y.  CQL: a map with
     put(ctx.first, result), then put(ctx.second, o); op.subst(subst):
     a substituted term is not substituted again. *)
  Fixpoint ag_subst2 (c1 c2 : V) (x y : ttm) (t : ttm) {struct t} : ttm :=
    match t with
    | t_var w =>
        if V_eq_dec w c2 then y
        else if V_eq_dec w c1 then x
        else t_var w
    | t_sym f args => t_sym f (map (ag_subst2 c1 c2 x y) args)
    | t_att a arg => t_att a (ag_subst2 c1 c2 x y arg)
    | t_fk k arg => t_fk k (ag_subst2 c1 c2 x y arg)
    | t_gen g => t_gen g
    | t_sk s => t_sk s
    | t_obj o ty => t_obj o ty
    end.

  (* The left fold from the first element; None on an empty list.
     CQL: result = it.next(); while (it.hasNext()) result =
     js.reduce(op.subst({ctx.first: result, ctx.second: it.next()})). *)
  Definition ag_fold (ctx : V * V) (op : ttm) (l : list ttm) : option ttm :=
    match l with
    | [] => None
    | x :: xs =>
        Some (fold_left (fun res o => ag_subst2 (fst ctx) (snd ctx) res o op)
                xs x)
    end.

  (* ---------------------------------------------------------------- *)
  (* The value of one aggregate at one row.                            *)
  (* ---------------------------------------------------------------- *)

  (* The value of the aggregate g of the attribute a (entity e, block
     b) at the row r: the extended block, the local rows, zero, the
     returns, op, the sort and the fold, in that order (CQL: the body of
     `for (Row row: ens.get(en2).second)`). *)
  Definition ag_value_ord (po : list (V * En1) -> list (V * En1))
      (ro : row -> list row -> list row)
      (T : tables) (Ta : ta) (q : qfn) (a : Att2) (e : En2)
      (b : blk) (g : agg) (r : row) : agg_run ttm :=
    ag_bind (match qa_ext_block V_eq_dec En1_eq_dec b g with
             | inl b' => ag_ok blk b'
             | inr c => ag_stop blk (ags_collision a c)
             end) (fun b' =>
    ag_bind (ag_of_ev (ag_local_rows_ord po T q b b' g r)) (fun ret =>
    ag_bind (ag_of_ev (ag_read_null T Ta e (qa_zero g))) (fun z =>
    ag_bind (ag_map (fun x => ag_of_ev (ag_read_in T Ta x (qa_ret g)))
                    (ro r ret))
            (fun vs =>
    ag_bind (ag_of_ev (ag_read_null T Ta e (qa_op g))) (fun op =>
    ag_of_option (ag_fold (qa_ctx g) op (ag_sort (z :: vs)))
                 (ags_no_first a)))))).

  (* The same with the default orders. *)
  Definition ag_value (T : tables) (Ta : ta) (q : qfn) (a : Att2) (e : En2)
      (b : blk) (g : agg) (r : row) : agg_run ttm :=
    ag_value_ord ag_plan_as_written ag_rows_as_found T Ta q a e b g r.

  (* ---------------------------------------------------------------- *)
  (* The aggregate table.                                              *)
  (* ---------------------------------------------------------------- *)

  (* The attributes given by an aggregate, each with its clause: the
     keys of aq_aggs, first entry each, whose return clause
     (aq_clause_of: a return term of the base comes first) is an
     aggregate. In the order of aq_aggs. *)
  Fixpoint ag_agg_entries (A : aqry) (seen : list Att2)
      (l : list (Att2 * agg)) : list (Att2 * agg) :=
    match l with
    | [] => []
    | (a, _) :: l' =>
        if existsb (fun c => if Att2_eq_dec a c then true else false) seen
        then ag_agg_entries A seen l'
        else match aq_clause_of Att2_eq_dec A a with
             | Some (inr g) => (a, g) :: ag_agg_entries A (a :: seen) l'
             | _ => ag_agg_entries A (a :: seen) l'
             end
    end.

  (* The values of one aggregate attribute a at every row of its entity
     e (CQL: en2 = Q.dst.atts.get(att).first; ens.get(en2).second), in
     the order of the rows. e not found, or no rows or no block for e:
     the run stops. *)
  Definition ag_table_of (po : list (V * En1) -> list (V * En1))
      (ro : row -> list row -> list row)
      (A : aqry) (T : tables) (Ta : ta) (q : qfn)
      (base : eout) (a : Att2) (g : agg) : agg_run (list (row * ttm)) :=
    ag_bind (ag_of_option
               (assoc_lookup Att2_eq_dec a (sch_atts (aq_dst A)))
               (ags_eval (es_att_not_in_dst a))) (fun et =>
    let e := fst et in
    ag_bind (ag_of_option (assoc_lookup En2_eq_dec e (evo_ens base))
                          (ags_eval (es_no_block e))) (fun pr =>
    ag_bind (ag_of_option (q_block_of En2_eq_dec (aq_base A) e)
                          (ags_eval (es_no_block e))) (fun b =>
    ag_map (fun r => ag_bind (ag_value_ord po ro T Ta q a e b g r) (fun v =>
                       ag_ok (row * ttm) (r, v)))
           (snd pr)))).

  (* The whole table, attribute by attribute.  CQL: aggs. *)
  Definition ag_table (po : list (V * En1) -> list (V * En1))
      (ro : row -> list row -> list row)
      (A : aqry) (T : tables) (Ta : ta) (q : qfn)
      (base : eout) : agg_run (list (Att2 * list (row * ttm))) :=
    ag_map (fun p => ag_bind (ag_table_of po ro A T Ta q base (fst p) (snd p))
                       (fun l => ag_ok (Att2 * list (row * ttm)) (fst p, l)))
           (ag_agg_entries A [] (aq_aggs A)).

  (* ---------------------------------------------------------------- *)
  (* Attribute values.  CQL: EvalAlgebra.att.                          *)
  (* ---------------------------------------------------------------- *)

  (* The first value in a table for a row equal to r (Row.equals). *)
  Fixpoint ag_row_lookup (r : row) (l : list (row * ttm)) : option ttm :=
    match l with
    | [] => None
    | (s, v) :: l' =>
        if eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r s
        then Some v else ag_row_lookup r l'
    end.

  (* The value of the target attribute a at the row r. A return term:
     read as eval_inst reads it (eval_att on the base query). An
     aggregate: its entry in the table (aggs.get(att).get(x)). No
     return clause: the run stops (es_no_att). *)
  Definition ag_att_value (A : aqry) (T : tables) (Ta : ta)
      (tbl : list (Att2 * list (row * ttm))) (a : Att2) (r : row)
      : agg_run ttm :=
    match aq_clause_of Att2_eq_dec A a with
    | None => ag_stop ttm (ags_eval (es_no_att a))
    | Some (inl _) =>
        ag_of_ev (eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
                   Sk_eq_dec (aq_base A) T Ta a r)
    | Some (inr _) =>
        ag_bind (ag_of_option (assoc_lookup Att2_eq_dec a tbl)
                              (ags_no_value a)) (fun l =>
        ag_of_option (ag_row_lookup r l) (ags_no_value a))
    end.

  (* The attributes of the full target out of e, in its order. *)
  Definition ag_atts_from (A : aqry) (e : En2) : list Att2 :=
    map fst (filter (fun p => if En2_eq_dec (fst (snd p)) e then true else false)
                    (sch_atts (aq_dst A))).

  (* ---------------------------------------------------------------- *)
  (* Eval.                                                             *)
  (* ---------------------------------------------------------------- *)

  (* What a finished run hands back.
       ago_base  eval_inst of the base query: rows (evo_ens), foreign
                 keys, the attributes given by return terms, I's type
                 algebra.
       ago_aggs  the aggregate table: aggregate attribute |-> (row of
                 its entity |-> value), the attributes in ag_agg_entries
                 order, the rows in evo_ens order.  CQL: aggs.
       ago_atts  row |-> (attribute of the full target out of the row's
                 entity |-> value), the rows in evo_ens order, the
                 attributes in the full target's order.  CQL: att. *)
  Record agg_out : Type := mk_agg_out {
    ago_base : eout;
    ago_aggs : list (Att2 * list (row * ttm));
    ago_atts : list (row * list (Att2 * ttm))
  }.

  (* Eval of the aggregating query A on I (tables T, type algebra Ta,
     decider q). First eval_inst on the base query, then the aggregate
     table (CQL: the constructor, after ens), then every attribute of
     the full target at every row. The first stop is reported. po and
     ro are the plan order and the row order (see the header). *)
  Definition agg_eval_ord (po : list (V * En1) -> list (V * En1))
      (ro : row -> list row -> list row)
      (A : aqry) (T : tables) (Ta : ta) (q : qfn)
      : agg_run agg_out :=
    ag_bind (ag_of_ev (eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                         V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                         Sk_eq_dec (aq_base A) T Ta q)) (fun base =>
    ag_bind (ag_table po ro A T Ta q base) (fun tbl =>
    let rows := List.concat (map (fun p => snd (snd p)) (evo_ens base)) in
    ag_bind (ag_map (fun r =>
               ag_bind (ag_map (fun a =>
                          ag_bind (ag_att_value A T Ta tbl a r) (fun v =>
                            ag_ok (Att2 * ttm) (a, v)))
                          (ag_atts_from A (er_en r))) (fun l =>
               ag_ok (row * list (Att2 * ttm)) (r, l)))
             rows) (fun atts =>
    ag_ok agg_out (mk_agg_out base tbl atts)))).

  (* The same with the default orders (written plan, sat_en rows). *)
  Definition agg_eval (A : aqry) (T : tables) (Ta : ta) (q : qfn)
      : agg_run agg_out :=
    agg_eval_ord ag_plan_as_written ag_rows_as_found A T Ta q.

  (* ---------------------------------------------------------------- *)
  (* Propositions about these definitions.                             *)
  (* ---------------------------------------------------------------- *)

  (* The sort only reorders. *)
  Definition ag_sort_perm_prop : Prop :=
    forall l : list ttm, Permutation l (ag_sort l).

  (* With no external value in the list, the sort changes nothing: the
     list is zero, then the returns in the order of the local rows. *)
  Definition ag_sort_no_obj_prop : Prop :=
    forall l : list ttm,
      (forall t, In t l -> ag_is_obj t = false) -> ag_sort l = l.

  (* The defaults meet the contract. *)
  Definition ag_default_orders_ok_prop : Prop :=
    ag_plan_order_ok ag_plan_as_written /\ ag_row_order_ok ag_rows_as_found.

  (* An empty group (no local row passes): the value is zero, once zero
     and op are read. For every plan order, and every row order that
     meets the contract. *)
  Definition ag_value_empty_group_prop : Prop :=
    forall (po : list (V * En1) -> list (V * En1))
           (ro : row -> list row -> list row),
    ag_row_order_ok ro ->
    forall (T : tables) (Ta : ta) (q : qfn) (a : Att2) (e : En2)
           (b b' : blk) (g : agg) (r : row),
      qa_ext_block V_eq_dec En1_eq_dec b g = inl b' ->
      ag_local_rows_ord po T q b b' g r = ev_ok [] ->
      ag_value_ord po ro T Ta q a e b g r =
        ag_bind (ag_of_ev (ag_read_null T Ta e (qa_zero g))) (fun z =>
        ag_bind (ag_of_ev (ag_read_null T Ta e (qa_op g))) (fun _ =>
        ag_ok ttm z)).

  (* No local FROM variable: the one local row is r itself, no WHERE
     equation is asked, and the value is op applied once to zero and
     the return term at r, the return first when it alone is an
     external value. For every pair of orders that meets the contract. *)
  Definition ag_value_no_local_from_prop : Prop :=
    forall (po : list (V * En1) -> list (V * En1))
           (ro : row -> list row -> list row),
    ag_plan_order_ok po -> ag_row_order_ok ro ->
    forall (T : tables) (Ta : ta) (q : qfn) (a : Att2) (e : En2)
           (b b' : blk) (g : agg) (r : row) (z v op : ttm),
      qa_lgens g = [] ->
      qa_ext_block V_eq_dec En1_eq_dec b g = inl b' ->
      ag_read_null T Ta e (qa_zero g) = ev_ok z ->
      ag_read_in T Ta r (qa_ret g) = ev_ok v ->
      ag_read_null T Ta e (qa_op g) = ev_ok op ->
      ag_value_ord po ro T Ta q a e b g r =
        ag_ok ttm
          (if ag_is_obj v && negb (ag_is_obj z)
           then ag_subst2 (fst (qa_ctx g)) (snd (qa_ctx g)) v z op
           else ag_subst2 (fst (qa_ctx g)) (snd (qa_ctx g)) z v op).

  (* A finished run's base part is eval_inst of the base query, for
     any orders at all. *)
  Definition agg_eval_base_prop : Prop :=
    forall (po : list (V * En1) -> list (V * En1))
           (ro : row -> list row -> list row)
           (A : aqry) (T : tables) (Ta : ta) (q : qfn) (o : agg_out),
      agg_eval_ord po ro A T Ta q = ag_ok agg_out o ->
      eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec (aq_base A) T Ta q
      = ev_ok (ago_base o).

End EvalAgg.

(* ------------------------------------------------------------------ *)
(* The propositions, closed.                                           *)
(* ------------------------------------------------------------------ *)

(* The sort only reorders. *)
Definition ag_sort_perm : Prop :=
  forall (V Ty Sym Att1 Sk Obj : Type),
  ag_sort_perm_prop V Ty Sym Att1 Sk Obj.

(* With no external value, the sort changes nothing. *)
Definition ag_sort_no_obj : Prop :=
  forall (V Ty Sym Att1 Sk Obj : Type),
  ag_sort_no_obj_prop V Ty Sym Att1 Sk Obj.

(* The default orders meet the contract. *)
Definition ag_default_orders_ok : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj : Type),
  ag_default_orders_ok_prop V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj.

(* An empty group gives zero, for every plan order and every row order
   meeting the contract. *)
Definition ag_value_empty_group : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}),
  ag_value_empty_group_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec.

(* No local FROM: op applied once to zero and the return at the row,
   for every pair of orders meeting the contract. *)
Definition ag_value_no_local_from : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}),
  ag_value_no_local_from_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec.

(* A finished run's base part is eval_inst of the base query, for any
   orders. *)
Definition agg_eval_base : Prop :=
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
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}),
  agg_eval_base_prop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec.
