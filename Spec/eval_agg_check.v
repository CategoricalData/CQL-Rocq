(* Piece eval-agg-check: the checks CQL runs on an aggregating query
   A: S -> T (eval_agg_query.v) when it is read and built, as one
   function that answers "ok", "ok, equations not checked", or the first
   reason for refusing.
   In CQL's order (QueryExpRaw.eval0, then Query.makeQuery2, then the
   Query constructor and Query.validate):
     0. the gate: with allow_aggregation_unsafe false, a query with an
        aggregate is refused before anything else (eval0);
     1. two departures from CQL, named in statement.md: two aggregate
        clauses for one attribute, and a return term and an aggregate
        clause for one attribute, are refused;
     2. each aggregate clause (processAtt's checks, on typed terms):
        the attribute is a target attribute, its entity has a block,
        zero and op are well typed at the attribute's type in the
        block's variables with both lambda variables of that type, the
        local FROM names are new, the return term is well typed at the
        attribute's type and the two sides of each local WHERE equation
        are well typed at one sort in the block extended by the local
        FROM. Well typed is term_type of base_term_type.v, which asks
        every symbol to be given exactly as many arguments as its arity;
     3. "Elim Redundant": with query_remove_redundancy true, a query
        with an aggregate whose blocks' WHERE holds a redundant variable
        is refused (makeQuery2, elimRedundant);
     4. the base query's steps 1 to 3 of eval_query_check.v: totality,
        each block's frozen instance, each foreign key's transform;
     5. unless the query-level dont_validate_unsafe is true
        (Query.validate):
        a. each return term has a sort (eval_query_check.v step 4a);
        b. each aggregate's extended block (Agg.toFrozen) is made without
           a collision and its frozen instance is well sorted;
        c. each target equation of the full target, as eval_query_check.v
           step 4b; transT meeting an aggregate attribute is refused
           (CQL: Util.anomaly);
        d. each foreign key's transform again (step 4c).
   The input is typed terms. Not here: CQL's inference of typed terms
   from raw names (RawTerm.infer1x), evaluation, reading the literal
   syntax, the base blocks' own reading, redundancy removal itself,
   message texts.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_decide
  Spec.base_collage Spec.base_transform_check Spec.rel_query
  Spec.eval_query_check Spec.eval_query_redundancy Spec.eval_agg_query.

(* Coq warns that no "All" scheme is registered for a type nested in
   another. Nothing here uses such a scheme. *)
Set Warnings "-register-all".
Local Open Scope bool_scope.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section EvalAggCheck.

  (* The ten types of eval_agg_query.v, and Cls, the classes of external
     values (as in eval_query_check.v). *)
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.

  Local Abbreviation AQ :=
    (Spec.eval_agg_query.agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation AGG :=
    (Spec.eval_agg_query.q_agg V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation QRY :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation BLK := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qtm  := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation QEQ  := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation ttm  := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation teq  := (Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation SCH1 := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation srt1 := (Spec.base_term_type.sort Ty En1).
  Local Abbreviation reason1 :=
    (Spec.base_term_type.type_reason V Ty En1 Sym Fk1 Att1 V V Obj Cls).
  Local Abbreviation TR1 :=
    (Spec.base_term_type.type_result V Ty En1 Sym Fk1 Att1 V V Obj Cls).
  Local Abbreviation QBE :=
    (Spec.eval_query_check.q_block_error V Ty En1 Sym Fk1 Att1 Obj Cls).
  Local Abbreviation EQCE :=
    (Spec.eval_query_check.eqc_error V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls).
  Local Abbreviation EQCR :=
    (Spec.eval_query_check.eqc_result V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls).
  Local Abbreviation AGE := (Spec.eval_agg_query.agg_error V En1 En2 Att2).
  Local Abbreviation COL :=
    (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj).

  (* As in eval_query_check.v: the classes of the external types of the
     source and target typesides, the test of an external value against
     a class, the deciders, the deciders' step limit. *)
  Variable src_java_tys : list (Ty * Cls).
  Variable dst_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Variable d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj COL.
  Variable fuel : nat.

  (* The checks of eval_query_check.v, with this section's
     arguments. *)
  Local Abbreviation E_totality :=
    (Spec.eval_query_check.q_totality V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       En2_eq_dec Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation E_blocks :=
    (Spec.eval_query_check.q_blocks_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec).
  Local Abbreviation E_fks_built :=
    (Spec.eval_query_check.q_fks_built V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation E_fks_again :=
    (Spec.eval_query_check.q_fks_again V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec d_of fuel).
  Local Abbreviation E_atts :=
    (Spec.eval_query_check.q_atts_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec).
  Local Abbreviation E_block :=
    (Spec.eval_query_check.q_block_check V Ty En1 Sym Fk1 Att1 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation E_block_eq :=
    (Spec.eval_query_check.q_block_eq_check V Ty En1 Sym Fk1 Att1 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation E_decls :=
    (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
       src_java_tys).
  Local Abbreviation E_ftype :=
    (Spec.eval_query_check.q_frozen_type V Ty En1 Sym Fk1 Att1 Obj Cls
       src_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec).
  Local Abbreviation E_teq :=
    (Spec.eval_query_check.q_teq_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
       Fk2_eq_dec Att2_eq_dec d_of fuel).
  Local Abbreviation E_dst_type :=
    (Spec.eval_query_check.q_dst_type V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       dst_java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
       Fk2_eq_dec Att2_eq_dec).
  Local Abbreviation E_check :=
    (@Spec.eval_query_check.eval_query_check V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
       src_java_tys dst_java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       d_of fuel).

  (* ---------------------------------------------------------------- *)
  (* The answers.                                                      *)
  (* ---------------------------------------------------------------- *)

  (* Why an aggregating query is refused. The attribute a names the
     aggregate return clause the reason is about. *)
  Inductive agc_error : Type :=
  | age_gate
      (* allow_aggregation_unsafe is false and there is an aggregate.
         CQL: "To enable aggregation, set allow_aggregation_unsafe=true
         globally.  Aggregation is not functorial." *)
  | age_two_aggs (a : Att2)
      (* a has two aggregate clauses (a departure; statement.md) *)
  | age_term_and_agg (a : Att2)
      (* a has a return term and an aggregate clause (a departure) *)
  | age_not_att (a : Att2)
      (* CQL: "Not a target attribute: " + a *)
  | age_no_block (a : Att2) (e : En2)
      (* a's entity e has no block.  CQL: "Not an entity: "... *)
  | age_zero_type (a : Att2) (w : qtm) (r : reason1)
      (* zero is not well typed in its context: term_type stops at the
         subterm w for the reason r (a symbol given another number of
         arguments than its arity is one such reason, tr_sym_arity) *)
  | age_zero_sort (a : Att2) (s : srt1)
      (* zero has the sort s, not a's type *)
  | age_op_type (a : Att2) (w : qtm) (r : reason1)
  | age_op_sort (a : Att2) (s : srt1)
      (* the same two for op *)
  | age_lfrom_block_var (a : Att2) (x : V)
      (* the local FROM variable x is a variable of the block.
         CQL: "Duplicate FROM variable: " + x *)
  | age_lfrom_repeat (a : Att2) (x : V)
      (* x is a local FROM variable twice.  CQL: the same message *)
  | age_ret_type (a : Att2) (w : qtm) (r : reason1)
  | age_ret_sort (a : Att2) (s : srt1)
      (* the same two as for zero, for the return term *)
  | age_leq (a : Att2) (err : QBE)
      (* a local WHERE equation: a side is not well typed (qbe_eq_side),
         or the two sides have different sorts (qbe_eq_sorts) *)
  | age_elim_redundant
      (* CQL: "Elim Redundant" *)
  | age_base (err : EQCE)
      (* a check of eval_query_check.v refuses *)
  | age_ext (a : Att2) (err : AGE)
      (* a's extended block cannot be made (eval_agg_query.v
         aq_agg_block); after step 2 only a collision can be met.
         CQL: "Collision on "... *)
  | age_ext_block (a : Att2) (err : QBE)
      (* the frozen instance of a's extended block is not well sorted.
         CQL: Instance.validateNoTalg *)
  | age_teq_agg (e : teq) (a : Att2).
      (* transT meets the aggregate attribute a in the target equation e.
         CQL: Util.anomaly, "Anomaly: please report" *)

  Inductive agc_result : Type :=
  | agc_ok
  | agc_skipped
      (* everything before Query.validate passed; dont_validate_unsafe
         was true, so Query.validate was not run *)
  | agc_bad (err : agc_error).

  (* The answer of eval_query_check.v as an answer here. *)
  Definition agc_of_eqc (r : EQCR) : agc_result :=
    match r with
    | Spec.eval_query_check.eqc_ok => agc_ok
    | Spec.eval_query_check.eqc_skipped => agc_skipped
    | Spec.eval_query_check.eqc_bad err => agc_bad (age_base err)
    end.

  (* ---------------------------------------------------------------- *)
  (* The base query and the full query.                                *)
  (* ---------------------------------------------------------------- *)

  (* The base query: A's blocks, return terms and foreign-key clauses,
     on the full target with the aggregate attributes removed. *)
  Definition ac_base (A : AQ) : QRY :=
    Spec.rel_query.Build_query
      (Spec.eval_agg_query.aq_src A)
      (Spec.eval_agg_query.sch_remove_atts Att2_eq_dec
         (Spec.eval_agg_query.aq_agg_atts A) (Spec.eval_agg_query.aq_dst A))
      (Spec.rel_query.q_ens (Spec.eval_agg_query.aq_base A))
      (Spec.rel_query.q_atts (Spec.eval_agg_query.aq_base A))
      (Spec.rel_query.q_fks (Spec.eval_agg_query.aq_base A)).

  (* The same on the full target: the query whose target equations
     Query.validate checks (CQL: dst.eqs). *)
  Definition ac_full (A : AQ) : QRY :=
    Spec.rel_query.Build_query
      (Spec.eval_agg_query.aq_src A)
      (Spec.eval_agg_query.aq_dst A)
      (Spec.rel_query.q_ens (Spec.eval_agg_query.aq_base A))
      (Spec.rel_query.q_atts (Spec.eval_agg_query.aq_base A))
      (Spec.rel_query.q_fks (Spec.eval_agg_query.aq_base A)).

  (* ---------------------------------------------------------------- *)
  (* 1. The two departures.                                            *)
  (* ---------------------------------------------------------------- *)

  (* The first attribute of l met a second time. *)
  Fixpoint ac_repeat (seen l : list Att2) : option Att2 :=
    match l with
    | [] => None
    | a :: l' =>
        if Spec.base_term_type.mem_dec Att2_eq_dec a seen then Some a
        else ac_repeat (a :: seen) l'
    end.

  Definition ac_shape (A : AQ) : option agc_error :=
    match ac_repeat [] (Spec.eval_agg_query.aq_agg_atts A) with
    | Some a => Some (age_two_aggs a)
    | None =>
        Spec.eval_query_check.eqc_first (fun (a : Att2) =>
            if Spec.base_term_type.mem_dec Att2_eq_dec a
                 (map fst (Spec.rel_query.q_atts (Spec.eval_agg_query.aq_base A)))
            then Some (age_term_and_agg a) else None)
          (Spec.eval_agg_query.aq_agg_atts A)
    end.

  (* ---------------------------------------------------------------- *)
  (* 2. Reading an aggregate clause (QueryExpRaw.processAtt).          *)
  (* ---------------------------------------------------------------- *)

  (* x is one of the two lambda variables of the pair c. *)
  Definition ac_is_lam (c : V * V) (x : V) : bool :=
    if V_eq_dec x (fst c) then true
    else if V_eq_dec x (snd c) then true else false.

  (* A stored zero with each generator or labelled null named like a
     lambda variable read back as that variable. CQL stores zero as
     Query.freeze of the term it read, and freeze turns every variable,
     the lambda variables too, into a generator or a labelled null; in
     every zero CQL's reader accepts, a name of a lambda variable stands
     for the lambda variable. Used for zero
     only: op keeps the lambda variables as variables (freezeAgg). *)
  Fixpoint ac_unlam (c : V * V) (t : qtm) {struct t} : qtm :=
    match t with
    | Spec.base_term.t_var x => Spec.base_term.t_var x
    | Spec.base_term.t_gen x =>
        if ac_is_lam c x then Spec.base_term.t_var x else Spec.base_term.t_gen x
    | Spec.base_term.t_sk x =>
        if ac_is_lam c x then Spec.base_term.t_var x else Spec.base_term.t_sk x
    | Spec.base_term.t_sym f args =>
        let fix go (l : list qtm) : list qtm :=
          match l with
          | [] => []
          | u :: l' => ac_unlam c u :: go l'
          end in
        Spec.base_term.t_sym f (go args)
    | Spec.base_term.t_att a u => Spec.base_term.t_att a (ac_unlam c u)
    | Spec.base_term.t_fk k u => Spec.base_term.t_fk k (ac_unlam c u)
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    end.

  (* The variable map CQL types zero and op against (ens1x): every block
     variable with its sort, overridden by the two lambda variables with
     the type ty. Split, as term_type takes it, into the variables that
     stand for a type and those that stand for an entity. The override
     touches the variable map only: a block variable named like a lambda
     variable is still a generator or labelled null of the frozen
     declarations, as it stays in CQL's collage col. *)
  Definition ac_lam_ctxt (b : BLK) (c : V * V) (ty : Ty) : list (V * Ty) :=
    [(fst c, ty); (snd c, ty)] ++
    filter (fun p => negb (ac_is_lam c (fst p)))
      (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)).

  Definition ac_lam_ctxe (b : BLK) (c : V * V) : list (V * En1) :=
    filter (fun p => negb (ac_is_lam c (fst p)))
      (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)).

  (* The sort of a term in zero's or op's context: term_type on the
     block's frozen declarations (every block variable as a generator or
     labelled null, as in CQL's collage col, lambda-named ones included),
     in the variable map above. Op is typed as stored; zero after
     ac_unlam. Being well typed includes each symbol given exactly as
     many arguments as its arity (tr_sym_arity). *)
  Definition ac_lam_type (S : SCH1) (b : BLK) (c : V * V) (ty : Ty) (t : qtm)
      : TR1 :=
    Spec.base_term_type.term_type obj_test (E_decls S b)
      (ac_lam_ctxt b c ty) (ac_lam_ctxe b c)
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      V_eq_dec V_eq_dec t.

  (* The block extended by the local FROM only: the collage CQL types
     the return term and the local WHERE on. *)
  Definition ac_local_block (b : BLK) (g : AGG) : BLK :=
    Spec.rel_query.Build_q_block
      (Spec.rel_query.qb_from b ++
         map (fun p => (fst p, (inl (snd p) : En1 + Ty)))
           (Spec.eval_agg_query.qa_lgens g))
      (Spec.rel_query.qb_where b).

  (* The declarations the return term and the local WHERE are typed on:
     the frozen declarations of ac_local_block, with the entities of the
     local FROM counted as declared.  processAtt adds the local
     generators to the collage col with their entities and does not test
     here that those entities are declared; that test is validateNoTalg's,
     in Query.validate (age_ext_block). *)
  Definition ac_local_decls (S : SCH1) (b : BLK) (g : AGG)
      : Spec.base_term_type.term_decls Ty En1 Sym Fk1 Att1 V V Cls :=
    let d := E_decls S (ac_local_block b g) in
    Spec.base_term_type.Build_term_decls
      (Spec.base_term_type.td_sig d) (Spec.base_term_type.td_java_tys d)
      (Spec.base_term_type.td_ens d ++ map snd (Spec.eval_agg_query.qa_lgens g))
      (Spec.base_term_type.td_atts d) (Spec.base_term_type.td_fks d)
      (Spec.base_term_type.td_gens d) (Spec.base_term_type.td_sks d).

  (* The sort of the return term or of a side of a local WHERE equation:
     term_type with no variables on ac_local_decls. As for zero and op,
     full arity is part of being well typed (tr_sym_arity). *)
  Definition ac_local_type (S : SCH1) (b : BLK) (g : AGG) (t : qtm) : TR1 :=
    Spec.base_term_type.term_type obj_test (ac_local_decls S b g) [] []
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      V_eq_dec V_eq_dec t.

  (* One local WHERE equation: both sides have a sort, the same one.
     The error values are those of eval_query_check's block check. *)
  Definition ac_leq_check (S : SCH1) (b : BLK) (g : AGG)
      (e : Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj) : option QBE :=
    match ac_local_type S b g (Spec.base_instance.ieq_lhs e) with
    | Spec.base_term_type.type_bad w r =>
        Some (@Spec.eval_query_check.qbe_eq_side _ _ _ _ _ _ _ _
                e Spec.base_transform_check.tside_lhs w r)
    | Spec.base_term_type.type_ok sl =>
        match ac_local_type S b g (Spec.base_instance.ieq_rhs e) with
        | Spec.base_term_type.type_bad w r =>
            Some (@Spec.eval_query_check.qbe_eq_side _ _ _ _ _ _ _ _
                    e Spec.base_transform_check.tside_rhs w r)
        | Spec.base_term_type.type_ok sr =>
            if Spec.base_term_type.sort_eqb Ty_eq_dec En1_eq_dec sl sr
            then None
            else Some (@Spec.eval_query_check.qbe_eq_sorts _ _ _ _ _ _ _ _
                         e sl sr)
        end
    end.

  (* The local FROM variables in order: each is not a block variable
     (of either sort) and not an earlier local variable. *)
  Fixpoint ac_lfrom_check (a : Att2) (bv seen : list V) (l : list (V * En1))
      : option agc_error :=
    match l with
    | [] => None
    | p :: l' =>
        if Spec.base_term_type.mem_dec V_eq_dec (fst p) bv
        then Some (age_lfrom_block_var a (fst p))
        else if Spec.base_term_type.mem_dec V_eq_dec (fst p) seen
        then Some (age_lfrom_repeat a (fst p))
        else ac_lfrom_check a bv (fst p :: seen) l'
    end.

  (* A sort found, compared with the attribute's type. *)
  Definition ac_want (ty : Ty) (r : TR1) (bad : qtm -> reason1 -> agc_error)
      (wrong : srt1 -> agc_error) : option agc_error :=
    match r with
    | Spec.base_term_type.type_bad w why => Some (bad w why)
    | Spec.base_term_type.type_ok s =>
        if Spec.base_term_type.sort_eqb Ty_eq_dec En1_eq_dec s
             (Spec.base_term_type.s_ty ty)
        then None else Some (wrong s)
    end.

  (* One aggregate clause, in processAtt's order: the attribute, its
     block, zero (not well typed, or of another sort than the
     attribute's type), op (the same), the local FROM, the return term
     (the same), each local WHERE equation (a side not well typed, or the
     two sides of different sorts). *)
  Definition ac_read_one (A : AQ) (p : Att2 * AGG) : option agc_error :=
    let a := fst p in
    let g := snd p in
    let S := Spec.eval_agg_query.aq_src A in
    let c := Spec.eval_agg_query.qa_ctx g in
    match Spec.base_term_type.assoc_lookup Att2_eq_dec a
            (Spec.base_schema.sch_atts (Spec.eval_agg_query.aq_dst A)) with
    | None => Some (age_not_att a)
    | Some (e, ty) =>
    match Spec.rel_query.q_block_of En2_eq_dec (Spec.eval_agg_query.aq_base A) e with
    | None => Some (age_no_block a e)
    | Some b =>
    match ac_want ty (ac_lam_type S b c ty (ac_unlam c (Spec.eval_agg_query.qa_zero g)))
            (age_zero_type a) (age_zero_sort a) with
    | Some err => Some err
    | None =>
    match ac_want ty (ac_lam_type S b c ty (Spec.eval_agg_query.qa_op g))
            (age_op_type a) (age_op_sort a) with
    | Some err => Some err
    | None =>
    match ac_lfrom_check a (map fst (Spec.rel_query.qb_from b)) []
            (Spec.eval_agg_query.qa_lgens g) with
    | Some err => Some err
    | None =>
    match ac_want ty (ac_local_type S b g (Spec.eval_agg_query.qa_ret g))
            (age_ret_type a) (age_ret_sort a) with
    | Some err => Some err
    | None =>
        Spec.eval_query_check.eqc_first (fun w =>
            match ac_leq_check S b g w with
            | Some err => Some (age_leq a err)
            | None => None
            end) (Spec.eval_agg_query.qa_leqs g)
    end end end end end end.

  Definition ac_read (A : AQ) : option agc_error :=
    Spec.eval_query_check.eqc_first (ac_read_one A) (Spec.eval_agg_query.aq_aggs A).

  (* ---------------------------------------------------------------- *)
  (* 3. "Elim Redundant" (makeQuery2).                                 *)
  (* ---------------------------------------------------------------- *)

  (* findRedundant or findRedundantT finds a candidate in the blocks'
     WHERE (the local WHERE of an aggregate is not looked at). *)
  Definition ac_redundant (A : AQ) : bool :=
    let ens := Spec.rel_query.q_ens (Spec.eval_agg_query.aq_base A) in
    match Spec.eval_query_redundancy.qr_find En2_eq_dec
            (Spec.eval_query_redundancy.qr_gen_cand V_eq_dec) [] ens with
    | Some _ => true
    | None =>
        match Spec.eval_query_redundancy.qr_find En2_eq_dec
                (Spec.eval_query_redundancy.qr_sk_cand V_eq_dec) [] ens with
        | Some _ => true
        | None => false
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* 5. Query.validate on the aggregates and the target equations.      *)
  (* ---------------------------------------------------------------- *)

  (* Each aggregate's extended block, then its frozen instance. *)
  Definition ac_ext_check (A : AQ) : option agc_error :=
    Spec.eval_query_check.eqc_first (fun (p : Att2 * AGG) =>
        match Spec.eval_agg_query.aq_agg_block Att2_eq_dec V_eq_dec En1_eq_dec
                En2_eq_dec A (fst p) with
        | inr err => Some (age_ext (fst p) err)
        | inl b' =>
            match E_block (Spec.eval_agg_query.aq_src A) b' with
            | Some err => Some (age_ext_block (fst p) err)
            | None => None
            end
        end) (Spec.eval_agg_query.aq_aggs A).

  (* The attribute a refusal of eval_query_check.v names when transT
     finds no return term for it. *)
  Definition ac_no_return (err : EQCE) : option Att2 :=
    match err with
    | Spec.eval_query_check.qce_teq_carry _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (Spec.eval_query_check.qcf_no_return _ _ _ _ x) => Some x
    | _ => None
    end.

  (* Each target equation of the full target. transT meeting an
     aggregate attribute is that refusal. *)
  Definition ac_teqs_check (A : AQ) : option agc_error :=
    Spec.eval_query_check.eqc_first (fun (e : teq) =>
        match E_teq (ac_full A) e with
        | None => None
        | Some err =>
            match ac_no_return err with
            | Some x =>
                if Spec.eval_agg_query.att_in Att2_eq_dec
                     (Spec.eval_agg_query.aq_agg_atts A) x
                then Some (age_teq_agg e x) else Some (age_base err)
            | None => Some (age_base err)
            end
        end)
      (Spec.base_schema.sch_eqs (Spec.eval_agg_query.aq_dst A)).

  Definition ac_lift (r : option EQCE) : option agc_error :=
    match r with
    | Some err => Some (age_base err)
    | None => None
    end.

  (* ---------------------------------------------------------------- *)
  (* The whole check.                                                  *)
  (* ---------------------------------------------------------------- *)

  (* allow_agg: the global option allow_aggregation_unsafe.
     remove: the value of query_remove_redundancy for this query.
     fk_dv k: dont_validate_unsafe on the clause of k.
     q_dv: the query-level dont_validate_unsafe. *)
  Definition eval_agg_check (allow_agg remove : bool) (fk_dv : Fk2 -> bool)
      (q_dv : bool) (A : AQ) : agc_result :=
    if negb allow_agg && Spec.eval_agg_query.aq_has_agg A then agc_bad age_gate else
    match ac_shape A with
    | Some err => agc_bad err
    | None =>
    match ac_read A with
    | Some err => agc_bad err
    | None =>
    if remove && Spec.eval_agg_query.aq_has_agg A && ac_redundant A
    then agc_bad age_elim_redundant else
    match ac_lift (E_totality (ac_base A)) with
    | Some err => agc_bad err
    | None =>
    match ac_lift (E_blocks (ac_base A)) with
    | Some err => agc_bad err
    | None =>
    match ac_lift (E_fks_built fk_dv (ac_base A)) with
    | Some err => agc_bad err
    | None =>
    if q_dv then agc_skipped else
    match ac_lift (E_atts (ac_base A)) with
    | Some err => agc_bad err
    | None =>
    match ac_ext_check A with
    | Some err => agc_bad err
    | None =>
    match ac_teqs_check A with
    | Some err => agc_bad err
    | None =>
    match ac_lift (E_fks_again (ac_base A)) with
    | Some err => agc_bad err
    | None => agc_ok
    end end end end end end end end end.

  (* ---------------------------------------------------------------- *)
  (* What an answer means, as propositions.                            *)
  (* ---------------------------------------------------------------- *)

  (* An attribute occurs in a target term. *)
  Fixpoint ac_att_occurs (a : Att2) (t : ttm) {struct t} : bool :=
    match t with
    | Spec.base_term.t_att a' u =>
        if Att2_eq_dec a a' then true else ac_att_occurs a u
    | Spec.base_term.t_fk _ u => ac_att_occurs a u
    | Spec.base_term.t_sym _ args =>
        let fix go (l : list ttm) : bool :=
          match l with
          | [] => false
          | u :: l' => ac_att_occurs a u || go l'
          end in
        go args
    | _ => false
    end.

  (* What processAtt's checks accept of the aggregate clause g of a. *)
  Definition ac_agg_read (A : AQ) (a : Att2) (g : AGG) : Prop :=
    let S := Spec.eval_agg_query.aq_src A in
    let c := Spec.eval_agg_query.qa_ctx g in
    exists e ty b,
      Spec.base_term_type.assoc_lookup Att2_eq_dec a
        (Spec.base_schema.sch_atts (Spec.eval_agg_query.aq_dst A)) = Some (e, ty)
      /\ Spec.rel_query.q_block_of En2_eq_dec (Spec.eval_agg_query.aq_base A) e
           = Some b
      /\ ac_lam_type S b c ty (ac_unlam c (Spec.eval_agg_query.qa_zero g))
           = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
      /\ ac_lam_type S b c ty (Spec.eval_agg_query.qa_op g)
           = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
      /\ NoDup (map fst (Spec.eval_agg_query.qa_lgens g))
      /\ (forall x, In x (map fst (Spec.eval_agg_query.qa_lgens g)) ->
            ~ In x (map fst (Spec.rel_query.qb_from b)))
      /\ ac_local_type S b g (Spec.eval_agg_query.qa_ret g)
           = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
      /\ (forall w, In w (Spec.eval_agg_query.qa_leqs g) ->
            exists s,
              ac_local_type S b g (Spec.base_instance.ieq_lhs w)
                = Spec.base_term_type.type_ok s
              /\ ac_local_type S b g (Spec.base_instance.ieq_rhs w)
                = Spec.base_term_type.type_ok s).

  (* A block's frozen instance on S is well sorted (as in
     eval_query_check.v's q_blocks_sorted, for one block). *)
  Definition ac_block_sorted (S : SCH1) (b : BLK) : Prop :=
    (forall x en, In (x, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) ->
       In en (Spec.base_schema.sch_ens S))
    /\ (forall x ty, In (x, ty) (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)) ->
          In ty (Spec.base_sig.sig_sorts
                   (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))))
    /\ (forall w, In w (Spec.rel_query.qb_where b) ->
          exists s, E_ftype S b (Spec.base_instance.ieq_lhs w)
                      = Spec.base_term_type.type_ok s
                 /\ E_ftype S b (Spec.base_instance.ieq_rhs w)
                      = Spec.base_term_type.type_ok s).

  (* The gate: with allow_aggregation_unsafe false, a query with an
     aggregate is refused by the gate, whatever else holds. *)
  Definition agc_gate_prop : Prop :=
    forall remove fk_dv q_dv (A : AQ),
      Spec.eval_agg_query.aq_aggs A <> [] ->
      eval_agg_check false remove fk_dv q_dv A = agc_bad age_gate.

  (* With no aggregate, the answer is eval_query_check.v's on the query
     over the full target. *)
  Definition agc_no_agg_prop : Prop :=
    forall allow_agg remove fk_dv q_dv (A : AQ),
      Spec.eval_agg_query.aq_aggs A = [] ->
      eval_agg_check allow_agg remove fk_dv q_dv A
      = agc_of_eqc (E_check fk_dv q_dv (ac_full A)).

  (* The query-level switch: on, never agc_ok; off, never agc_skipped. *)
  Definition agc_switch_prop : Prop :=
    forall allow_agg remove fk_dv (A : AQ),
      eval_agg_check allow_agg remove fk_dv true A <> agc_ok
      /\ eval_agg_check allow_agg remove fk_dv false A <> agc_skipped.

  (* Accepted (agc_ok or agc_skipped): the gate is open or there is no
     aggregate; each aggregate attribute has one clause and no return
     term; each aggregate clause passes processAtt's checks
     (ac_agg_read: zero, op and the return term well typed at the
     attribute's type, the local FROM names new, each local WHERE
     equation's sides well typed at one sort); with
     query_remove_redundancy
     true and an aggregate, no block WHERE has a redundant variable; the
     base query is total, its blocks well sorted and each foreign-key
     clause's transform valid with that clause's switch. *)
  Definition agc_accepted_prop : Prop :=
    forall allow_agg remove fk_dv q_dv (A : AQ),
      (eval_agg_check allow_agg remove fk_dv q_dv A = agc_ok
       \/ eval_agg_check allow_agg remove fk_dv q_dv A = agc_skipped) ->
      (allow_agg = true \/ Spec.eval_agg_query.aq_aggs A = [])
      /\ NoDup (Spec.eval_agg_query.aq_agg_atts A)
      /\ (forall a, In a (Spec.eval_agg_query.aq_agg_atts A) ->
            ~ Spec.base_term_type.has_key
                (Spec.rel_query.q_atts (Spec.eval_agg_query.aq_base A)) a)
      /\ (forall a g, In (a, g) (Spec.eval_agg_query.aq_aggs A) ->
            ac_agg_read A a g)
      /\ (remove = true -> Spec.eval_agg_query.aq_aggs A <> [] ->
            Spec.eval_query_redundancy.qr_find En2_eq_dec
              (Spec.eval_query_redundancy.qr_gen_cand V_eq_dec) []
              (Spec.rel_query.q_ens (Spec.eval_agg_query.aq_base A)) = None
            /\ Spec.eval_query_redundancy.qr_find En2_eq_dec
                 (Spec.eval_query_redundancy.qr_sk_cand V_eq_dec) []
                 (Spec.rel_query.q_ens (Spec.eval_agg_query.aq_base A)) = None)
      /\ Spec.eval_query_check.q_total (ac_base A)
      /\ Spec.eval_query_check.q_blocks_sorted src_java_tys obj_test
           V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec (ac_base A)
      /\ (forall k, Spec.base_term_type.has_key
                      (Spec.rel_query.q_fks (Spec.eval_agg_query.aq_base A)) k ->
            Spec.eval_query_check.q_fk_valid src_java_tys obj_test
              V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec d_of fuel (fk_dv k) (ac_base A) k).

  (* agc_ok, besides the above: the query-level switch was off; each
     return term has a sort; each aggregate's extended block is made and
     its frozen instance is well sorted; each target equation of the
     full target is respected; each foreign-key clause's transform is
     valid with the decider part on; and no type-sorted target equation
     (the ones transT carries) holds an aggregate attribute. *)
  Definition agc_ok_prop : Prop :=
    forall allow_agg remove fk_dv q_dv (A : AQ),
      eval_agg_check allow_agg remove fk_dv q_dv A = agc_ok ->
      q_dv = false
      /\ Spec.eval_query_check.q_returns_sorted src_java_tys obj_test
           V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Att2_eq_dec (ac_base A)
      /\ (forall a g, In (a, g) (Spec.eval_agg_query.aq_aggs A) ->
            exists b', Spec.eval_agg_query.aq_agg_block Att2_eq_dec V_eq_dec
                         En1_eq_dec En2_eq_dec A a = inl b'
                       /\ ac_block_sorted (Spec.eval_agg_query.aq_src A) b')
      /\ (forall e, In e (Spec.base_schema.sch_eqs (Spec.eval_agg_query.aq_dst A)) ->
            Spec.eval_query_check.q_teq_respected dst_java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              d_of fuel (ac_full A) e)
      /\ (forall k, Spec.base_term_type.has_key
                      (Spec.rel_query.q_fks (Spec.eval_agg_query.aq_base A)) k ->
            Spec.eval_query_check.q_fk_valid src_java_tys obj_test
              V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec d_of fuel false (ac_base A) k)
      /\ (forall e ty a,
            In e (Spec.base_schema.sch_eqs (Spec.eval_agg_query.aq_dst A)) ->
            E_dst_type (ac_full A) e (Spec.base_schema.sch_eq_lhs e)
              = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty) ->
            In a (Spec.eval_agg_query.aq_agg_atts A) ->
            ac_att_occurs a (Spec.base_schema.sch_eq_lhs e) = false
            /\ ac_att_occurs a (Spec.base_schema.sch_eq_rhs e) = false).

End EvalAggCheck.

(* ------------------------------------------------------------------ *)
(* The propositions, closed.                                           *)
(* ------------------------------------------------------------------ *)

(* With allow_aggregation_unsafe false, a query with an aggregate is
   refused by the gate. *)
Definition agc_gate : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat),
  agc_gate_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.

(* With no aggregate, the answer is eval_query_check.v's on the query
   over the full target. *)
Definition agc_no_agg : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat),
  agc_no_agg_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.

(* The query-level dont_validate_unsafe: on, never agc_ok; off, never
   agc_skipped. *)
Definition agc_switch : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat),
  agc_switch_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.

(* What an accepted aggregating query (agc_ok or agc_skipped)
   satisfies. *)
Definition agc_accepted : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat),
  agc_accepted_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.

(* What an answer agc_ok means besides acceptance. *)
Definition agc_ok_validated : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (src_java_tys dst_java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj))
         (fuel : nat),
  agc_ok_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Cls
    src_java_tys dst_java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of fuel.
