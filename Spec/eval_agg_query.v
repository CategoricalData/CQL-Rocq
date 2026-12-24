(* Piece eval-agg-query: an aggregating query Q: S -> T held as a value.
   CQL holds one map Query.atts from every target attribute to
   Chc<Term, Agg>: a return term (Chc.inLeft) or an aggregate return
   clause (Chc.inRight, class Query.Agg). The rel-query `query`
   holds return terms only. Here an aggregating query is
     - a rel-query `query` (the base) whose target is the full
       target schema with the aggregate attributes removed,
     - the full target schema,
     - the aggregate return clauses, keyed by target attribute.
   This file holds: the aggregate return clause (Query.Agg); removing
   attributes from a schema; the aggregating query and how to build one
   from a full-target query; reading one return clause; hasAgg; the
   block extended by an aggregate's local FROM and WHERE (Agg.toFrozen,
   with Util.putAllSafely); small propositions about these.
   Not here: every check (eval-agg-check), evaluation (eval-agg-inst),
   reading the literal syntax.
   Sources: CQL Query.Agg, Query.atts,
   hasAgg, QueryExpRaw.processAtt, Query.freeze / freezeAgg,
   Util.putAllSafely, Frozen; rel_query.v, base_schema.v.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.rel_query.

(* ------------------------------------------------------------------ *)
(* Removing attributes from a schema.                                   *)
(* ------------------------------------------------------------------ *)

Section RemoveAtts.

  Variables V Ty En Sym Fk Att Obj : Type.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.

  (* a is one of the attributes in drop. *)
  Definition att_in (drop : list Att) (a : Att) : bool :=
    existsb (fun a' => if Att_eq_dec a a' then true else false) drop.

  (* The schema S with every attribute entry whose name is in drop left
     out. Typeside, entities, foreign keys and equations are kept as
     they are, in order; the other attribute entries keep their order. *)
  Definition sch_remove_atts (drop : list Att)
      (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      : Spec.base_schema.schema V Ty En Sym Fk Att Obj :=
    Spec.base_schema.Build_schema
      (Spec.base_schema.sch_ts S)
      (Spec.base_schema.sch_ens S)
      (Spec.base_schema.sch_fks S)
      (filter (fun p => negb (att_in drop (fst p)))
         (Spec.base_schema.sch_atts S))
      (Spec.base_schema.sch_eqs S).

  (* Proposition: an attribute entry is kept exactly when it is an entry
     of S and its name is not in drop. *)
  Definition sch_remove_atts_atts_prop : Prop :=
    forall (drop : list Att)
           (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
           (a : Att) (p : En * Ty),
      In (a, p) (Spec.base_schema.sch_atts (sch_remove_atts drop S)) <->
      (In (a, p) (Spec.base_schema.sch_atts S) /\ ~ In a drop).

End RemoveAtts.

Arguments att_in {Att} _ _ _.
Arguments sch_remove_atts {V Ty En Sym Fk Att Obj} _ _ _.
Arguments sch_remove_atts_atts_prop V Ty En Sym Fk Att Obj Att_eq_dec : clear implicits.

(* ------------------------------------------------------------------ *)
(* The aggregate return clause and the aggregating query.               *)
(* ------------------------------------------------------------------ *)

Section EvalAggQuery.

  (* As in rel_query.v: any ten types.
       V     names of variables, FROM variables and lambda variables
                                               (CQL: String)
       Ty    types                             (CQL: Ty)
       En1   source entities                   (CQL: En1)
       Sym   typeside function symbols         (CQL: Sym)
       Fk1   source foreign keys               (CQL: Fk1)
       Att1  source attributes                 (CQL: Att1)
       En2   target entities                   (CQL: En2)
       Fk2   target foreign keys               (CQL: Fk2)
       Att2  target attributes                 (CQL: Att2)
       Obj   external values, LEFT OPEN. *)
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type.

  Local Abbreviation qterm := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qeq := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation qblock := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tsch := (Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation ssch := (Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation ipres :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 V V Obj).

  (* An aggregate return clause.  CQL: Query.Agg, the six fields.
       qa_zero   the start value.                 CQL: zero
       qa_op     the combining term, in the two
                 lambda variables.                CQL: op
       qa_lgens  the local FROM variables, each
                 with a source entity.            CQL: lgens (Map<String, En1>)
       qa_leqs   the local WHERE equations.       CQL: leqs (a Set of Pairs)
       qa_ret    the term returned per local row. CQL: ret
       qa_ctx    the two lambda variable names,
                 in the order written after
                 `lambda`.                        CQL: ctx (Pair first, second)
     Terms are block terms (q_term). As CQL builds them (processAtt,
     Query.freeze / freezeAgg): in zero, ret and the local WHERE a
     type-sorted block variable is (t_sk x) and any other variable is
     (t_gen x); op keeps (t_var x) for the lambda variables. The type
     does not enforce this; nothing here depends on it. *)
  Record q_agg : Type := Build_q_agg {
    qa_zero  : qterm;
    qa_op    : qterm;
    qa_lgens : list (V * En1);
    qa_leqs  : list qeq;
    qa_ret   : qterm;
    qa_ctx   : V * V
  }.

  (* CQL's Agg.equals: all six fields equal, lgens as a map and leqs as
     a set (order and repeats do not count). Coq's own equality on
     q_agg also counts list order; this is the order-free reading. *)
  Definition qa_same (g1 g2 : q_agg) : Prop :=
    qa_zero g1 = qa_zero g2 /\
    qa_op g1 = qa_op g2 /\
    (forall p, In p (qa_lgens g1) <-> In p (qa_lgens g2)) /\
    (forall e, In e (qa_leqs g1) <-> In e (qa_leqs g2)) /\
    qa_ret g1 = qa_ret g2 /\
    qa_ctx g1 = qa_ctx g2.

  (* An aggregating query.
       aq_base  a rel-query query; its q_dst is the target schema with
                the aggregate attributes removed (aq_split), its q_atts
                the return terms of the other attributes.
       aq_dst   the full target schema.             CQL: dst
       aq_aggs  target attribute |-> its aggregate return clause.
                                                    CQL: the Chc.inRight
                                                    entries of atts
     The source, blocks and foreign-key clauses are those of aq_base. *)
  Record agg_query : Type := Build_agg_query {
    aq_base : qry;
    aq_dst  : tsch;
    aq_aggs : list (Att2 * q_agg)
  }.

  (* The aggregate attributes, in order. *)
  Definition aq_agg_atts (A : agg_query) : list Att2 :=
    map fst (aq_aggs A).

  (* The source schema.  CQL: src. *)
  Definition aq_src (A : agg_query) : ssch :=
    Spec.rel_query.q_src (aq_base A).

  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  (* The shape the base is meant to have: its target is the full target
     with the aggregate attributes removed. A proposition, not a check
     (checks are eval-agg-check's). *)
  Definition aq_split (A : agg_query) : Prop :=
    Spec.rel_query.q_dst (aq_base A) =
    sch_remove_atts Att2_eq_dec (aq_agg_atts A) (aq_dst A).

  (* An aggregating query from a query Q over the full target (its q_atts
     the return terms) and the aggregate clauses: the base is Q with the
     aggregate attributes removed from its target. *)
  Definition agg_query_of (Q : qry) (aggs : list (Att2 * q_agg))
      : agg_query :=
    Build_agg_query
      (Spec.rel_query.Build_query
         (Spec.rel_query.q_src Q)
         (sch_remove_atts Att2_eq_dec (map fst aggs) (Spec.rel_query.q_dst Q))
         (Spec.rel_query.q_ens Q)
         (Spec.rel_query.q_atts Q)
         (Spec.rel_query.q_fks Q))
      (Spec.rel_query.q_dst Q)
      aggs.

  (* Proposition: agg_query_of gives the intended shape. *)
  Definition agg_query_of_split_prop : Prop :=
    forall (Q : qry) (aggs : list (Att2 * q_agg)),
      aq_split (agg_query_of Q aggs).

  (* ---------------------------------------------------------------- *)
  (* The return clauses as CQL's one map, and hasAgg.                  *)
  (* ---------------------------------------------------------------- *)

  (* Every return clause, as CQL's Query.atts: the return terms of the
     base (inl, CQL Chc.inLeft), then the aggregates (inr, CQL
     Chc.inRight). *)
  Definition aq_ret_clauses (A : agg_query)
      : list (Att2 * (qterm + q_agg)) :=
    map (fun p => (fst p, inl (snd p))) (Spec.rel_query.q_atts (aq_base A)) ++
    map (fun p => (fst p, inr (snd p))) (aq_aggs A).

  (* The return clause of a target attribute.  CQL: atts.get(att2).
     The first entry counts, so a return term of the base comes before
     an aggregate for the same attribute; a query with both is one the
     check refuses. *)
  Definition aq_clause_of (A : agg_query) (a : Att2)
      : option (qterm + q_agg) :=
    Spec.base_term_type.assoc_lookup Att2_eq_dec a (aq_ret_clauses A).

  (* The aggregate return clause of a target attribute, if any. *)
  Definition aq_agg_of (A : agg_query) (a : Att2) : option q_agg :=
    Spec.base_term_type.assoc_lookup Att2_eq_dec a (aq_aggs A).

  (* CQL: Query.hasAgg: some return clause is not a term. *)
  Definition aq_has_agg (A : agg_query) : bool :=
    existsb (fun p => match snd p with inl _ => false | inr _ => true end)
      (aq_ret_clauses A).

  (* Proposition: hasAgg holds exactly when there is an aggregate
     clause. *)
  Definition aq_has_agg_iff_prop : Prop :=
    forall A : agg_query, aq_has_agg A = true <-> aq_aggs A <> [].

  (* ---------------------------------------------------------------- *)
  (* The block extended by an aggregate (Agg.toFrozen).                *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.

  (* A collision in Util.putAllSafely: a local FROM variable x is
     already a generator, of entity `was`, and is given entity
     `becomes` <> was.  CQL: "Collision on " + k + " was " + v +
     " becomes " + v2. *)
  Inductive agg_collision : Type :=
  | ac_collision (x : V) (was becomes : En1).

  (* Why the extended block of a target attribute cannot be made.
       ae_not_att a    a is not an attribute of the full target schema.
       ae_no_block e   the target entity e has no block.
       ae_no_agg a     the attribute a has no aggregate clause.
       ae_collision c  the extension meets the collision c. *)
  Inductive agg_error : Type :=
  | ae_not_att (a : Att2)
  | ae_no_block (e : En2)
  | ae_no_agg (a : Att2)
  | ae_collision (c : agg_collision).

  (* Util.putAllSafely(m, l), returning the entries it adds: in the order
     of l, a key absent from m (as grown so far) is added; a key present
     with the same entity adds nothing; a key present with another entity
     is a collision. *)
  Fixpoint qa_new_gens (m l : list (V * En1))
      : list (V * En1) + agg_collision :=
    match l with
    | [] => inl []
    | p :: l' =>
        match Spec.base_term_type.assoc_lookup V_eq_dec (fst p) m with
        | None =>
            match qa_new_gens (m ++ [p]) l' with
            | inl r => inl (p :: r)
            | inr e => inr e
            end
        | Some en0 =>
            if En1_eq_dec en0 (snd p) then qa_new_gens m l'
            else inr (ac_collision (fst p) en0 (snd p))
        end
    end.

  (* CQL: Agg.toFrozen(schema, options, frozen): generators those of fr
     then the local FROM variables putAllSafely adds; labelled nulls
     those of fr; equations those of fr then the local WHERE; on the
     schema S. *)
  Definition qa_to_frozen (S : ssch) (fr : ipres) (g : q_agg)
      : ipres + agg_collision :=
    match qa_new_gens (Spec.base_instance.inst_gens fr) (qa_lgens g) with
    | inl new =>
        inl (Spec.base_instance.Build_inst_pres S
               (Spec.base_instance.inst_gens fr ++ new)
               (Spec.base_instance.inst_sks fr)
               (Spec.base_instance.inst_eqs fr ++ qa_leqs g))
    | inr e => inr e
    end.

  (* The same as a block (a q_block, for rel_query.v and eval_inst.v):
     FROM the block's FROM then the added local variables, each of its
     entity; WHERE the block's WHERE then the local WHERE. *)
  Definition qa_ext_block (b : qblock) (g : q_agg) : qblock + agg_collision :=
    match qa_new_gens (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b))
            (qa_lgens g) with
    | inl new =>
        inl (Spec.rel_query.Build_q_block
               (Spec.rel_query.qb_from b ++
                  map (fun p => (fst p, (inl (snd p) : En1 + Ty))) new)
               (Spec.rel_query.qb_where b ++ qa_leqs g))
    | inr e => inr e
    end.

  (* Proposition: the frozen instance of the extended block is toFrozen of
     the block's frozen instance. *)
  Definition qa_ext_block_frozen_prop : Prop :=
    forall (S0 S : ssch) (b : qblock) (g : q_agg),
      qa_to_frozen S (Spec.rel_query.qb_frozen S0 b) g =
      match qa_ext_block b g with
      | inl b' => inl (Spec.rel_query.qb_frozen S b')
      | inr e => inr e
      end.

  (* The extended block of a target attribute a, as Query.validate takes
     it: the entity e of a in the full target, the block of e, the
     aggregate clause of a, then the extension. inr: the first thing
     missing, in that order, or the collision. *)
  Definition aq_agg_block (A : agg_query) (a : Att2) : qblock + agg_error :=
    match Spec.base_term_type.assoc_lookup Att2_eq_dec a
            (Spec.base_schema.sch_atts (aq_dst A)) with
    | None => inr (ae_not_att a)
    | Some (e, _) =>
        match Spec.rel_query.q_block_of En2_eq_dec (aq_base A) e with
        | None => inr (ae_no_block e)
        | Some b =>
            match aq_agg_of A a with
            | None => inr (ae_no_agg a)
            | Some g =>
                match qa_ext_block b g with
                | inl b' => inl b'
                | inr c => inr (ae_collision c)
                end
            end
        end
    end.

End EvalAggQuery.

Arguments q_agg V Ty En1 Sym Fk1 Att1 Obj : clear implicits.
Arguments Build_q_agg {V Ty En1 Sym Fk1 Att1 Obj} _ _ _ _ _ _.
Arguments qa_zero {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qa_op {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qa_lgens {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qa_leqs {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qa_ret {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qa_ctx {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qa_same {V Ty En1 Sym Fk1 Att1 Obj} _ _.
Arguments agg_query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : clear implicits.
Arguments Build_agg_query {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments aq_base {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_dst {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_aggs {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_agg_atts {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_src {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_split {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _.
Arguments agg_query_of {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments agg_query_of_split_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Att2_eq_dec : clear implicits.
Arguments aq_ret_clauses {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_clause_of {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments aq_agg_of {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments aq_has_agg {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments aq_has_agg_iff_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : clear implicits.
Arguments agg_collision V En1 : clear implicits.
Arguments ac_collision {V En1} x was becomes.
Arguments agg_error V En1 En2 Att2 : clear implicits.
Arguments ae_not_att {V En1 En2 Att2} a.
Arguments ae_no_block {V En1 En2 Att2} e.
Arguments ae_no_agg {V En1 En2 Att2} a.
Arguments ae_collision {V En1 En2 Att2} c.
Arguments qa_new_gens {V En1} _ _ _ _.
Arguments qa_to_frozen {V Ty En1 Sym Fk1 Att1 Obj} _ _ _ _ _.
Arguments qa_ext_block {V Ty En1 Sym Fk1 Att1 Obj} _ _ _ _.
Arguments qa_ext_block_frozen_prop V Ty En1 Sym Fk1 Att1 Obj V_eq_dec En1_eq_dec : clear implicits.
Arguments aq_agg_block {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* The propositions, closed.                                            *)
(* ------------------------------------------------------------------ *)

(* An attribute entry is kept by sch_remove_atts exactly when it is an
   entry of S and its name is not in drop. *)
Definition sch_remove_atts_atts : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y}),
  sch_remove_atts_atts_prop V Ty En Sym Fk Att Obj Att_eq_dec.

(* agg_query_of gives the intended shape (aq_split). *)
Definition agg_query_of_split : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type)
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}),
  agg_query_of_split_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj Att2_eq_dec.

(* hasAgg holds exactly when there is an aggregate clause. *)
Definition aq_has_agg_iff : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type),
  aq_has_agg_iff_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.

(* The frozen instance of the extended block is toFrozen of the block's
   frozen instance. *)
Definition qa_ext_block_frozen : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 Obj : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}),
  qa_ext_block_frozen_prop V Ty En1 Sym Fk1 Att1 Obj V_eq_dec En1_eq_dec.
