(* Piece eval-query-id: the identity query `identity S`, as CQL builds it
   (CQL: Query.id, called from QueryExpId.eval0 with source and target
   both S).
   For each entity en of S, the block  from v:en  with no where
   equations; for each attribute att of S, the return term  v.att; for
   each foreign key fk of S, the clause  v -> v.fk  (no type-sorted
   variables to map).
   This file is the query value only. Not here: every check the Query
   constructor runs on it (totality, blocks, transforms: another piece),
   the per-type blocks the constructor adds (q_ty_block of rel_query.v),
   the options it carries, and the form `include a b`.
   Sources: CQL Query.id, QueryExpId;
   paper unit bimodule, Def. Data; Lean Bimodule.unit.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.rel_query.

#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section EvalQueryId.

  (* What the identity query is built from: those of one schema S.
       V    names of variables; v below is one of them   (CQL: String)
       Ty   types                                         (CQL: Ty)
       En   entities                                      (CQL: En)
       Sym  typeside function symbols                     (CQL: Sym)
       Fk   foreign keys                                  (CQL: Fk)
       Att  attributes                                    (CQL: Att)
       Obj  external values. LEFT OPEN, as in base_term.v. *)
  Variables V Ty En Sym Fk Att Obj : Type.

  (* The one FROM variable of every block, and the generator in every
     return term and foreign-key clause. CQL fixes it to the string "v"
     (String v = ("v")); here the caller gives it. *)
  Variable v : V.

  (* The block of an entity en:  from v:en, no where equations.
     CQL: from.put(v, Chc.inLeft(en)); new Triple<>(from,
     Collections.emptyList(), options). *)
  Definition query_id_block (en : En)
    : Spec.rel_query.q_block V Ty En Sym Fk Att Obj :=
    Spec.rel_query.Build_q_block [(v, inl en)] [].

  (* The return term of an attribute att:  v.att.
     CQL: Chc.inLeft(Term.Att(att, Term.Gen(v))). *)
  Definition query_id_att (a : Att)
    : Spec.rel_query.q_term V Ty Sym Fk Att Obj :=
    Spec.base_term.t_att a (Spec.base_term.t_gen v).

  (* The clause of a foreign key fk:  v -> v.fk, and no type-sorted
     FROM variables to map.
     CQL: h.put(v, Term.Fk(fk, Term.Gen(v))); sks0.put(fk, new THashMap<>()). *)
  Definition query_id_fk (k : Fk)
    : Spec.rel_query.q_fk V Ty Sym Fk Att Obj :=
    Spec.rel_query.Build_q_fk
      [(v, Spec.base_term.t_fk k (Spec.base_term.t_gen v))] [].

  (* The identity query on S: source S, target S, one block per entity of
     S, one return term per attribute of S, one clause per foreign key of
     S. Each entry depends only on its key, so the list order and any
     repeated key do not change what a lookup reads.
     CQL: Query.id(options, S, S), lines 1082-1107 of Query.java; the
     loops there run over S.ens, S.attsFrom(en), S.fksFrom(en). *)
  Definition query_id (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    : Spec.rel_query.query V Ty En Sym Fk Att En Fk Att Obj :=
    Spec.rel_query.Build_query S S
      (map (fun en => (en, query_id_block en)) (Spec.base_schema.sch_ens S))
      (map (fun p => (fst p, query_id_att (fst p)))
         (Spec.base_schema.sch_atts S))
      (map (fun p => (fst p, query_id_fk (fst p)))
         (Spec.base_schema.sch_fks S)).

End EvalQueryId.

Arguments query_id_block {V Ty En Sym Fk Att Obj} v en.
Arguments query_id_att {V Ty Sym Fk Att Obj} v a.
Arguments query_id_fk {V Ty Sym Fk Att Obj} v k.
Arguments query_id {V Ty En Sym Fk Att Obj} v S.

(* ------------------------------------------------------------------ *)
(* What reading the identity query gives (propositions, unproved).     *)
(* The decidable equalities are those the lookups of rel_query.v take. *)
(* ------------------------------------------------------------------ *)

(* An entity of S has the block from v:en; any other has none. *)
Definition query_id_block_of : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (en : En),
    (In en (Spec.base_schema.sch_ens S) ->
       Spec.rel_query.q_block_of En_eq_dec (query_id v S) en
         = Some (query_id_block v en)) /\
    (~ In en (Spec.base_schema.sch_ens S) ->
       Spec.rel_query.q_block_of En_eq_dec (query_id v S) en = None).

(* An attribute of S has the return term v.att; any other has none. *)
Definition query_id_att_of : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (a : Att),
    (In a (map fst (Spec.base_schema.sch_atts S)) ->
       Spec.rel_query.q_att_of Att_eq_dec (query_id v S) a
         = Some (query_id_att (Ty:=Ty) (Sym:=Sym) (Fk:=Fk) (Obj:=Obj) v a)) /\
    (~ In a (map fst (Spec.base_schema.sch_atts S)) ->
       Spec.rel_query.q_att_of Att_eq_dec (query_id v S) a = None).

(* A foreign key of S has the clause v -> v.fk; any other has none. *)
Definition query_id_fk_of : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
         (v : V) (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (k : Fk),
    (In k (map fst (Spec.base_schema.sch_fks S)) ->
       Spec.rel_query.q_fk_of Fk_eq_dec (query_id v S) k
         = Some (query_id_fk (Ty:=Ty) (Sym:=Sym) (Att:=Att) (Obj:=Obj) v k)) /\
    (~ In k (map fst (Spec.base_schema.sch_fks S)) ->
       Spec.rel_query.q_fk_of Fk_eq_dec (query_id v S) k = None).

