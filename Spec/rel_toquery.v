(* Piece rel-toquery: toQuery F, the query that CQL builds from a mapping
   F: S -> T (CQL: QueryExpDeltaEval.extracted). The query goes from T
   to S: its source schema is F's target, its target schema F's source.
     - for each entity en of S, the block {v: F(en)} with no WHERE;
     - for each attribute att of S, with image lambda x. t, the term t
       with x replaced by the generator v;
     - for each foreign key fk of S, with image path p, the clause
       v |-> p applied to the generator v, and no labelled-null images.
   One variable name v is used in every block (CQL: the string "v");
   here the caller gives it.
   Not here: evaluating the query, that its evaluation is delta, the
   checks the Query constructor runs (totality, typing, equations,
   transforms), the options, redundancy removal, toCoQuery.
   Sources: CQL QueryExpDeltaEval.java,
   Query.makeQuery, Term.subst/mapGenSk/Fks; paper companion of a
   mapping; Lean gamma_companion.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.base_mapping Spec.rel_query.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section RelToQuery.

  (* The ten types of the mapping F: S -> T (base_mapping.v):
       V     names of variables                  (CQL: String)
       Ty    types of the typeside, shared        (CQL: Ty)
       Sym   typeside function symbols, shared    (CQL: Sym)
       En1, Fk1, Att1   entities, foreign keys, attributes of S
       En2, Fk2, Att2   entities, foreign keys, attributes of T
       Obj   external values. LEFT OPEN, as in base_term.v.
     The query built is a query from T to S (rel_query.v), so its
     source parameters are En2, Fk2, Att2 and its target ones En1, Fk1,
     Att1. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.

  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation qry :=
    (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En1 Fk1 Att1 Obj).
  Local Abbreviation qtm :=
    (Spec.rel_query.q_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation stm :=
    (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation qblk :=
    (Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation qfk :=
    (Spec.rel_query.q_fk V Ty Sym Fk2 Att2 Obj).

  (* Deciders of equality. V: to find the attribute's lambda variable
     (CQL: Map.get in Term.subst). En1, Fk1, Att1: to read F's images
     (CQL: F0.ens.get, F0.fks.get, F0.atts.get). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  (* ---------------------------------------------------------------- *)
  (* The pieces of one clause.                                         *)
  (* ---------------------------------------------------------------- *)

  (* The return term of an attribute: the image term t of lambda x. t,
     a schema term over T (no generators, no labelled nulls), read as a
     term of the block, with every variable x replaced by the generator
     g. Other variables stay variables; function symbols, attributes,
     foreign keys and external values are kept.
     CQL: F0.atts.get(att).third.mapGenSk(voidFn, voidFn)
.subst(singletonMap(F0.atts.get(att).first, Term.Gen(v))). *)
  Fixpoint tq_att_term (x g : V) (t : stm) {struct t} : qtm :=
    match t with
    | t_var y =>
        if V_eq_dec y x then t_gen g
        else t_var y
    | t_sym f args => t_sym f (map (tq_att_term x g) args)
    | t_att a u => t_att a (tq_att_term x g u)
    | t_fk k u => t_fk k (tq_att_term x g u)
    | t_gen e => match e with end
    | t_sk e => match e with end
    | t_obj o ty => t_obj o ty
    end.

  (* A path of foreign keys of T applied to the generator g, first key
     innermost: tq_path_term [k1;...; kn] g = kn(...(k1(g))).
     CQL: Term.Fks(F0.fks.get(fk).second, Term.Gen(v)), which runs
     for (Fk fk: fks) arg = Fk(fk, arg). *)
  Definition tq_path_term (path : list Fk2) (g : V) : qtm :=
    fold_left (fun r k => t_fk k r) path
      (t_gen g).

  (* The block of an entity of S whose image is en2: one FROM variable
     v of the T-entity en2, no WHERE equations.
     CQL: fr.put(v, Chc.inLeft(F0.ens.get(en)));
          ens.put(en, new Triple<>(fr, new THashSet<>(), ops)). *)
  Definition tq_block (v : V) (en2 : En2) : qblk :=
    Spec.rel_query.Build_q_block [(v, inl en2)] [].

  (* The clause of a foreign key of S whose image path is p: v |-> p(v),
     no labelled-null images.
     CQL: g.put(v, Term.Fks(F0.fks.get(fk).second, Term.Gen(v)));
          fks.put(fk, new Pair<>(g, ops)); sks.put(fk, new THashMap<>()). *)
  Definition tq_fk_clause (v : V) (path : list Fk2) : qfk :=
    Spec.rel_query.Build_q_fk [(v, tq_path_term path v)] [].

  (* ---------------------------------------------------------------- *)
  (* Failure.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* Why toQuery F cannot be built: an entity, attribute or foreign key
     of S that F gives no image. CQL fails there too: Chc.inLeft(null)
     fails its assertNotNull, F0.atts.get(att).third and
     F0.fks.get(fk).second dereference null. *)
  Inductive tq_missing : Type :=
  | tqm_no_en  (e : En1)    (* no image for the entity e *)
  | tqm_no_att (a : Att1)   (* no image for the attribute a *)
  | tqm_no_fk  (k : Fk1).   (* no image for the foreign key k *)

  (* ---------------------------------------------------------------- *)
  (* The three maps, in the order of S's lists.                        *)
  (* ---------------------------------------------------------------- *)

  (* One block per entity of S.  CQL: for (String en: F0.src.ens). *)
  Fixpoint tq_ens (v : V) (M : mp) (l : list En1)
    : list (En1 * qblk) + tq_missing :=
    match l with
    | [] => inl []
    | e :: l' =>
        match Spec.base_mapping.map_en_img En1_eq_dec M e with
        | None => inr (tqm_no_en e)
        | Some en2 =>
            match tq_ens v M l' with
            | inr err => inr err
            | inl r => inl ((e, tq_block v en2) :: r)
            end
        end
    end.

  (* One return term per attribute of S.
     CQL: for (Att att: F0.src.atts.keySet()). *)
  Fixpoint tq_atts (v : V) (M : mp) (l : list (Att1 * (En1 * Ty)))
    : list (Att1 * qtm) + tq_missing :=
    match l with
    | [] => inl []
    | (a, _) :: l' =>
        match Spec.base_mapping.map_att_img Att1_eq_dec M a with
        | None => inr (tqm_no_att a)
        | Some img =>
            match tq_atts v M l' with
            | inr err => inr err
            | inl r =>
                inl ((a, tq_att_term (Spec.base_mapping.ai_var img) v
                           (Spec.base_mapping.ai_term img)) :: r)
            end
        end
    end.

  (* One clause per foreign key of S.
     CQL: for (Fk fk: F0.src.fks.keySet()). *)
  Fixpoint tq_fks (v : V) (M : mp) (l : list (Fk1 * (En1 * En1)))
    : list (Fk1 * qfk) + tq_missing :=
    match l with
    | [] => inl []
    | (k, _) :: l' =>
        match Spec.base_mapping.map_fk_img Fk1_eq_dec M k with
        | None => inr (tqm_no_fk k)
        | Some (_, path) =>
            match tq_fks v M l' with
            | inr err => inr err
            | inl r => inl ((k, tq_fk_clause v path) :: r)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* toQuery.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* toQuery F, with v the one FROM variable name (CQL: "v").
     Source schema: F's target; target schema: F's source.
     CQL: Query.makeQuery(ens, atts, fks, sks, F0.dst, F0.src, ops).
     inr: the first missing image met, looking at the entities of S,
     then its attributes, then its foreign keys, each in list order
     (CQL's three loops, in that order). *)
  Definition to_query (v : V) (M : mp) : qry + tq_missing :=
    let S := Spec.base_mapping.map_src M in
    match tq_ens v M (Spec.base_schema.sch_ens S) with
    | inr err => inr err
    | inl ens =>
        match tq_atts v M (Spec.base_schema.sch_atts S) with
        | inr err => inr err
        | inl atts =>
            match tq_fks v M (Spec.base_schema.sch_fks S) with
            | inr err => inr err
            | inl fks =>
                inl (Spec.rel_query.Build_query
                       (Spec.base_mapping.map_dst M) S ens atts fks)
            end
        end
    end.

End RelToQuery.

Arguments tq_att_term {V Ty Sym Fk2 Att2 Obj} _ _ _ _.
Arguments tq_path_term {V Ty Sym Fk2 Att2 Obj} _ _.
Arguments tq_block {V Ty Sym En2 Fk2 Att2 Obj} _ _.
Arguments tq_fk_clause {V Ty Sym Fk2 Att2 Obj} _ _.
Arguments tq_missing En1 Fk1 Att1 : clear implicits.
Arguments tqm_no_en {En1 Fk1 Att1} e.
Arguments tqm_no_att {En1 Fk1 Att1} a.
Arguments tqm_no_fk {En1 Fk1 Att1} k.
Arguments tq_ens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _.
Arguments tq_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _.
Arguments tq_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _.
Arguments to_query {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _ _.
