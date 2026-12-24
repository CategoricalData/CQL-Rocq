(* Piece rel-query: a query Q: S -> T held as a value, as CQL stores it
   (CQL: class Query, fields src, dst, ens, atts, fks, tys).
   A query from a source schema S to a target schema T gives
     - for each target entity e, a block Q(e): FROM variables, each of a
       source entity or a source type, and WHERE equations; the block
       read as an instance on S is CQL's "frozen" instance;
     - for each target attribute a: e -> t, a term of the block Q(e);
     - for each target foreign key f: e1 -> e2, a transform from the
       block Q(e2) to the block Q(e1) (contravariant, as in CQL): one
       term of Q(e1) for each FROM variable of Q(e2).
   This file is the data, the reading of one entry, the frozen instance
   of a block, and the transform of a foreign key built from the blocks.
   Not here: every check (totality, typing, equations, transforms valid),
   reading a query literal, redundancy removal, options, aggregates.
   Sources: CQL `Query` fields and constructor,
   `Frozen`, `LiteralTransform`, `Query.freeze`, `QueryExpRaw`; paper
   Def. 9.2 and the uber-queries of Section 9.8; Lean `Query`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance
  Spec.base_transform.

Section RelQuery.

  (* What a query is built from. Any ten types.
       V     names of variables; also the names of FROM variables,
             which are the generators and labelled nulls of a block
                                               (CQL: String)
       Ty    types of the typeside, shared    (CQL: Ty)
       En1   source entities                  (CQL: En1)
       Sym   typeside function symbols        (CQL: Sym)
       Fk1   source foreign keys              (CQL: Fk1)
       Att1  source attributes                (CQL: Att1)
       En2   target entities                  (CQL: En2)
       Fk2   target foreign keys              (CQL: Fk2)
       Att2  target attributes                (CQL: Att2)
       Obj   external values. LEFT OPEN, as in base_term.v. *)
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : Type.

  (* A term over the source schema whose generators and labelled nulls
     are FROM variables. CQL: Term<Ty, En1, Sym, Fk1, Att1, String, String>.
     A FROM variable x of an entity appears as (t_gen x), one of a type
     as (t_sk x) (CQL: Query.freeze). *)
  Definition q_term : Type := inst_term V Ty Sym Fk1 Att1 V V Obj.

  (* One WHERE equation. CQL: Pair<Term, Term> (Frozen.eqs). *)
  Definition q_eq : Type := inst_eq V Ty Sym Fk1 Att1 V V Obj.

  (* ---------------------------------------------------------------- *)
  (* The data.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* A block (one target entity's FROM / WHERE).
       qb_from   the FROM variables in order, each with its sort:
                 inl en = a source entity, inr ty = a source type.
                 CQL: LinkedHashMap<String, Chc<En1, Ty>>, the first
                 component of the constructor's Triple; its key order is
                 Frozen.order.
       qb_where  the WHERE equations.  CQL: Frozen.eqs. *)
  Record q_block : Type := Build_q_block {
    qb_from  : list (V * (En1 + Ty));
    qb_where : list q_eq
  }.

  (* The clause of one target foreign key: the images of the FROM
     variables of the block it comes from.
       qk_gens  entity-sorted FROM variable |-> its image.
                CQL: the first component of the constructor's
                Pair<Map<String, Term>, CqlOptions> (LiteralTransform gens).
       qk_sks   type-sorted FROM variable |-> its image.
                CQL: the constructor's argument sks (LiteralTransform sks). *)
  Record q_fk : Type := Build_q_fk {
    qk_gens : list (V * q_term);
    qk_sks  : list (V * q_term)
  }.

  (* A query.
       q_src   the source schema.                         CQL: src
       q_dst   the target schema.                         CQL: dst
       q_ens   target entity |-> its block.               CQL: ens
       q_atts  target attribute |-> its return term, a
               term of the block of the attribute's
               source entity.                             CQL: atts (the
               Chc.inLeft case; aggregates are not held)
       q_fks   target foreign key |-> its clause.         CQL: fks
     The three maps are lists of (key, value) read with assoc_lookup of
     base_term_type.v: the first entry of a key counts. *)
  Record query : Type := Build_query {
    q_src  : schema V Ty En1 Sym Fk1 Att1 Obj;
    q_dst  : schema V Ty En2 Sym Fk2 Att2 Obj;
    q_ens  : list (En2 * q_block);
    q_atts : list (Att2 * q_term);
    q_fks  : list (Fk2 * q_fk)
  }.

  (* ---------------------------------------------------------------- *)
  (* A block as an instance on the source schema (CQL: Frozen).        *)
  (* ---------------------------------------------------------------- *)

  (* The entity-sorted FROM variables, in order. CQL: Frozen.gens. *)
  Fixpoint qb_gens_of (l : list (V * (En1 + Ty))) : list (V * En1) :=
    match l with
    | [] => []
    | (x, inl en) :: l' => (x, en) :: qb_gens_of l'
    | (_, inr _) :: l' => qb_gens_of l'
    end.

  (* The type-sorted FROM variables, in order. CQL: Frozen.sks. *)
  Fixpoint qb_sks_of (l : list (V * (En1 + Ty))) : list (V * Ty) :=
    match l with
    | [] => []
    | (_, inl _) :: l' => qb_sks_of l'
    | (x, inr ty) :: l' => (x, ty) :: qb_sks_of l'
    end.

  (* The frozen instance of a block, on the schema S: generators the
     entity-sorted FROM variables, labelled nulls the type-sorted ones,
     equations the WHERE clause. CQL: new Frozen<>(ctx, eqs, src,...). *)
  Definition qb_frozen (S : schema V Ty En1 Sym Fk1 Att1 Obj) (b : q_block)
    : inst_pres V Ty En1 Sym Fk1 Att1 V V Obj :=
    Build_inst_pres S (qb_gens_of (qb_from b)) (qb_sks_of (qb_from b))
      (qb_where b).

  (* The block CQL stores for a source type ty (Query.tys): one FROM
     variable y of type ty and no equations. CQL names the variable
     "_y_"; here the caller gives the name. *)
  Definition q_ty_block (y : V) (ty : Ty) : q_block :=
    Build_q_block [(y, inr ty)] [].

  (* ---------------------------------------------------------------- *)
  (* Reading one entry. None when the key has no entry.                *)
  (* ---------------------------------------------------------------- *)

  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  (* The block of a target entity.  CQL: ens.get(en2). *)
  Definition q_block_of (Q : query) (e : En2) : option q_block :=
    assoc_lookup En2_eq_dec e (q_ens Q).

  (* The return term of a target attribute.  CQL: atts.get(att2). *)
  Definition q_att_of (Q : query) (a : Att2) : option q_term :=
    assoc_lookup Att2_eq_dec a (q_atts Q).

  (* The clause of a target foreign key.  CQL: fks.get(fk2). *)
  Definition q_fk_of (Q : query) (k : Fk2) : option q_fk :=
    assoc_lookup Fk2_eq_dec k (q_fks Q).

  (* ---------------------------------------------------------------- *)
  (* The transform of a target foreign key.                            *)
  (* ---------------------------------------------------------------- *)

  (* Why the transform of a foreign key cannot be built. *)
  Inductive q_missing : Type :=
  | qm_not_fk   (k : Fk2)   (* k is not a foreign key of the target schema *)
  | qm_no_block (e : En2)   (* the target entity e has no block *)
  | qm_no_fk    (k : Fk2).  (* the foreign key k has no clause *)

  (* For a target foreign key k: e1 -> e2 (sch_fks of the target), the
     transform from the frozen instance of Q(e2) to the frozen instance
     of Q(e1), with the images of k's clause. CQL, in the constructor:
       new LiteralTransform<>((x, t) -> fks.get(fk2).first.get(x),
         (x, t) -> www.get(x), this.ens.get(dst.fks.get(fk2).second),
         this.ens.get(dst.fks.get(fk2).first),...).
     inr: the first thing missing, looked for in the order: k in the
     target schema, the block of e2, the block of e1, k's clause. *)
  Definition q_fk_transform (Q : query) (k : Fk2)
    : transform V Ty En1 Sym Fk1 Att1 V V V V Obj + q_missing :=
    match assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) with
    | None => inr (qm_not_fk k)
    | Some (e1, e2) =>
        match q_block_of Q e2 with
        | None => inr (qm_no_block e2)
        | Some b2 =>
            match q_block_of Q e1 with
            | None => inr (qm_no_block e1)
            | Some b1 =>
                match q_fk_of Q k with
                | None => inr (qm_no_fk k)
                | Some c =>
                    inl (Build_transform (qb_frozen (q_src Q) b2)
                           (qb_frozen (q_src Q) b1) (qk_gens c) (qk_sks c))
                end
            end
        end
    end.

End RelQuery.

Arguments q_term V Ty Sym Fk1 Att1 Obj : clear implicits.
Arguments q_eq V Ty Sym Fk1 Att1 Obj : clear implicits.
Arguments q_block V Ty En1 Sym Fk1 Att1 Obj : clear implicits.
Arguments Build_q_block {V Ty En1 Sym Fk1 Att1 Obj} _ _.
Arguments qb_from {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments qb_where {V Ty En1 Sym Fk1 Att1 Obj} _.
Arguments q_fk V Ty Sym Fk1 Att1 Obj : clear implicits.
Arguments Build_q_fk {V Ty Sym Fk1 Att1 Obj} _ _.
Arguments qk_gens {V Ty Sym Fk1 Att1 Obj} _.
Arguments qk_sks {V Ty Sym Fk1 Att1 Obj} _.
Arguments query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj : clear implicits.
Arguments Build_query {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _.
Arguments q_src {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments q_dst {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments q_ens {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments q_atts {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments q_fks {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _.
Arguments qb_gens_of {V Ty En1} _.
Arguments qb_sks_of {V Ty En1} _.
Arguments qb_frozen {V Ty En1 Sym Fk1 Att1 Obj} _ _.
Arguments q_ty_block {V Ty En1 Sym Fk1 Att1 Obj} _ _.
Arguments q_block_of {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments q_att_of {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments q_fk_of {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments q_missing En2 Fk2 : clear implicits.
Arguments qm_not_fk {En2 Fk2} k.
Arguments qm_no_block {En2 Fk2} e.
Arguments qm_no_fk {En2 Fk2} k.
Arguments q_fk_transform {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _.
