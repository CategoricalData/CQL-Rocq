(* Piece eval-query-comp: composing two queries [ Q1; Q2 ] by
   substitution, as CQL builds it (CQL: QueryExpCompose.doCompose, with
   its helpers trans and transT).
   Given Q1: S -> T and Q2: T -> U, the composite [ Q1; Q2 ]: S -> U
   has, for each entity e of U:
     - FROM: for each entity-sorted FROM variable v:e' of Q2(e), in
       sorted order, a fresh copy of every FROM variable of Q1(e')
       (entity-sorted ones sorted, then type-sorted ones sorted); then
       for each type-sorted FROM variable v:ty of Q2(e), in sorted
       order, one fresh variable of type ty. The fresh names are
       nm 0, nm 1,... (CQL: "vv0", "vv1",...), counted per block;
     - WHERE: the WHERE equations of each Q1(e') above, renamed (added
       twice, as CQL does); then each WHERE equation of Q2(e) carried
       over to S: an entity-sorted one once for each FROM variable of
       the Q1 block of its sort, a type-sorted one once;
   for each attribute of U, Q2's return term carried over to S; for
   each foreign key of U, a clause built from Q2's clause carried over.
   This file is the composite as computed, before any redundancy
   removal (CQL with query_remove_redundancy = false: makeQuery2 hands
   the parts to the Query constructor unchanged).
   Not here: the refusals at typing (mismatched schemas, aggregation:
   another piece), the checks the Query constructor runs on the
   composite (another piece), redundancy removal (another piece),
   options, aggregates.
   Sources: CQL QueryExpCompose.java
   doCompose, transT, trans; Query.java makeQuery2, transP, compose;
   Frozen.java; Term.java; Transform.java, LiteralTransform,
   IdentityTransform, ComposeTransform; Util.get0, Util.alphabetical.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.rel_query.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section EvalQueryComp.

  (* What the two queries are built from.
       V     names of variables (CQL: String)
       Ty    types of the typeside, shared by S, T and U
       En1 Fk1 Att1   entities, foreign keys, attributes of S
       En2 Fk2 Att2   those of T
       En3 Fk3 Att3   those of U
       Sym   typeside function symbols
       Obj   external values. LEFT OPEN, as in base_term.v.
       Cls   what a type is given as its class of external values.
             LEFT OPEN, as in base_term_type.v.
     Q1: query from S to T, Q2: query from T to U, the composite:
     query from S to U. *)
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.

  Local Abbreviation Q1T :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation Q2T :=
    (Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj).
  Local Abbreviation Q3T :=
    (Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj).
  Local Abbreviation tm1 := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tm2 := (Spec.rel_query.q_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation eq1 := (Spec.rel_query.q_eq V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation eq2 := (Spec.rel_query.q_eq V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation B1 := (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation B2 := (Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj).
  Local Abbreviation FK1 := (Spec.rel_query.q_fk V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation TF1 :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 V V V V Obj).
  Local Abbreviation reason2 :=
    (Spec.base_term_type.type_reason V Ty En2 Sym Fk2 Att2 V V Obj Cls).
  Local Abbreviation ISO := (list ((V * V) * V)).

  (* ---------------------------------------------------------------- *)
  (* What is passed in.                                                *)
  (* ---------------------------------------------------------------- *)

  (* The external types of T's typeside (js.java_tys) and the test of an
     external value against its class, for the sort of a term of a
     block of Q2 (CQL: q2.ens.get(En).type(...), Instance.type).
     LEFT OPEN: passed in, as for base_term_type.v. *)
  Variable mid_java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  (* The fresh FROM names. CQL: "vv" + i, i counted from 0 in each
     block. *)
  Variable nm : nat -> V.

  (* The name of the one FROM variable of the block CQL stores for a
     source type (Query.tys). CQL: "_y_". *)
  Variable y : V.

  (* The order CQL sorts the FROM variables of a block in.  CQL sorts
     the entrySet() of the block's gens or sks map with
     Util.alphabetical, that is with AlphanumComparator applied to the
     toString() of each Map.Entry (a key with its sort).  What
     Map.Entry.toString() returns is not in the sources, so the
     comparison of two entries is passed in, one for each kind of entry:
       ent1_cmp   entries (name, entity of S)   (CQL: Entry<String, En>)
       ent2_cmp   entries (name, entity of T)   (CQL: Entry<String, En>)
       entT_cmp   entries (name, type)          (CQL: Entry<String, Ty>)
     Each stands for AlphanumComparator.compare on the two entries'
     toString(): Lt for a negative result, Eq for 0, Gt for a positive
     one.  (CQL has one class En for all three schemas, so ent1_cmp and
     ent2_cmp stand for the same Java comparison.) *)
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.

  (* The order CQL visits the elements of a set of names in.  transT
     loops over q1.atts.get(a).l.gens() and then over.sks(), and each
     of these is a fresh THashSet into which Term.gens(Set) / sks(Set)
     added the names as it walked the term (Term.java, gens() and
     sks()).  The order a THashSet iterates in is not in the sources,
     so it is passed in: hs_order l is the order CQL visits the set
     built by adding the distinct names l in the order of l. *)
  Variable hs_order : list V -> list V.

  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z}.
  Variable Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z}.
  Variable Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z}.
  Variable Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}.

  (* ---------------------------------------------------------------- *)
  (* Why the composite cannot be built.                                *)
  (* In CQL each of these is a null where an entry is looked up (a     *)
  (* NullPointerException or a term with a null in it), or an          *)
  (* exception of Util.anomaly, Util.get0 or Term.                     *)
  (* ---------------------------------------------------------------- *)

  Inductive qc_error : Type :=
  | qc_no_q2_block (e : En3)
      (* the entity e of U has no block in Q2 (q2.ens.get(En) null) *)
  | qc_no_q1_block (e : En2)
      (* the entity e of T has no block in Q1 (q1.ens.get(...) null) *)
  | qc_no_ty_block (ty : Ty)
      (* ty is not a type of S's typeside, so Q1 has no block for it
         (q1.tys.get(ty) null) *)
  | qc_type (e : En3) (at_term : tm2) (why : reason2)
      (* a term of the Q2 block of e has no sort (Instance.type throws) *)
  | qc_not_entity (e : En3) (t : tm2) (ty : Ty)
      (* trans meets a term of the Q2 block of e whose sort is the type
         ty, not an entity (`.r` of a left Chc is null) *)
  | qc_anomaly
      (* a term of a form trans, transT or transP does not handle, or a
         variable not of the block the path leads to (asArgForFk,
         asArgForAtt, transP, Util.anomaly) *)
  | qc_no_transform (k : Fk2) (m : Spec.rel_query.q_missing En2 Fk2)
      (* the transform of Q1's foreign-key clause for k cannot be built
         (q1.fks.get(k) or dst.fks.get(k) null) *)
  | qc_image (k : Fk2) (m : Spec.base_transform.tf_missing V V)
      (* carrying a term along the transform of k meets a FROM variable
         without an image (gens().apply returns null) *)
  | qc_not_one_gen (t : tm2)
      (* the path t does not have exactly one generator (Util.get0) *)
  | qc_no_iso (e : En3) (v u : V)
      (* no fresh name for the pair (v, u) in the block of e
         (iso.second.get returns null) *)
  | qc_no_preimage (e : En3) (w : V)
      (* the fresh name w of the block of e has no pair
         (iso.first.get returns null) *)
  | qc_no_q1_return (a : Att2)
      (* the attribute a of T has no return term in Q1 *)
  | qc_no_q2_return (a : Att3)
      (* the attribute a of U has no return term in Q2 *)
  | qc_no_q2_fk (k : Fk3)
      (* the foreign key k of U has no clause in Q2 *)
  | qc_no_q2_image (k : Fk3) (x : V)
      (* Q2's clause for k has no image for the FROM variable x *)
  | qc_no_new_block (e : En3).
      (* the composite has no block for e (ens.get / isos.get null) *)

  (* ---------------------------------------------------------------- *)
  (* List helpers.                                                     *)
  (* ---------------------------------------------------------------- *)

  (* Map with a function that can fail: the first failure, or all
     results in order. *)
  Fixpoint qc_map {A B : Type} (f : A -> B + qc_error) (l : list A)
    : list B + qc_error :=
    match l with
    | [] => inl []
    | x :: l' =>
        match f x with
        | inr er => inr er
        | inl b =>
            match qc_map f l' with
            | inr er => inr er
            | inl bs => inl (b :: bs)
            end
        end
    end.

  (* Fold from the left with a step that can fail. *)
  Fixpoint qc_fold {A St : Type} (f : St -> A -> St + qc_error) (s : St)
    (l : list A) : St + qc_error :=
    match l with
    | [] => inl s
    | x :: l' =>
        match f s x with
        | inr er => inr er
        | inl s' => qc_fold f s' l'
        end
    end.

  (* The entries of a keyed list, the first entry of each key only
     (the first entry of a key counts, as in rel_query.v).
     CQL: the key set of a LinkedHashMap. *)
  Fixpoint qc_dedup {X : Type} (seen : list V) (l : list (V * X))
    : list (V * X) :=
    match l with
    | [] => []
    | (x, s) :: l' =>
        if Spec.base_term_type.mem_dec V_eq_dec x seen
        then qc_dedup seen l'
        else (x, s) :: qc_dedup (x :: seen) l'
    end.

  (* Stable insertion sort of entries with the comparison cmp: an entry
     goes after every entry before it that it does not compare Lt with.
     CQL: Util.alphabetical (an ArrayList of the collection, then
     ret.sort(AlphabeticalComparator)). *)
  Fixpoint qc_insert {X : Type} (cmp : V * X -> V * X -> comparison)
    (p : V * X) (l : list (V * X)) : list (V * X) :=
    match l with
    | [] => [p]
    | q :: l' =>
        match cmp p q with
        | Lt => p :: l
        | _ => q :: qc_insert cmp p l'
        end
    end.

  Definition qc_sort {X : Type} (cmp : V * X -> V * X -> comparison)
    (l : list (V * X)) : list (V * X) :=
    fold_left (fun acc p => qc_insert cmp p acc) l [].

  (* The distinct elements of a list, first occurrences kept. *)
  Fixpoint qc_uniq (seen : list V) (l : list V) : list V :=
    match l with
    | [] => []
    | x :: l' =>
        if Spec.base_term_type.mem_dec V_eq_dec x seen
        then qc_uniq seen l'
        else x :: qc_uniq (x :: seen) l'
    end.

  (* ---------------------------------------------------------------- *)
  (* The fresh names of a block (CQL: iso, a pair of maps).            *)
  (* ((v, u), w): the Q2 FROM variable v and the Q1 FROM variable u    *)
  (* (or y) were given the fresh name w. Newest entry first.           *)
  (* ---------------------------------------------------------------- *)

  (* CQL: iso.second.get(new Pair<>(v, u)). *)
  Fixpoint qc_iso_fwd (iso : ISO) (v u : V) : option V :=
    match iso with
    | [] => None
    | ((a, b), w) :: l =>
        if V_eq_dec a v then
          if V_eq_dec b u then Some w else qc_iso_fwd l v u
        else qc_iso_fwd l v u
    end.

  (* CQL: iso.first.get(w). *)
  Fixpoint qc_iso_bwd (iso : ISO) (w : V) : option (V * V) :=
    match iso with
    | [] => None
    | (p, w') :: l => if V_eq_dec w w' then Some p else qc_iso_bwd l w
    end.

  (* ---------------------------------------------------------------- *)
  (* Renaming and substitution in a term of S.                         *)
  (* ---------------------------------------------------------------- *)

  (* Rename the generators (and, when do_sk, the labelled nulls) of a
     term with f.  CQL: mapGen(genf) (do_sk = false) and
     mapGenSk(genf, genf) (do_sk = true). *)
  Fixpoint qc_rename (do_sk : bool) (f : V -> V + qc_error) (t : tm1)
    {struct t} : tm1 + qc_error :=
    match t with
    | Spec.base_term.t_var x => inl (Spec.base_term.t_var x)
    | Spec.base_term.t_obj o ty => inl (Spec.base_term.t_obj o ty)
    | Spec.base_term.t_gen g =>
        match f g with
        | inr er => inr er
        | inl g' => inl (Spec.base_term.t_gen g')
        end
    | Spec.base_term.t_sk s =>
        if do_sk then
          match f s with
          | inr er => inr er
          | inl s' => inl (Spec.base_term.t_sk s')
          end
        else inl (Spec.base_term.t_sk s)
    | Spec.base_term.t_att a u =>
        match qc_rename do_sk f u with
        | inr er => inr er
        | inl u' => inl (Spec.base_term.t_att a u')
        end
    | Spec.base_term.t_fk k u =>
        match qc_rename do_sk f u with
        | inr er => inr er
        | inl u' => inl (Spec.base_term.t_fk k u')
        end
    | Spec.base_term.t_sym g args =>
        let fix go (l : list tm1) : list tm1 + qc_error :=
          match l with
          | [] => inl []
          | x :: l' =>
              match qc_rename do_sk f x with
              | inr er => inr er
              | inl x' =>
                  match go l' with
                  | inr er => inr er
                  | inl xs => inl (x' :: xs)
                  end
              end
          end in
        match go args with
        | inr er => inr er
        | inl xs => inl (Spec.base_term.t_sym g xs)
        end
    end.

  (* Rename both sides of an equation.  CQL: new Eq<>(null,
     eq.first.mapGenSk(genf, genf), eq.second.mapGenSk(genf, genf)). *)
  Definition qc_rename_eq (f : V -> V + qc_error) (e : eq1) : eq1 + qc_error :=
    match qc_rename true f (Spec.base_instance.ieq_lhs e) with
    | inr er => inr er
    | inl l =>
        match qc_rename true f (Spec.base_instance.ieq_rhs e) with
        | inr er => inr er
        | inl r => inl (Spec.base_instance.Build_inst_eq l r)
        end
    end.

  (* Replace one head: every subterm equal to the generator x (sk =
     false) or to the labelled null x (sk = true) becomes u; u itself is
     not looked into.  Variables, external values and other heads are
     kept; function symbols, attributes and foreign keys are gone into.
     CQL: Term.replace(Term.Gen(x), u) / Term.replace(Term.Sk(x), u),
     equality of terms being equals2 (hash-consed terms, mkTerm): a
     generator equals only the generator of the same name, a labelled
     null only the labelled null of the same name. *)
  Fixpoint qc_replace (sk : bool) (x : V) (u : tm1) (t : tm1) {struct t}
    : tm1 :=
    match t with
    | Spec.base_term.t_var z => Spec.base_term.t_var z
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    | Spec.base_term.t_gen g =>
        if sk then Spec.base_term.t_gen g
        else if V_eq_dec g x then u else Spec.base_term.t_gen g
    | Spec.base_term.t_sk s =>
        if sk then (if V_eq_dec s x then u else Spec.base_term.t_sk s)
        else Spec.base_term.t_sk s
    | Spec.base_term.t_att a w =>
        Spec.base_term.t_att a (qc_replace sk x u w)
    | Spec.base_term.t_fk k w =>
        Spec.base_term.t_fk k (qc_replace sk x u w)
    | Spec.base_term.t_sym g args =>
        let fix go (l : list tm1) : list tm1 :=
          match l with
          | [] => []
          | w :: l' => qc_replace sk x u w :: go l'
          end in
        Spec.base_term.t_sym g (go args)
    end.

  (* The generators (sk = false) or labelled nulls (sk = true) of a term
     of S, in the order Term.gens(Set) / sks(Set) walk it, repeats
     kept. *)
  Fixpoint qc_heads1 (sk : bool) (t : tm1) : list V :=
    match t with
    | Spec.base_term.t_gen g => if sk then [] else [g]
    | Spec.base_term.t_sk s => if sk then [s] else []
    | Spec.base_term.t_att _ a => qc_heads1 sk a
    | Spec.base_term.t_fk _ a => qc_heads1 sk a
    | Spec.base_term.t_sym _ args =>
        let fix go (l : list tm1) : list V :=
          match l with
          | [] => []
          | x :: l' => qc_heads1 sk x ++ go l'
          end in
        go args
    | _ => []
    end.

  (* The heads of the term ret, sk = false: its generators; sk = true:
     its labelled nulls; in the order CQL's loop visits them.  CQL:
     for (String head: ret.gens()) / ret.sks(). *)
  Definition qc_head_order (sk : bool) (ret : tm1) : list V :=
    hs_order (qc_uniq [] (qc_heads1 sk ret)).

  (* Replace the heads of ret one at a time, in order: for each head x,
     first compute f x (which can fail), then replace x by it in the
     term as it is now.  CQL: for (String head:...) { u = trans(...);
     ret = ret.replace(Term.Gen(head) or Term.Sk(head), u); }. *)
  Definition qc_replace_all (sk : bool) (f : V -> tm1 + qc_error)
    (heads : list V) (ret : tm1) : tm1 + qc_error :=
    qc_fold (fun r x =>
               match f x with
               | inr er => inr er
               | inl u => inl (qc_replace sk x u r)
               end) ret heads.

  (* ---------------------------------------------------------------- *)
  (* Reading the two queries.                                          *)
  (* ---------------------------------------------------------------- *)

  (* CQL: q1.ens.get(e). *)
  Definition qc_q1_block (Q1 : Q1T) (e : En2) : B1 + qc_error :=
    match Spec.rel_query.q_block_of En2_eq_dec Q1 e with
    | Some b => inl b
    | None => inr (qc_no_q1_block e)
    end.

  (* CQL: q2.ens.get(e). *)
  Definition qc_q2_block (Q2 : Q2T) (e : En3) : B2 + qc_error :=
    match Spec.rel_query.q_block_of En3_eq_dec Q2 e with
    | Some b => inl b
    | None => inr (qc_no_q2_block e)
    end.

  (* Is ty a type of S's typeside?  CQL: q1.tys has a block for ty
     (the Query constructor puts one for each ty of src.typeSide.tys). *)
  Definition qc_src_has_ty (Q1 : Q1T) (ty : Ty) : bool :=
    Spec.base_term_type.mem_dec Ty_eq_dec ty
      (Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig
         (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q1)))).

  (* The FROM variables of a Q1 block in the order doCompose numbers
     them: the entity-sorted ones sorted, then the type-sorted ones
     sorted.  CQL: Util.alphabetical(I.gens.entrySet()), then
     Util.alphabetical(I.sks.entrySet()). *)
  Definition qc_q1_vars (b : B1) : list (V * (En1 + Ty)) :=
    let fr := qc_dedup [] (Spec.rel_query.qb_from b) in
    map (fun p : V * En1 => (fst p, @inl En1 Ty (snd p)))
      (qc_sort ent1_cmp (Spec.rel_query.qb_gens_of fr))
    ++ map (fun p : V * Ty => (fst p, @inr En1 Ty (snd p)))
         (qc_sort entT_cmp (Spec.rel_query.qb_sks_of fr)).

  (* The sort of a term of a Q2 block, read as an instance on T.
     CQL: q2.ens.get(En).type(t), Instance.type: Term.type with two
     empty contexts, T's declarations and the block's generators and
     labelled nulls. *)
  Definition qc_q2_type (Q2 : Q2T) (b : B2) (t : tm2)
    : Spec.base_term_type.type_result V Ty En2 Sym Fk2 Att2 V V Obj Cls :=
    let T := Spec.rel_query.q_src Q2 in
    let fr := qc_dedup [] (Spec.rel_query.qb_from b) in
    Spec.base_term_type.term_type obj_test
      (Spec.base_term_type.Build_term_decls
         (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts T)) mid_java_tys
         (Spec.base_schema.sch_ens T) (Spec.base_schema.sch_atts T)
         (Spec.base_schema.sch_fks T)
         (Spec.rel_query.qb_gens_of fr) (Spec.rel_query.qb_sks_of fr))
      [] [] V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      V_eq_dec V_eq_dec t.

  (* ---------------------------------------------------------------- *)
  (* Paths of Q2 and the transforms of Q1 (CQL: transP, compose).      *)
  (* ---------------------------------------------------------------- *)

  (* A path: its foreign keys from the outside in.  None for a term
     that is not a foreign key, generator or variable at some level.
     CQL: asArgForFk / asArgForAtt, then q1.transP. *)
  Fixpoint qc_path (t : tm2) : option (list Fk2) :=
    match t with
    | Spec.base_term.t_var _ => Some []
    | Spec.base_term.t_gen _ => Some []
    | Spec.base_term.t_fk k a =>
        match qc_path a with
        | Some l => Some (k :: l)
        | None => None
        end
    | _ => None
    end.

  (* q1.compose(l, en): the transforms of Q1's clauses for the foreign
     keys of l, in the order they are applied. The empty list is the
     identity on the block of en, which must exist; otherwise the clause
     of l0, then the rest from l0's source entity. *)
  Fixpoint qc_compose (Q1 : Q1T) (l : list Fk2) (en : En2)
    : list (Fk2 * TF1) + qc_error :=
    match l with
    | [] =>
        match Spec.rel_query.q_block_of En2_eq_dec Q1 en with
        | Some _ => inl []
        | None => inr (qc_no_q1_block en)
        end
    | k :: l' =>
        match Spec.base_term_type.assoc_lookup Fk2_eq_dec k
                (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q1)) with
        | None => inr (qc_no_transform k (Spec.rel_query.qm_not_fk k))
        | Some (e1, _) =>
            match qc_compose Q1 l' e1 with
            | inr er => inr er
            | inl ts =>
                match Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k with
                | inr m => inr (qc_no_transform k m)
                | inl T => inl ((k, T) :: ts)
                end
            end
        end
    end.

  (* The entity of T whose Q1 block is the source of q1.compose(l, en).
     CQL: rhs.src(). For the empty list, IdentityTransform on
     ens.get(en), so en. Otherwise ComposeTransform(t, u).src() is
     t1.src() = t.src(), and t = fks.get(l0) is the LiteralTransform
     whose src is this.ens.get(dst.fks.get(l0).second): the target
     entity of l0 in Q1's target schema. *)
  Definition qc_src_en (Q1 : Q1T) (l : list Fk2) (en : En2)
    : En2 + qc_error :=
    match l with
    | [] => inl en
    | k :: _ =>
        match Spec.base_term_type.assoc_lookup Fk2_eq_dec k
                (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q1)) with
        | None => inr (qc_no_transform k (Spec.rel_query.qm_not_fk k))
        | Some (_, e2) => inl e2
        end
    end.

  (* Carry a term along the transforms in turn.  CQL: trans of a
     ComposeTransform, t2.trans(t1.gens().apply(...)). *)
  Fixpoint qc_apply (ts : list (Fk2 * TF1)) (t : tm1) : tm1 + qc_error :=
    match ts with
    | [] => inl t
    | (k, T) :: ts' =>
        match Spec.base_transform.tf_apply V_eq_dec V_eq_dec T t with
        | inr m => inr (qc_image k m)
        | inl t' => qc_apply ts' t'
        end
    end.

  (* The generators of a term of Q2, each once.  CQL: Term.gens(). *)
  Fixpoint qc_gens2 (t : tm2) : list V :=
    match t with
    | Spec.base_term.t_gen g => [g]
    | Spec.base_term.t_att _ a => qc_gens2 a
    | Spec.base_term.t_fk _ a => qc_gens2 a
    | Spec.base_term.t_sym _ args =>
        let fix go (l : list tm2) : list V :=
          match l with
          | [] => []
          | x :: l' => qc_gens2 x ++ go l'
          end in
        go args
    | _ => []
    end.

  (* CQL: Util.get0(t.gens()): the one generator, if there is exactly
     one. *)
  Definition qc_get0 (t : tm2) : option V :=
    match qc_uniq [] (qc_gens2 t) with
    | [g] => Some g
    | _ => None
    end.

  (* ---------------------------------------------------------------- *)
  (* trans and transT.                                                 *)
  (* ---------------------------------------------------------------- *)

  (* trans(p, t, e): t is a path of the Q2 block of e, of the entity
     enn of T; p is a FROM variable of the Q1 block of enn. The image
     of p along Q1's transforms for the path, its generators (and, for
     a type-sorted p, its labelled nulls) u renamed to the fresh name of
     (g, u), g the one generator of t. iso is the fresh names of the
     block of e. *)
  Definition qc_trans (Q1 : Q1T) (Q2 : Q2T) (e : En3) (iso : ISO) (p : V)
    (t : tm2) : tm1 + qc_error :=
    match qc_path t with
    | None => inr qc_anomaly
    | Some l =>
        match qc_q2_block Q2 e with
        | inr er => inr er
        | inl b2 =>
            match qc_q2_type Q2 b2 t with
            | Spec.base_term_type.type_bad w why => inr (qc_type e w why)
            | Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty) =>
                inr (qc_not_entity e t ty)
            | Spec.base_term_type.type_ok (Spec.base_term_type.s_en enn) =>
                match qc_compose Q1 l enn with
                | inr er => inr er
                | inl ts =>
                    match qc_src_en Q1 l enn with
                    | inr er => inr er
                    | inl en_src =>
                    match qc_q1_block Q1 en_src with
                    | inr er => inr er
                    | inl bn =>
                        let genf := fun u : V =>
                          match qc_get0 t with
                          | None => inr (qc_not_one_gen t)
                          | Some g =>
                              match qc_iso_fwd iso g u with
                              | Some w => inl w
                              | None => inr (qc_no_iso e g u)
                              end
                          end in
                        match Spec.base_term_type.assoc_lookup V_eq_dec p
                                (Spec.rel_query.qb_from bn) with
                        | Some (inl _) =>
                            match qc_apply ts (Spec.base_term.t_gen p) with
                            | inr er => inr er
                            | inl z => qc_rename false genf z
                            end
                        | Some (inr _) =>
                            match qc_apply ts (Spec.base_term.t_sk p) with
                            | inr er => inr er
                            | inl z => qc_rename true genf z
                            end
                        | None => inr qc_anomaly
                        end
                    end
                    end
                end
            end
        end
    end.

  (* transT(t, e, v): carry a type-sorted term t of the Q2 block of e to
     a term of S. An external value is kept; a function symbol is kept
     on the carried arguments; an attribute a applied to a path p
     becomes Q1's return term ret for a, in which each generator x of
     ret and then each labelled null x of ret, one at a time in the
     order of hs_order, is replaced by trans(x, p, e) in the term as it
     stands after the earlier replacements (so a name brought in by an
     earlier replacement is replaced again if it is a later head); a
     labelled null s becomes the fresh name of (s, v). *)
  Fixpoint qc_transT (Q1 : Q1T) (Q2 : Q2T) (e : En3) (iso : ISO) (v : V)
    (t : tm2) {struct t} : tm1 + qc_error :=
    match t with
    | Spec.base_term.t_obj o ty => inl (Spec.base_term.t_obj o ty)
    | Spec.base_term.t_sym f args =>
        let fix go (l : list tm2) : list tm1 + qc_error :=
          match l with
          | [] => inl []
          | x :: l' =>
              match qc_transT Q1 Q2 e iso v x with
              | inr er => inr er
              | inl x' =>
                  match go l' with
                  | inr er => inr er
                  | inl xs => inl (x' :: xs)
                  end
              end
          end in
        match go args with
        | inr er => inr er
        | inl xs => inl (Spec.base_term.t_sym f xs)
        end
    | Spec.base_term.t_att a arg =>
        match Spec.rel_query.q_att_of Att2_eq_dec Q1 a with
        | None => inr (qc_no_q1_return a)
        | Some ret =>
            let f := fun x => qc_trans Q1 Q2 e iso x arg in
            match qc_replace_all false f (qc_head_order false ret) ret with
            | inr er => inr er
            | inl r1 => qc_replace_all true f (qc_head_order true ret) r1
            end
        end
    | Spec.base_term.t_sk s =>
        match qc_iso_fwd iso s v with
        | Some w => inl (Spec.base_term.t_sk w)
        | None => inr (qc_no_iso e s v)
        end
    | _ => inr qc_anomaly
    end.

  (* ---------------------------------------------------------------- *)
  (* The FROM clause of a composite block, and the renamed Q1 WHERE    *)
  (* equations (CQL: the first loop of doCompose).                     *)
  (* ---------------------------------------------------------------- *)

  (* The block being built: the next number, the FROM so far, the WHERE
     so far, the fresh names so far. *)
  Record qc_st : Type := Build_qc_st {
    st_i     : nat;
    st_from  : list (V * (En1 + Ty));
    st_where : list eq1;
    st_iso   : ISO
  }.

  (* Give the fresh name nm i to the pair (v, u), u of sort s.
     CQL: newV = "vv" + (i++); iso.first.put; iso.second.put;
     fr.put(newV, s). *)
  Definition qc_add (v : V) (st : qc_st) (p : V * (En1 + Ty)) : qc_st :=
    Build_qc_st (S (st_i st)) (st_from st ++ [(nm (st_i st), snd p)])
      (st_where st) (((v, fst p), nm (st_i st)) :: st_iso st).

  (* Add the WHERE equations of the Q1 block b1, renamed by the fresh
     names of v.  CQL: wh.add(new Eq<>(null, eq.first.mapGenSk(genf,
     genf),...)) with genf u = iso.second.get((v, u)). *)
  Definition qc_add_eqs (e : En3) (v : V) (b1 : B1) (st : qc_st)
    : qc_st + qc_error :=
    let f := fun u : V =>
      match qc_iso_fwd (st_iso st) v u with
      | Some w => inl w
      | None => inr (qc_no_iso e v u)
      end in
    match qc_map (qc_rename_eq f) (Spec.rel_query.qb_where b1) with
    | inr er => inr er
    | inl es =>
        inl (Build_qc_st (st_i st) (st_from st) (st_where st ++ es) (st_iso st))
    end.

  (* An entity-sorted FROM variable v:e' of Q2(e): fresh copies of the
     FROM variables of Q1(e'), then Q1(e')'s equations renamed. *)
  Definition qc_gen_step (Q1 : Q1T) (e : En3) (st : qc_st) (p : V * En2)
    : qc_st + qc_error :=
    match qc_q1_block Q1 (snd p) with
    | inr er => inr er
    | inl b1 =>
        qc_add_eqs e (fst p) b1 (fold_left (qc_add (fst p)) (qc_q1_vars b1) st)
    end.

  (* A type-sorted FROM variable v:ty of Q2(e): one fresh variable of
     type ty for the pair (v, y), y the FROM variable of Q1's block for
     ty. *)
  Definition qc_sk_step (Q1 : Q1T) (st : qc_st) (p : V * Ty)
    : qc_st + qc_error :=
    if qc_src_has_ty Q1 (snd p)
    then inl (qc_add (fst p) st (y, @inr En1 Ty (snd p)))
    else inr (qc_no_ty_block (snd p)).

  (* Q1(e')'s equations renamed, a second time (doCompose lines 188-198
     of QueryExpCompose.java add them again). *)
  Definition qc_eqs_again (Q1 : Q1T) (e : En3) (st : qc_st) (p : V * En2)
    : qc_st + qc_error :=
    match qc_q1_block Q1 (snd p) with
    | inr er => inr er
    | inl b1 => qc_add_eqs e (fst p) b1 st
    end.

  (* The first loop of doCompose for the entity e of U. *)
  Definition qc_phase1 (Q1 : Q1T) (Q2 : Q2T) (e : En3) : qc_st + qc_error :=
    match qc_q2_block Q2 e with
    | inr er => inr er
    | inl b2 =>
        let fr := qc_dedup [] (Spec.rel_query.qb_from b2) in
        let gs := qc_sort ent2_cmp (Spec.rel_query.qb_gens_of fr) in
        let ss := qc_sort entT_cmp (Spec.rel_query.qb_sks_of fr) in
        match qc_fold (qc_gen_step Q1 e) (Build_qc_st 0 [] [] []) gs with
        | inr er => inr er
        | inl s1 =>
            match qc_fold (qc_sk_step Q1) s1 ss with
            | inr er => inr er
            | inl s2 => qc_fold (qc_eqs_again Q1 e) s2 gs
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The WHERE equations of Q2 carried over (CQL: the second loop).    *)
  (* ---------------------------------------------------------------- *)

  (* One WHERE equation l = r of the Q2 block b2 of e. Entity-sorted, of
     the entity en of T: for each FROM variable u of Q1(en) (entity-
     sorted ones, then type-sorted ones, in FROM order), the equation
     trans(u, l) = trans(u, r). Type-sorted: transT(l, y) = transT(r, y). *)
  Definition qc_q2_eq (Q1 : Q1T) (Q2 : Q2T) (e : En3) (b2 : B2) (iso : ISO)
    (q : eq2) : list eq1 + qc_error :=
    let l := Spec.base_instance.ieq_lhs q in
    let r := Spec.base_instance.ieq_rhs q in
    match qc_q2_type Q2 b2 l with
    | Spec.base_term_type.type_bad w why => inr (qc_type e w why)
    | Spec.base_term_type.type_ok (Spec.base_term_type.s_en en) =>
        match qc_q1_block Q1 en with
        | inr er => inr er
        | inl b1 =>
            let fr1 := qc_dedup [] (Spec.rel_query.qb_from b1) in
            qc_map (fun u : V =>
                match qc_trans Q1 Q2 e iso u l with
                | inr er => inr er
                | inl xl =>
                    match qc_trans Q1 Q2 e iso u r with
                    | inr er => inr er
                    | inl xr => inl (Spec.base_instance.Build_inst_eq xl xr)
                    end
                end)
              (map fst (Spec.rel_query.qb_gens_of fr1)
               ++ map fst (Spec.rel_query.qb_sks_of fr1))
        end
    | Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty) =>
        if qc_src_has_ty Q1 ty then
          match qc_transT Q1 Q2 e iso y l with
          | inr er => inr er
          | inl xl =>
              match qc_transT Q1 Q2 e iso y r with
              | inr er => inr er
              | inl xr => inl [Spec.base_instance.Build_inst_eq xl xr]
              end
          end
        else inr (qc_no_ty_block ty)
    end.

  (* All WHERE equations of Q2(e), carried over, in order. *)
  Definition qc_phase2 (Q1 : Q1T) (Q2 : Q2T) (e : En3) (st : qc_st)
    : list eq1 + qc_error :=
    match qc_q2_block Q2 e with
    | inr er => inr er
    | inl b2 =>
        match qc_map (qc_q2_eq Q1 Q2 e b2 (st_iso st))
                (Spec.rel_query.qb_where b2) with
        | inr er => inr er
        | inl ls => inl (concat ls)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Foreign keys and attributes (CQL: the third and fourth loops).    *)
  (* ---------------------------------------------------------------- *)

  (* The clause of the foreign key k: e1 -> e2 of U. For each FROM
     variable w of the composite block of e2, in FROM order, with (p1,
     p2) its pair: if p1 is an entity-sorted FROM variable of Q2(e2),
     trans(p2, t, e1) with t Q2's image of p1; otherwise
     transT(t, e1, p2) with t Q2's image of the type-sorted p1. The
     result goes to the entity part if w is entity-sorted, to the type
     part otherwise. tabs: the blocks built so far, by entity. *)
  Definition qc_fk (Q1 : Q1T) (Q2 : Q2T) (tabs : list (En3 * qc_st))
    (k : Fk3) (e1 e2 : En3) : FK1 + qc_error :=
    match Spec.rel_query.q_fk_of Fk3_eq_dec Q2 k with
    | None => inr (qc_no_q2_fk k)
    | Some h =>
        match Spec.base_term_type.assoc_lookup En3_eq_dec e2 tabs with
        | None => inr (qc_no_new_block e2)
        | Some s2 =>
            match Spec.base_term_type.assoc_lookup En3_eq_dec e1 tabs with
            | None => inr (qc_no_new_block e1)
            | Some s1 =>
                match qc_q2_block Q2 e2 with
                | inr er => inr er
                | inl b2 =>
                    let step := fun (acc : list (V * tm1) * list (V * tm1))
                                    (ws : V * (En1 + Ty)) =>
                      match qc_iso_bwd (st_iso s2) (fst ws) with
                      | None => inr (qc_no_preimage e2 (fst ws))
                      | Some (p1, p2) =>
                          let xl :=
                            match Spec.base_term_type.assoc_lookup V_eq_dec p1
                                    (Spec.rel_query.qb_from b2) with
                            | Some (inl _) =>
                                match Spec.base_term_type.assoc_lookup V_eq_dec p1
                                        (Spec.rel_query.qk_gens h) with
                                | None => inr (qc_no_q2_image k p1)
                                | Some t => qc_trans Q1 Q2 e1 (st_iso s1) p2 t
                                end
                            | _ =>
                                match Spec.base_term_type.assoc_lookup V_eq_dec p1
                                        (Spec.rel_query.qk_sks h) with
                                | None => inr (qc_no_q2_image k p1)
                                | Some t => qc_transT Q1 Q2 e1 (st_iso s1) p2 t
                                end
                            end in
                          match xl with
                          | inr er => inr er
                          | inl x =>
                              match snd ws with
                              | inl _ => inl (fst acc ++ [(fst ws, x)], snd acc)
                              | inr _ => inl (fst acc, snd acc ++ [(fst ws, x)])
                              end
                          end
                      end in
                    match qc_fold step ([], []) (st_from s2) with
                    | inr er => inr er
                    | inl (gs, ss) => inl (Spec.rel_query.Build_q_fk gs ss)
                    end
                end
            end
        end
    end.

  (* The return term of the attribute a: e -> ty of U: transT(h, e, y),
     h Q2's return term for a. *)
  Definition qc_att (Q1 : Q1T) (Q2 : Q2T) (tabs : list (En3 * qc_st))
    (a : Att3) (e : En3) : tm1 + qc_error :=
    match Spec.rel_query.q_att_of Att3_eq_dec Q2 a with
    | None => inr (qc_no_q2_return a)
    | Some h =>
        match Spec.base_term_type.assoc_lookup En3_eq_dec e tabs with
        | None => inr (qc_no_new_block e)
        | Some st => qc_transT Q1 Q2 e (st_iso st) y h
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The composite.                                                    *)
  (* ---------------------------------------------------------------- *)

  (* [ Q1; Q2 ]: the FROM clauses and renamed Q1 equations of all
     blocks first, then the carried Q2 equations of all blocks, then the
     foreign-key clauses, then the return terms; source S (Q1's source),
     target U (Q2's target). Blocks are keyed by the entities of U in
     their order, foreign keys and attributes by those of U in theirs.
     inr: the first failure met in that order. *)
  Definition query_comp (Q1 : Q1T) (Q2 : Q2T) : Q3T + qc_error :=
    match qc_map (fun e : En3 =>
                    match qc_phase1 Q1 Q2 e with
                    | inr er => inr er
                    | inl st => inl (e, st)
                    end)
            (Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q2)) with
    | inr er => inr er
    | inl tabs =>
        match qc_map (fun p : En3 * qc_st =>
                        match qc_phase2 Q1 Q2 (fst p) (snd p) with
                        | inr er => inr er
                        | inl es =>
                            inl (fst p, Spec.rel_query.Build_q_block
                                          (st_from (snd p))
                                          (st_where (snd p) ++ es))
                        end) tabs with
        | inr er => inr er
        | inl ens =>
            match qc_map (fun p : Fk3 * (En3 * En3) =>
                            match qc_fk Q1 Q2 tabs (fst p) (fst (snd p))
                                    (snd (snd p)) with
                            | inr er => inr er
                            | inl c => inl (fst p, c)
                            end)
                    (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2)) with
            | inr er => inr er
            | inl fks =>
                match qc_map (fun p : Att3 * (En3 * Ty) =>
                                match qc_att Q1 Q2 tabs (fst p) (fst (snd p)) with
                                | inr er => inr er
                                | inl t => inl (fst p, t)
                                end)
                        (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) with
                | inr er => inr er
                | inl atts =>
                    inl (Spec.rel_query.Build_query (Spec.rel_query.q_src Q1)
                           (Spec.rel_query.q_dst Q2) ens atts fks)
                end
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The composite described part by part, for the propositions at the *)
  (* end of the file. Each says, for one block, foreign key or         *)
  (* attribute of U, what doCompose builds for it, without the order   *)
  (* of the loops over the other entities.                             *)
  (* ---------------------------------------------------------------- *)

  (* The entity-sorted FROM variables v:e' of the Q2 block b2, in sorted
     order, each with the Q1 block of e'.  CQL:
     Util.alphabetical(q2.ens.get(En).gens.entrySet()), q1.ens.get(e'). *)
  Definition qc_gen_blocks (Q1 : Q1T) (b2 : B2)
    : list ((V * En2) * B1) + qc_error :=
    qc_map (fun p : V * En2 =>
              match qc_q1_block Q1 (snd p) with
              | inr er => inr er
              | inl b1 => inl (p, b1)
              end)
      (qc_sort ent2_cmp
         (Spec.rel_query.qb_gens_of (qc_dedup [] (Spec.rel_query.qb_from b2)))).

  (* The type-sorted FROM variables v:ty of the Q2 block b2, in sorted
     order.  CQL: Util.alphabetical(q2.ens.get(En).sks.entrySet()). *)
  Definition qc_type_vars (b2 : B2) : list (V * Ty) :=
    qc_sort entT_cmp
      (Spec.rel_query.qb_sks_of (qc_dedup [] (Spec.rel_query.qb_from b2))).

  (* The pairs (v, u) of the composite block of e, in the order they are
     given the fresh names nm 0, nm 1,..., each with the sort of its
     fresh variable: for each entity-sorted v:e' of Q2(e), in sorted
     order, (v, u) for each FROM variable u of Q1(e') in qc_q1_vars
     order, with u's sort; then for each type-sorted v:ty of Q2(e), in
     sorted order, (v, y) with sort ty (ty must be a type of S's
     typeside, for q1.tys.get(ty)). *)
  Definition qc_block_pairs (Q1 : Q1T) (Q2 : Q2T) (e : En3)
    : list ((V * V) * (En1 + Ty)) + qc_error :=
    match qc_q2_block Q2 e with
    | inr er => inr er
    | inl b2 =>
        match qc_gen_blocks Q1 b2 with
        | inr er => inr er
        | inl gbs =>
            match qc_fold (fun (_ : unit) (p : V * Ty) =>
                             if qc_src_has_ty Q1 (snd p) then inl tt
                             else inr (qc_no_ty_block (snd p)))
                    tt (qc_type_vars b2) with
            | inr er => inr er
            | inl _ =>
                inl (concat (map (fun pb : (V * En2) * B1 =>
                                    map (fun q : V * (En1 + Ty) =>
                                           ((fst (fst pb), fst q), snd q))
                                      (qc_q1_vars (snd pb)))
                               gbs)
                     ++ map (fun p : V * Ty => ((fst p, y), @inr En1 Ty (snd p)))
                          (qc_type_vars b2))
            end
        end
    end.

  (* The fresh names nm 0,..., nm (n-1). *)
  Definition qc_names (n : nat) : list V := map nm (seq 0 n).

  (* The FROM of the composite block with these pairs: the i-th fresh
     name nm i with the sort of the i-th pair. *)
  Definition qc_from_of (ps : list ((V * V) * (En1 + Ty)))
    : list (V * (En1 + Ty)) :=
    combine (qc_names (length ps)) (map snd ps).

  (* The fresh names of the block with these pairs: the i-th pair has
     the name nm i.  Newest first, as qc_iso_fwd reads it. *)
  Definition qc_iso_of (ps : list ((V * V) * (En1 + Ty))) : ISO :=
    rev (combine (map fst ps) (qc_names (length ps))).

  (* The WHERE equations of each Q1(e') for the entity-sorted v:e' of
     the Q2 block b2 of e, in sorted order of v, each generator and
     labelled null u renamed to the fresh name of (v, u). *)
  Definition qc_q1_eqs (Q1 : Q1T) (e : En3) (iso : ISO) (b2 : B2)
    : list eq1 + qc_error :=
    match qc_gen_blocks Q1 b2 with
    | inr er => inr er
    | inl gbs =>
        match qc_map (fun pb : (V * En2) * B1 =>
                        let v := fst (fst pb) in
                        qc_map (qc_rename_eq (fun u : V =>
                                  match qc_iso_fwd iso v u with
                                  | Some w => inl w
                                  | None => inr (qc_no_iso e v u)
                                  end))
                          (Spec.rel_query.qb_where (snd pb)))
                gbs with
        | inr er => inr er
        | inl ls => inl (concat ls)
        end
    end.

  (* The WHERE equations of the Q2 block b2 of e carried over to S, in
     order (qc_q2_eq). *)
  Definition qc_q2_eqs (Q1 : Q1T) (Q2 : Q2T) (e : En3) (iso : ISO) (b2 : B2)
    : list eq1 + qc_error :=
    match qc_map (qc_q2_eq Q1 Q2 e b2 iso) (Spec.rel_query.qb_where b2) with
    | inr er => inr er
    | inl ls => inl (concat ls)
    end.

  (* The composite block of e: FROM from its pairs; WHERE the renamed Q1
     equations, the same again, then Q2(e)'s equations carried over,
     all with the fresh names of its pairs. *)
  Definition qc_block_decl (Q1 : Q1T) (Q2 : Q2T) (e : En3) : B1 + qc_error :=
    match qc_q2_block Q2 e with
    | inr er => inr er
    | inl b2 =>
        match qc_block_pairs Q1 Q2 e with
        | inr er => inr er
        | inl ps =>
            match qc_q1_eqs Q1 e (qc_iso_of ps) b2 with
            | inr er => inr er
            | inl w1 =>
                match qc_q2_eqs Q1 Q2 e (qc_iso_of ps) b2 with
                | inr er => inr er
                | inl w2 =>
                    inl (Spec.rel_query.Build_q_block (qc_from_of ps)
                           (w1 ++ w1 ++ w2))
                end
            end
        end
    end.

  (* A block state holding only the FROM and the fresh names of the
     block with these pairs (all that qc_fk reads of a block). *)
  Definition qc_st_of (ps : list ((V * V) * (En1 + Ty))) : qc_st :=
    Build_qc_st (length ps) (qc_from_of ps) [] (qc_iso_of ps).

  (* The clause of the foreign key k: e1 -> e2 of U (qc_fk), with the
     FROM and fresh names of the blocks of e1 and e2 given by their
     pairs. *)
  Definition qc_fk_decl (Q1 : Q1T) (Q2 : Q2T) (k : Fk3) (e1 e2 : En3)
    : FK1 + qc_error :=
    match qc_block_pairs Q1 Q2 e1 with
    | inr er => inr er
    | inl ps1 =>
        match qc_block_pairs Q1 Q2 e2 with
        | inr er => inr er
        | inl ps2 =>
            qc_fk Q1 Q2 [(e1, qc_st_of ps1); (e2, qc_st_of ps2)] k e1 e2
        end
    end.

  (* The return term of the attribute a: e -> ty of U: transT(h, e, y)
     with h Q2's return term for a and the fresh names of the block of
     e given by its pairs. *)
  Definition qc_att_decl (Q1 : Q1T) (Q2 : Q2T) (a : Att3) (e : En3)
    : tm1 + qc_error :=
    match qc_block_pairs Q1 Q2 e with
    | inr er => inr er
    | inl ps =>
        match Spec.rel_query.q_att_of Att3_eq_dec Q2 a with
        | None => inr (qc_no_q2_return a)
        | Some h => qc_transT Q1 Q2 e (qc_iso_of ps) y h
        end
    end.

  (* The bodies of the propositions query_comp_blocks, query_comp_atts,
     query_comp_fks and query_comp_ok at the end of the file. *)

  (* Each block of the composite is qc_block_decl of its entity. *)
  Definition qc_blocks_prop : Prop :=
    forall (Q1 : Q1T) (Q2 : Q2T) (Q : Q3T) (e : En3) (b : B1),
      query_comp Q1 Q2 = inl Q ->
      Spec.rel_query.q_block_of En3_eq_dec Q e = Some b ->
      qc_block_decl Q1 Q2 e = inl b.

  (* The return term of each attribute a: e -> ty of U is
     qc_att_decl. *)
  Definition qc_atts_prop : Prop :=
    forall (Q1 : Q1T) (Q2 : Q2T) (Q : Q3T) (a : Att3) (e : En3) (ty : Ty),
      query_comp Q1 Q2 = inl Q ->
      Spec.base_term_type.assoc_lookup Att3_eq_dec a
        (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) = Some (e, ty) ->
      exists t : tm1,
        qc_att_decl Q1 Q2 a e = inl t /\
        Spec.rel_query.q_att_of Att3_eq_dec Q a = Some t.

  (* The clause of each foreign key k: e1 -> e2 of U is qc_fk_decl. *)
  Definition qc_fks_prop : Prop :=
    forall (Q1 : Q1T) (Q2 : Q2T) (Q : Q3T) (k : Fk3) (e1 e2 : En3),
      query_comp Q1 Q2 = inl Q ->
      Spec.base_term_type.assoc_lookup Fk3_eq_dec k
        (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2)) = Some (e1, e2) ->
      exists c : FK1,
        qc_fk_decl Q1 Q2 k e1 e2 = inl c /\
        Spec.rel_query.q_fk_of Fk3_eq_dec Q k = Some c.

  (* The composite is built whenever every part of it can be: each
     entity of U has a block, each foreign key and each attribute of U
     runs between entities of U and has its clause or return term. *)
  Definition qc_ok_prop : Prop :=
    forall (Q1 : Q1T) (Q2 : Q2T),
      let U := Spec.rel_query.q_dst Q2 in
      (forall e : En3, In e (Spec.base_schema.sch_ens U) ->
         exists b : B1, qc_block_decl Q1 Q2 e = inl b) ->
      (forall (k : Fk3) (e1 e2 : En3),
         In (k, (e1, e2)) (Spec.base_schema.sch_fks U) ->
         In e1 (Spec.base_schema.sch_ens U) /\
         In e2 (Spec.base_schema.sch_ens U) /\
         exists c : FK1, qc_fk_decl Q1 Q2 k e1 e2 = inl c) ->
      (forall (a : Att3) (e : En3) (ty : Ty),
         In (a, (e, ty)) (Spec.base_schema.sch_atts U) ->
         In e (Spec.base_schema.sch_ens U) /\
         exists t : tm1, qc_att_decl Q1 Q2 a e = inl t) ->
      exists Q : Q3T, query_comp Q1 Q2 = inl Q.

End EvalQueryComp.

Arguments qc_no_q2_block {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e.
Arguments qc_no_q1_block {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e.
Arguments qc_no_ty_block {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} ty.
Arguments qc_type {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e at_term why.
Arguments qc_not_entity {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e t ty.
Arguments qc_anomaly {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}.
Arguments qc_no_transform {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} k m.
Arguments qc_image {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} k m.
Arguments qc_not_one_gen {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} t.
Arguments qc_no_iso {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e v u.
Arguments qc_no_preimage {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e w.
Arguments qc_no_q1_return {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} a.
Arguments qc_no_q2_return {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} a.
Arguments qc_no_q2_fk {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} k.
Arguments qc_no_q2_image {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} k x.
Arguments qc_no_new_block {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls} e.
Arguments qc_dedup {V} V_eq_dec {X} seen l.
Arguments qc_insert {V X} cmp p l.
Arguments qc_sort {V X} cmp l.
Arguments qc_uniq {V} V_eq_dec seen l.
Arguments qc_q1_vars {V Ty En1 Sym Fk1 Att1 Obj} ent1_cmp entT_cmp V_eq_dec b.
Arguments query_comp {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
  V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
  En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/eval_query_comp.v). Statements only.       *)
(* ------------------------------------------------------------------ *)

(* The composite goes from Q1's source to Q2's target. *)
Definition query_comp_src_dst : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj),
  query_comp mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Q1 Q2 = inl Q ->
  Spec.rel_query.q_src Q = Spec.rel_query.q_src Q1 /\
  Spec.rel_query.q_dst Q = Spec.rel_query.q_dst Q2.

(* The composite has one block for each entity of U, one return term
   for each attribute of U and one clause for each foreign key of U,
   keyed in U's order. *)
Definition query_comp_keys : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj),
  query_comp mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Q1 Q2 = inl Q ->
  map fst (Spec.rel_query.q_ens Q)
    = Spec.base_schema.sch_ens (Spec.rel_query.q_dst Q2) /\
  map fst (Spec.rel_query.q_atts Q)
    = map fst (Spec.base_schema.sch_atts (Spec.rel_query.q_dst Q2)) /\
  map fst (Spec.rel_query.q_fks Q)
    = map fst (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2)).

(* The FROM clause of the composite block of e: the FROM names are
   nm 0, nm 1,... in order; their sorts are, for each entity-sorted
   FROM variable v:e' of Q2(e) in sorted order, the sorts of the FROM
   variables of Q1(e') (entity-sorted ones sorted, then type-sorted ones
   sorted), and then, for each type-sorted FROM variable v:ty of Q2(e)
   in sorted order, the type ty. *)
Definition query_comp_from : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
    (e : En3)
    (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj)
    (b2 : Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj),
  query_comp mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Q1 Q2 = inl Q ->
  Spec.rel_query.q_block_of En3_eq_dec Q e = Some b ->
  Spec.rel_query.q_block_of En3_eq_dec Q2 e = Some b2 ->
  let fr2 := qc_dedup V_eq_dec [] (Spec.rel_query.qb_from b2) in
  exists bs : list (Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj),
    Forall2 (fun (p : V * En2) b1 =>
               Spec.rel_query.q_block_of En2_eq_dec Q1 (snd p) = Some b1)
      (qc_sort ent2_cmp (Spec.rel_query.qb_gens_of fr2)) bs /\
    map snd (Spec.rel_query.qb_from b)
      = concat (map (fun b1 => map snd (qc_q1_vars ent1_cmp entT_cmp V_eq_dec b1)) bs)
        ++ map (fun p : V * Ty => @inr En1 Ty (snd p))
             (qc_sort entT_cmp (Spec.rel_query.qb_sks_of fr2)) /\
    map fst (Spec.rel_query.qb_from b)
      = map nm (seq 0 (length (Spec.rel_query.qb_from b))).

(* The clause of each foreign key k: e1 -> e2 of U maps exactly the
   FROM variables of the composite block of e2, in FROM order: the
   entity-sorted ones in its entity part, the type-sorted ones in its
   type part. *)
Definition query_comp_fk_vars : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
    (k : Fk3) (e1 e2 : En3)
    (c : Spec.rel_query.q_fk V Ty Sym Fk1 Att1 Obj)
    (b : Spec.rel_query.q_block V Ty En1 Sym Fk1 Att1 Obj),
  query_comp mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Q1 Q2 = inl Q ->
  Spec.base_term_type.assoc_lookup Fk3_eq_dec k
    (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q2)) = Some (e1, e2) ->
  Spec.rel_query.q_fk_of Fk3_eq_dec Q k = Some c ->
  Spec.rel_query.q_block_of En3_eq_dec Q e2 = Some b ->
  map fst (Spec.rel_query.qk_gens c)
    = map fst (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) /\
  map fst (Spec.rel_query.qk_sks c)
    = map fst (Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b)).

(* Each block of the composite is the one the sources describe
   (qc_block_decl): for the entity e of U, with b2 the Q2 block of e,
   - its FROM is nm 0, nm 1,... with the sorts of the pairs of
     qc_block_pairs, in that order: the i-th fresh name stands for the
     i-th pair (v, u);
   - its WHERE is: Q1's equations for each entity-sorted v:e' of b2 (in
     sorted order) renamed with those fresh names, the same list again,
     then each equation of b2 carried over to S (qc_q2_eq) with those
     fresh names. *)
Definition query_comp_blocks : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}),
  @qc_blocks_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.

(* The return term of each attribute a: e -> ty of U (its first entry
   in U) is Q2's return term for a carried over to S by transT, with
   the fresh names of the block of e as in query_comp_blocks; transT
   replaces the heads of Q1's return terms one at a time
   (qc_replace_all). *)
Definition query_comp_atts : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}),
  @qc_atts_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.

(* The clause of each foreign key k: e1 -> e2 of U (its first entry
   in U) is qc_fk on Q2's clause for k, with the FROM and fresh names
   of the blocks of e1 and e2 as in query_comp_blocks. *)
Definition query_comp_fks : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}),
  @qc_fks_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.

(* The composite is built (an inl result) whenever every block, every
   foreign-key clause and every return term of it can be built, and the
   foreign keys and attributes of U run between entities of U. *)
Definition query_comp_ok : Prop :=
  forall (V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (mid_java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
    (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
    (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
    (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
    (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z})
    (Fk3_eq_dec  : forall x z : Fk3,  {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z}),
  @qc_ok_prop V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
    mid_java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order
    V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec.
