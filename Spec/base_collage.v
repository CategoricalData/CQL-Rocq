(* Piece base-collage: the collage, CQL's Collage: one combined set of
   sorts, symbols and equations, and its translation into the theory
   record a decider is built from (CQL Collage.toKB, giving a KBTheory).
   Three collages are built here, each from a record:
     - of a typeside               (CQL TypeSide.collage())
     - of a schema, with its typeside (CQL Schema.collage())
     - of an instance presentation, with its schema and typeside
                                   (CQL InstExpRaw.eval0, the collage
                                    `col` it builds and hands on)
   and the translation of any collage into kb_theory
   (Spec.base_decide_free).
   Not here: simplifying a collage (CollageSimplifier), choosing or
   building a decider, checking that a collage or a theory is well
   formed (Collage.validate, KBTheory.validate), saturation, imports,
   and the external (Java) types, parsers and functions.
   Sources: paper Defs. 4.45, 4.46, 5.6,
   6.13; Lean `ProfSig.tilde`, `ProfPresentation.fullEqns`,
   `Signature.withConsts`; CQL `Collage.java`, `TypeSide.collage`,
   `Schema.collage`, `InstExpRaw.eval0`, `Term.objs`, `Head`,
   `KBTheory`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_typeside Spec.base_schema
  Spec.base_instance.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` and `head` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Typeside and schema terms read as terms of the collage.             *)
(* ------------------------------------------------------------------ *)

Section Lift.

  Variables V Ty Sym Fk Att Gen Sk Obj : Type.

  (* A typeside term, read with foreign-key, attribute, generator and
     labelled-null types Fk, Att, Gen, Sk. A typeside term has none of
     these (its types for them are Empty_set), so those cases cannot
     occur.  CQL: convert(), an unchecked cast from
     Term<Ty, Void, Sym, Void, Void, Void, Void>. *)
  Fixpoint col_ts_lift (t : ts_term V Ty Sym Obj) {struct t}
    : term V Ty Sym Fk Att Gen Sk Obj :=
    match t with
    | t_var y => t_var y
    | t_sym f args => t_sym f (map col_ts_lift args)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    | t_sk s => match s with end
    | t_obj o ty => t_obj o ty
    end.

  (* A schema term, read with generator and labelled-null types Gen,
     Sk. A schema term has neither, so those cases cannot occur.
     CQL: convert(), an unchecked cast from
     Term<Ty, En, Sym, Fk, Att, Void, Void>. *)
  Fixpoint col_sch_lift (t : sch_term V Ty Sym Fk Att Obj) {struct t}
    : term V Ty Sym Fk Att Gen Sk Obj :=
    match t with
    | t_var y => t_var y
    | t_sym f args => t_sym f (map col_sch_lift args)
    | t_att a arg => t_att a (col_sch_lift arg)
    | t_fk k arg => t_fk k (col_sch_lift arg)
    | t_gen g => match g with end
    | t_sk s => match s with end
    | t_obj o ty => t_obj o ty
    end.

End Lift.

Arguments col_ts_lift {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments col_sch_lift {V Ty Sym Fk Att Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* The collage.                                                        *)
(* ------------------------------------------------------------------ *)

Section Collage.

  (* What a collage is built from. Any nine types, as in
     base_instance.v. Obj, the external values, is LEFT OPEN. *)
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  (* One equation of a collage.  CQL: Eq, fields ctx, lhs, rhs. The
     context gives each variable a sort, a type (inl) or an entity
     (inr): CQL's Map<String, Chc<Ty, En>>. CQL's `null` or empty
     context is the empty list. *)
  Record col_eq : Type := Build_col_eq {
    ceq_ctx : dp_ctx V Ty En;
    ceq_lhs : tm;
    ceq_rhs : tm
  }.

  (* A collage.  CQL: Collage / CCollage, without java_tys,
     java_parsers and java_fns.
       col_sig    the types and the typeside function symbols, as a
                  signature of base_sig.v: sig_sorts = CQL's tys(),
                  sig_syms = CQL's syms()
                  (symbol |-> (argument types, result type))
       col_ens    the entities                       CQL: getEns()
       col_atts   attribute   |-> (entity, type)     CQL: atts()
       col_fks    foreign key |-> (entity, entity)   CQL: fks()
       col_gens   generator   |-> entity             CQL: gens()
       col_sks    labelled null |-> type             CQL: sks()
       col_eqs    the equations, in order            CQL: eqs()
     Each map is a list of (key, value) entries, read as the sequence
     of put calls that fills CQL's map: the first entry of a key
     counts. *)
  Record collage : Type := Build_collage {
    col_sig  : base_sig Ty Sym;
    col_ens  : list En;
    col_atts : list (Att * (En * Ty));
    col_fks  : list (Fk * (En * En));
    col_gens : list (Gen * En);
    col_sks  : list (Sk * Ty);
    col_eqs  : list col_eq
  }.

  (* ---------------------------------------------------------------- *)
  (* The collage of a typeside.  CQL: TypeSide.collage().              *)
  (* Its types and symbols; no entities, attributes, foreign keys,     *)
  (* generators or labelled nulls; and each typeside equation, its     *)
  (* context's types put on the type side (Util.inLeft), its two sides *)
  (* read as collage terms (convert()).                                *)
  (* ---------------------------------------------------------------- *)

  Definition ts_ctx_to_col (c : ts_ctx V Ty) : dp_ctx V Ty En :=
    map (fun p : V * Ty => (fst p, inl (snd p))) c.

  Definition ts_eq_to_col (e : ts_eq V Ty Sym Obj) : col_eq :=
    Build_col_eq (ts_ctx_to_col (ts_eq_ctx e))
                 (col_ts_lift (ts_eq_lhs e)) (col_ts_lift (ts_eq_rhs e)).

  Definition ts_collage (T : typeside V Ty Sym Obj) : collage :=
    Build_collage (ts_sig T) [] [] [] [] []
                  (map ts_eq_to_col (ts_eqs T)).

  (* ---------------------------------------------------------------- *)
  (* The collage of a schema.  CQL: Schema.collage().                  *)
  (* The typeside's types and symbols; the schema's entities,          *)
  (* attributes and foreign keys; no generators or labelled nulls; and *)
  (* the equations: first each schema equation, in the context         *)
  (* (x: entity) (Collections.singletonMap(var, Chc.inRight(en))),    *)
  (* then each typeside equation as in ts_collage                      *)
  (* (Iterators.concat(xxx, yyy)).                                     *)
  (* ---------------------------------------------------------------- *)

  Definition sch_eq_to_col (e : sch_eq V Ty En Sym Fk Att Obj) : col_eq :=
    Build_col_eq [(sch_eq_var e, inr (sch_eq_en e))]
                 (col_sch_lift (sch_eq_lhs e)) (col_sch_lift (sch_eq_rhs e)).

  Definition sch_collage (S : schema V Ty En Sym Fk Att Obj) : collage :=
    Build_collage (ts_sig (sch_ts S)) (sch_ens S) (sch_atts S) (sch_fks S)
                  [] []
                  (map sch_eq_to_col (sch_eqs S)
                   ++ map ts_eq_to_col (ts_eqs (sch_ts S))).

  (* ---------------------------------------------------------------- *)
  (* The collage of an instance presentation.  CQL: the collage `col`  *)
  (* of InstExpRaw.eval0: a copy of the schema's collage               *)
  (* (new CCollage<>(sch.collage())), the generators put into gens(),  *)
  (* the labelled nulls into sks(), and each equation of the           *)
  (* presentation added after the schema's, with the empty context     *)
  (* (new Eq<>(null, lhs, rhs)).                                       *)
  (* ---------------------------------------------------------------- *)

  Definition inst_eq_to_col (e : inst_eq V Ty Sym Fk Att Gen Sk Obj) : col_eq :=
    Build_col_eq [] (ieq_lhs e) (ieq_rhs e).

  Definition inst_collage (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : collage :=
    let C := sch_collage (inst_sch I) in
    Build_collage (col_sig C) (col_ens C) (col_atts C) (col_fks C)
                  (col_gens C ++ inst_gens I)
                  (col_sks C ++ inst_sks I)
                  (col_eqs C ++ map inst_eq_to_col (inst_eqs I)).

  (* ---------------------------------------------------------------- *)
  (* The collage as a theory.  CQL: Collage.toKB(), up to its final    *)
  (* kb.validate() (not here).                                         *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation sym_entry := (hd * (list srt * srt))%type.

  (* The external values a term holds, each with its type, left to
     right.  CQL: Term.objs: a variable holds none, an external value
     holds itself, anything else the external values of its arguments
     (args(): the list of a function symbol, the one argument of an
     attribute or foreign key, none for a generator or labelled
     null). *)
  Fixpoint term_objs (t : tm) {struct t} : list (Obj * Ty) :=
    match t with
    | t_var _ => []
    | t_obj o ty => [(o, ty)]
    | t_sym _ args => flat_map term_objs args
    | t_att _ arg => term_objs arg
    | t_fk _ arg => term_objs arg
    | t_gen _ => []
    | t_sk _ => []
    end.

  (* The sorts: each type on the type side, then each entity on the
     entity side.  CQL: the two loops filling kb.tys. *)
  Definition kb_tys_of (C : collage) : list srt :=
    map inl (sig_sorts (col_sig C)) ++ map inr (col_ens C).

  (* toKbObj: for each equation, each external value of its left side
     and then of its right side gets a symbol with no arguments and its
     type as result sort. *)
  Definition kb_obj_entries (C : collage) : list sym_entry :=
    map (fun p : Obj * Ty => (h_obj (fst p) (snd p), ([], inl (snd p))))
        (flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
                  (col_eqs C)).

  (* toKbSym: a typeside symbol keeps its argument types and result
     type, all on the type side. *)
  Definition kb_sym_entries (C : collage) : list sym_entry :=
    map (fun p : Sym * (list Ty * Ty) =>
           (h_sym (fst p), (map inl (fst (snd p)), inl (snd (snd p)))))
        (sig_syms (col_sig C)).

  (* toKbFk: a foreign key fk: e1 -> e2 takes one argument of entity
     e1 and has result entity e2. *)
  Definition kb_fk_entries (C : collage) : list sym_entry :=
    map (fun p : Fk * (En * En) =>
           (h_fk (fst p), ([inr (fst (snd p))], inr (snd (snd p)))))
        (col_fks C).

  (* toKbAtt: an attribute att: e -> ty takes one argument of entity e
     and has result type ty. *)
  Definition kb_att_entries (C : collage) : list sym_entry :=
    map (fun p : Att * (En * Ty) =>
           (h_att (fst p), ([inr (fst (snd p))], inl (snd (snd p)))))
        (col_atts C).

  (* toKBGen: a generator of entity e takes no argument and has result
     entity e. *)
  Definition kb_gen_entries (C : collage) : list sym_entry :=
    map (fun p : Gen * En => (h_gen (fst p), ([], inr (snd p))))
        (col_gens C).

  (* toKbSk: a labelled null of type ty takes no argument and has
     result type ty. *)
  Definition kb_sk_entries (C : collage) : list sym_entry :=
    map (fun p : Sk * Ty => (h_sk (fst p), ([], inl (snd p))))
        (col_sks C).

  (* The symbol table, in the order toKB fills it: external values,
     typeside symbols, foreign keys, attributes, generators, labelled
     nulls. *)
  Definition kb_syms_of (C : collage) : list sym_entry :=
    kb_obj_entries C ++ kb_sym_entries C ++ kb_fk_entries C
    ++ kb_att_entries C ++ kb_gen_entries C ++ kb_sk_entries C.

  (* An equation of the theory: the collage equation's context and two
     sides, unchanged (Term.toKB returns the term itself). *)
  Definition col_eq_to_kb (e : col_eq) : kb_eq V Ty En Sym Fk Att Gen Sk Obj :=
    (ceq_ctx e, ceq_lhs e, ceq_rhs e).

  (* Collage.toKB without its final kb.validate(). *)
  Definition col_to_kb (C : collage) : kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
    mk_kb_theory (kb_tys_of C) (kb_syms_of C) (map col_eq_to_kb (col_eqs C)).

End Collage.

Arguments col_eq V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments Build_col_eq {V Ty En Sym Fk Att Gen Sk Obj} _ _ _.
Arguments ceq_ctx {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments ceq_lhs {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments ceq_rhs {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments collage V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments Build_collage {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _.
Arguments col_sig {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_ens {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_atts {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_fks {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_gens {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_sks {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_eqs {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments ts_ctx_to_col {V Ty En} _.
Arguments ts_eq_to_col {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments ts_collage {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments sch_eq_to_col {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments sch_collage {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments inst_eq_to_col {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments inst_collage {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments term_objs {V Ty Sym Fk Att Gen Sk Obj} _.
Arguments kb_tys_of {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_obj_entries {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_sym_entries {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_fk_entries {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_att_entries {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_gen_entries {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_sk_entries {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments kb_syms_of {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_eq_to_kb {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments col_to_kb {V Ty En Sym Fk Att Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_collage.v.                   *)
(* ------------------------------------------------------------------ *)

(* The sorts of the theory are exactly the collage's types, on the type
   side, and its entities, on the entity side. *)
Definition col_to_kb_tys_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj) (s : Ty + En),
    In s (kb_tys (col_to_kb C))
    <-> (exists ty, s = inl ty /\ In ty (sig_sorts (col_sig C)))
        \/ (exists en, s = inr en /\ In en (col_ens C)).

(* Every symbol of the theory has the number of arguments its kind
   gets in toKB: one for an attribute or a foreign key, none for a
   generator, a labelled null or an external value. *)
Definition col_to_kb_arities : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (h : head Ty Sym Fk Att Gen Sk Obj) (ss : list (Ty + En))
         (r : Ty + En),
    In (h, (ss, r)) (kb_syms (col_to_kb C)) ->
    match h with
    | h_sym _ => True
    | h_att _ | h_fk _ => length ss = 1
    | h_gen _ | h_sk _ | h_obj _ _ => ss = []
    end.

(* Every external value held by a side of a collage equation is a
   symbol of the theory, with no arguments and its own type as result
   sort. *)
Definition col_to_kb_objs_declared : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (C : collage V Ty En Sym Fk Att Gen Sk Obj)
         (e : col_eq V Ty En Sym Fk Att Gen Sk Obj) (o : Obj) (ty : Ty),
    In e (col_eqs C) ->
    In (o, ty) (term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e)) ->
    In (h_obj o ty, ([], inl ty)) (kb_syms (col_to_kb C)).
