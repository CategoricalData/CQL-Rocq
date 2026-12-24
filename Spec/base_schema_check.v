(* Piece base-schema-check: reject an ill-formed schema.
   The check of a schema (base_schema.v) as a function that answers "ok"
   or the reason for refusing, and what "well formed" means, stated
   without computing anything.
   What is checked, in this order:
     1. the typeside is well formed: ts_check of base_typeside_check.v,
        unchanged (CQL: SchExpRaw.eval0 evaluates the typeside first);
     2. no foreign key is given two different (source, target)
        (CQL: SchExpRaw.conv1, "Duplicate column on same table");
     3. no attribute is given two different (source, target)
        (CQL: the put of SchExpRaw.conv2 into a Util.mk() map);
     4. for each attribute: its target type is declared, then its source
        entity is declared (CQL: first loop of Schema.validate);
     5. for each foreign key: its target entity is declared, then its
        source entity is declared (CQL: second loop of Schema.validate);
     6. for each equation: its entity is declared; each side has a sort
        in the context (x: entity) (CQL: Schema.type, that is Term.type,
        here term_type of base_term_type.v); the two sorts are the same
        (CQL: third loop of Schema.validate, "lhs sort is... but rhs sort
        is...").
   Not here: the java part at the end of Schema.validate (no effect as
   written), the decider and its triviality check, the choice of CQL prover,
   acyclicity, imports.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_typeside_check.

(* ------------------------------------------------------------------ *)
(* Key conflicts in a list of (key, value) entries.                    *)
(* ------------------------------------------------------------------ *)

Section KeyConflict.

  Variables K X : Type.
  Variable K_eq_dec : forall x y : K, {x = y} + {x <> y}.
  Variable X_eqb : X -> X -> bool.   (* are two values the same? *)

  (* Go through the entries in order, remembering in `seen` the first
     entry of each key. An entry equal to the remembered one is passed
     over (CQL holds the declarations as a set, so a repeated identical
     line is one declaration); a different one is a conflict, reported
     as (key, remembered value, new value). *)
  Fixpoint first_key_conflict (seen es : list (K * X))
    : option (K * X * X) :=
    match es with
    | [] => None
    | (k, v) :: es' =>
        match assoc_lookup K_eq_dec k seen with
        | Some v0 =>
            if X_eqb v0 v then first_key_conflict seen es'
            else Some (k, v0, v)
        | None => first_key_conflict ((k, v) :: seen) es'
        end
    end.

End KeyConflict.

Arguments first_key_conflict {K X} K_eq_dec X_eqb seen es.

Section BaseSchemaCheck.

  (* What a schema is built from (see base_schema.v), and
       Cls  what an external type is given as its class of values
            (CQL: a String naming a Java class). LEFT OPEN, as in
            base_term_type.v and base_typeside_check.v. *)
  Variables V Ty En Sym Fk Att Obj Cls : Type.

  Local Abbreviation Sch  := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation eqn  := (sch_eq V Ty En Sym Fk Att Obj).
  Local Abbreviation tm   := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation srt  := (sort Ty En).
  Local Abbreviation reason :=
    (type_reason V Ty En Sym Fk Att Empty_set Empty_set Obj Cls).

  (* The external types of the typeside (js.java_tys) and the test of an
     external value against its class. LEFT OPEN: passed in, as for the
     typeside check. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* What Schema.type hands to Term.type besides the contexts: the
     typeside's types and symbols, the external types, the entities,
     attributes and foreign keys of the schema, and no generators and no
     labelled nulls. *)
  Definition sch_decls (S : Sch)
    : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls :=
    Build_term_decls (ts_sig (sch_ts S)) java_tys
      (sch_ens S) (sch_atts S) (sch_fks S) [] [].

  (* The contexts of an equation  forall (x: en). lhs = rhs:
     no variable of a type, and x of the entity en.
     CQL: Schema.type passes  Collections.emptyMap()  and
     Collections.singletonMap(p.first, p.second). *)
  Definition eq_ctxt (e : eqn) : list (V * Ty) := [].
  Definition eq_ctxe (e : eqn) : list (V * En) := [(sch_eq_var e, sch_eq_en e)].

  (* ---------------------------------------------------------------- *)
  (* Well formed, stated without computing anything.                   *)
  (* ---------------------------------------------------------------- *)

  (* "In the context of the equation e, t has the sort s". *)
  Definition sch_has_sort (S : Sch) (e : eqn) (t : tm) (s : srt) : Prop :=
    has_sort obj_test (sch_decls S) (eq_ctxt e) (eq_ctxe e) t s.

  (* An equation of S is well formed when
     (a) its entity is a declared entity;
     (b) both sides have one and the same sort in its context. *)
  Definition sch_eq_wf (S : Sch) (e : eqn) : Prop :=
    In (sch_eq_en e) (sch_ens S)
    /\ exists s, sch_has_sort S e (sch_eq_lhs e) s
                 /\ sch_has_sort S e (sch_eq_rhs e) s.

  (* A schema is well formed when
     (1) its typeside is well formed;
     (2) each foreign key has one (source, target);
     (3) each attribute has one (source, target);
     (4) every attribute goes from a declared entity to a declared type;
     (5) every foreign key goes from a declared entity to a declared
         entity;
     (6) every equation is well formed. *)
  Definition sch_wf (S : Sch) : Prop :=
    ts_wf java_tys obj_test (sch_ts S)
    /\ keys_agree (sch_fks S)
    /\ keys_agree (sch_atts S)
    /\ (forall a en ty, In (a, (en, ty)) (sch_atts S) ->
          sig_has_sort (ts_sig (sch_ts S)) ty /\ In en (sch_ens S))
    /\ (forall k en1 en2, In (k, (en1, en2)) (sch_fks S) ->
          In en2 (sch_ens S) /\ In en1 (sch_ens S))
    /\ (forall e, In e (sch_eqs S) -> sch_eq_wf S e).

  (* ---------------------------------------------------------------- *)
  (* Reasons for refusing.                                             *)
  (* ---------------------------------------------------------------- *)

  Inductive sch_error : Type :=
  | sche_ts (err : ts_error V Ty Sym Obj Cls)
      (* the typeside is refused (base_typeside_check.v) *)
  | sche_fk_conflict (k : Fk) (was now : En * En)
      (* k already has (source, target) `was` and is given `now` *)
  | sche_att_conflict (a : Att) (was now : En * Ty)
      (* a already has (source, target) `was` and is given `now` *)
  | sche_att_type_undeclared (a : Att) (ty : Ty)
      (* the target type ty of a is not declared *)
  | sche_att_entity_undeclared (a : Att) (en : En)
      (* the source entity en of a is not declared *)
  | sche_fk_target_undeclared (k : Fk) (en : En)
      (* the target entity en of k is not declared *)
  | sche_fk_source_undeclared (k : Fk) (en : En)
      (* the source entity en of k is not declared *)
  | sche_eq_entity_undeclared (e : eqn)
      (* the entity of the variable of e is not declared *)
  | sche_lhs (e : eqn) (w : tm) (r : reason)
      (* the left side of e has no sort: term_type stops at w for r *)
  | sche_rhs (e : eqn) (w : tm) (r : reason)
      (* the right side of e has no sort: term_type stops at w for r *)
  | sche_sorts_differ (e : eqn) (lhs_sort rhs_sort : srt).
      (* the left side of e has sort lhs_sort, the right side rhs_sort *)

  Inductive sch_check_result : Type :=
  | sch_ok
  | sch_bad (err : sch_error).

  (* When a complaint is true of the schema S. *)
  Definition sch_error_holds (S : Sch) (err : sch_error) : Prop :=
    match err with
    | sche_ts e => ts_error_holds java_tys obj_test (sch_ts S) e
    | sche_fk_conflict k was now =>
        In (k, was) (sch_fks S) /\ In (k, now) (sch_fks S) /\ was <> now
    | sche_att_conflict a was now =>
        In (a, was) (sch_atts S) /\ In (a, now) (sch_atts S) /\ was <> now
    | sche_att_type_undeclared a ty =>
        (exists en, In (a, (en, ty)) (sch_atts S))
        /\ ~ sig_has_sort (ts_sig (sch_ts S)) ty
    | sche_att_entity_undeclared a en =>
        (exists ty, In (a, (en, ty)) (sch_atts S)) /\ ~ In en (sch_ens S)
    | sche_fk_target_undeclared k en =>
        (exists en1, In (k, (en1, en)) (sch_fks S)) /\ ~ In en (sch_ens S)
    | sche_fk_source_undeclared k en =>
        (exists en2, In (k, (en, en2)) (sch_fks S)) /\ ~ In en (sch_ens S)
    | sche_eq_entity_undeclared e =>
        In e (sch_eqs S) /\ ~ In (sch_eq_en e) (sch_ens S)
    | sche_lhs e w r =>
        In e (sch_eqs S)
        /\ first_fault obj_test (sch_decls S) (eq_ctxt e) (eq_ctxe e)
                       (sch_eq_lhs e) w r
    | sche_rhs e w r =>
        In e (sch_eqs S)
        /\ first_fault obj_test (sch_decls S) (eq_ctxt e) (eq_ctxe e)
                       (sch_eq_rhs e) w r
    | sche_sorts_differ e l r =>
        In e (sch_eqs S)
        /\ sch_has_sort S e (sch_eq_lhs e) l
        /\ sch_has_sort S e (sch_eq_rhs e) r
        /\ l <> r
    end.

  (* ---------------------------------------------------------------- *)
  (* The check. It needs to compare variables, types, entities,        *)
  (* symbols, foreign keys and attributes, and the passed-in test of   *)
  (* external values; nothing else. Every loop goes down a list or a   *)
  (* term once, so it always ends.                                     *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.

  (* Are two (source, target) pairs the same? *)
  Definition en_en_eqb (p q : En * En) : bool :=
    if En_eq_dec (fst p) (fst q) then
      (if En_eq_dec (snd p) (snd q) then true else false)
    else false.

  Definition en_ty_eqb (p q : En * Ty) : bool :=
    if En_eq_dec (fst p) (fst q) then
      (if Ty_eq_dec (snd p) (snd q) then true else false)
    else false.

  (* Step 4: the attributes in order; for each, the target type first,
     then the source entity. *)
  Fixpoint first_bad_att (tys : list Ty) (ens : list En)
      (atts : list (Att * (En * Ty))) : option sch_error :=
    match atts with
    | [] => None
    | (a, (en, ty)) :: atts' =>
        if mem_dec Ty_eq_dec ty tys then
          if mem_dec En_eq_dec en ens then first_bad_att tys ens atts'
          else Some (sche_att_entity_undeclared a en)
        else Some (sche_att_type_undeclared a ty)
    end.

  (* Step 5: the foreign keys in order; for each, the target entity
     first, then the source entity. *)
  Fixpoint first_bad_fk (ens : list En) (fks : list (Fk * (En * En)))
    : option sch_error :=
    match fks with
    | [] => None
    | (k, (en1, en2)) :: fks' =>
        if mem_dec En_eq_dec en2 ens then
          if mem_dec En_eq_dec en1 ens then first_bad_fk ens fks'
          else Some (sche_fk_source_undeclared k en1)
        else Some (sche_fk_target_undeclared k en2)
    end.

  (* The sort of one side of the equation e.  CQL: Schema.type. *)
  Definition sch_type (S : Sch) (e : eqn) (t : tm)
    : type_result V Ty En Sym Fk Att Empty_set Empty_set Obj Cls :=
    term_type obj_test (sch_decls S) (eq_ctxt e) (eq_ctxe e)
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      empty_eq_dec empty_eq_dec t.

  (* Step 6 for one equation: its entity, the left side, the right side,
     then the two sorts compared. *)
  Definition check_sch_eq (S : Sch) (e : eqn) : option sch_error :=
    if mem_dec En_eq_dec (sch_eq_en e) (sch_ens S) then
      match sch_type S e (sch_eq_lhs e) with
      | type_bad w r => Some (sche_lhs e w r)
      | type_ok sl =>
          match sch_type S e (sch_eq_rhs e) with
          | type_bad w r => Some (sche_rhs e w r)
          | type_ok sr =>
              if sort_eqb Ty_eq_dec En_eq_dec sl sr then None
              else Some (sche_sorts_differ e sl sr)
          end
      end
    else Some (sche_eq_entity_undeclared e).

  (* Step 6, over the equations in order. *)
  Fixpoint first_bad_sch_eq (S : Sch) (es : list eqn) : option sch_error :=
    match es with
    | [] => None
    | e :: es' =>
        match check_sch_eq S e with
        | Some err => Some err
        | None => first_bad_sch_eq S es'
        end
    end.

  (* The check: steps 1 to 6. The first complaint is returned. *)
  Definition sch_check (S : Sch) : sch_check_result :=
    match ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sch_ts S)
    with
    | ts_bad err => sch_bad (sche_ts err)
    | ts_ok =>
    match first_key_conflict Fk_eq_dec en_en_eqb [] (sch_fks S) with
    | Some (k, was, now) => sch_bad (sche_fk_conflict k was now)
    | None =>
    match first_key_conflict Att_eq_dec en_ty_eqb [] (sch_atts S) with
    | Some (a, was, now) => sch_bad (sche_att_conflict a was now)
    | None =>
    match first_bad_att (sig_sorts (ts_sig (sch_ts S))) (sch_ens S)
                        (sch_atts S) with
    | Some err => sch_bad err
    | None =>
    match first_bad_fk (sch_ens S) (sch_fks S) with
    | Some err => sch_bad err
    | None =>
    match first_bad_sch_eq S (sch_eqs S) with
    | Some err => sch_bad err
    | None => sch_ok
    end end end end end end.

End BaseSchemaCheck.

Arguments sch_decls {V Ty En Sym Fk Att Obj Cls} java_tys S.
Arguments eq_ctxt {V Ty En Sym Fk Att Obj} e.
Arguments eq_ctxe {V Ty En Sym Fk Att Obj} e.
Arguments sch_has_sort {V Ty En Sym Fk Att Obj Cls} java_tys obj_test S e t s.
Arguments sch_eq_wf {V Ty En Sym Fk Att Obj Cls} java_tys obj_test S e.
Arguments sch_wf {V Ty En Sym Fk Att Obj Cls} java_tys obj_test S.
Arguments sche_ts {V Ty En Sym Fk Att Obj Cls} err.
Arguments sche_fk_conflict {V Ty En Sym Fk Att Obj Cls} k was now.
Arguments sche_att_conflict {V Ty En Sym Fk Att Obj Cls} a was now.
Arguments sche_att_type_undeclared {V Ty En Sym Fk Att Obj Cls} a ty.
Arguments sche_att_entity_undeclared {V Ty En Sym Fk Att Obj Cls} a en.
Arguments sche_fk_target_undeclared {V Ty En Sym Fk Att Obj Cls} k en.
Arguments sche_fk_source_undeclared {V Ty En Sym Fk Att Obj Cls} k en.
Arguments sche_eq_entity_undeclared {V Ty En Sym Fk Att Obj Cls} e.
Arguments sche_lhs {V Ty En Sym Fk Att Obj Cls} e w r.
Arguments sche_rhs {V Ty En Sym Fk Att Obj Cls} e w r.
Arguments sche_sorts_differ {V Ty En Sym Fk Att Obj Cls} e lhs_sort rhs_sort.
Arguments sch_ok {V Ty En Sym Fk Att Obj Cls}.
Arguments sch_bad {V Ty En Sym Fk Att Obj Cls} err.
Arguments sch_error_holds {V Ty En Sym Fk Att Obj Cls} java_tys obj_test S err.
Arguments sch_type {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e t.
Arguments sch_check {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_schema_check.v.              *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the well-formed schemas. *)
Definition sch_check_correct : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj),
    sch_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec S = sch_ok
    <-> sch_wf java_tys obj_test S.

(* A complaint from the check is true of the schema. *)
Definition sch_check_error_true : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (err : sch_error V Ty En Sym Fk Att Obj Cls),
    sch_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec S = sch_bad err
    -> sch_error_holds java_tys obj_test S err.

(* In a well-formed schema the two sides of each equation have one sort,
   and only one: the paper's  Gamma |- (t = t'): s  with Gamma = (x: a). *)
Definition sch_wf_eq_sort_unique : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (S : schema V Ty En Sym Fk Att Obj) (e : sch_eq V Ty En Sym Fk Att Obj),
    sch_wf java_tys obj_test S -> In e (sch_eqs S) ->
    exists s,
      sch_has_sort java_tys obj_test S e (sch_eq_lhs e) s
      /\ sch_has_sort java_tys obj_test S e (sch_eq_rhs e) s
      /\ forall s',
           sch_has_sort java_tys obj_test S e (sch_eq_lhs e) s'
           \/ sch_has_sort java_tys obj_test S e (sch_eq_rhs e) s'
           -> s' = s.
