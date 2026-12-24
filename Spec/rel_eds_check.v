(* Piece rel-eds-check: the sort check of constraints, CQL ED.validate,
   and the Constraints constructor with that check.
   ED.validate (ED.java lines 920-961): the forall variables As are split
   into a type context (sort a type) and an entity context (sort an
   entity); then, for each equation of the forall-where part Awh, the
   LEFT side alone is given to Term.type (base_term_type.v, term_type)
   over the schema's typeside types and symbols, external types,
   entities, attributes and foreign keys. The sort found is not kept.
   What it leaves alone: the right side of each Awh equation, the
   exists variables Es, the exists-where part Ewh, `unique`; the two
   sides' sorts are not compared.
   The Constraints constructor (Constraints.java lines 123-130): desugar
   (rel_sigma_eds.v), then ED.validate on each resulting ED, in order,
   against the constructor's schema.
   A refusal carries what Term.type's error names: the subterm where the
   check stopped and the reason.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_typeside_check
  Spec.base_schema_check Spec.rel_sigma_eds.

(* ------------------------------------------------------------------ *)
(* ED.validate                                                         *)
(* ------------------------------------------------------------------ *)

Section EdCheck.

  (* V Ty En Sym Fk Att Obj as in base_schema.v; Cls as in
     base_schema_check.v (LEFT OPEN: what a class is). *)
  Variables V Ty En Sym Fk Att Obj Cls : Type.

  Local Abbreviation stm := (Spec.base_schema.sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation srt := (Spec.base_term_type.sort Ty En).
  Local Abbreviation ED := (Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj).
  Local Abbreviation Sch := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Local Abbreviation reason :=
    (Spec.base_term_type.type_reason V Ty En Sym Fk Att Empty_set Empty_set
       Obj Cls).

  (* The external types of the typeside (CQL sch.typeSide.js.java_tys)
     and the test of an external value against its class. These are
     passed in, as in base_schema_check.v. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.

  (* The type-sorted entries of a variable list, in order. *)
  Fixpoint ty_entries (l : list (V * srt)) : list (V * Ty) :=
    match l with
    | [] => []
    | (x, Spec.base_term_type.s_ty ty) :: l' => (x, ty) :: ty_entries l'
    | (_, Spec.base_term_type.s_en _) :: l' => ty_entries l'
    end.

  (* The entity-sorted entries of a variable list, in order. *)
  Fixpoint en_entries (l : list (V * srt)) : list (V * En) :=
    match l with
    | [] => []
    | (x, Spec.base_term_type.s_en en) :: l' => (x, en) :: en_entries l'
    | (_, Spec.base_term_type.s_ty _) :: l' => en_entries l'
    end.

  (* The two contexts validate builds from As (ED.java lines 949-957):
     m, the variables whose sort is a type (Chc left), and n, those whose
     sort is an entity (Chc right). As is a map: one sort per variable.
     ed_as is read with maps_to (first entry of a key counts), so the
     later entries of a key are dropped first (dedup_keys of
     rel_sigma_eds.v); each variable then lands in exactly one context. *)
  Definition ed_ctxt (e : ED) : list (V * Ty) :=
    ty_entries (Spec.rel_sigma_eds.dedup_keys V_eq_dec
                  (Spec.rel_sigma_eds.ed_as e)).
  Definition ed_ctxe (e : ED) : list (V * En) :=
    en_entries (Spec.rel_sigma_eds.dedup_keys V_eq_dec
                  (Spec.rel_sigma_eds.ed_as e)).

  (* What validate hands to Term.type besides the contexts: the schema's
     typeside types and symbols, external types, entities, attributes,
     foreign keys (ED.java lines 958-967). CQL passes null for the
     generators and labelled nulls; the ED terms have none (Void), so
     the empty lists of sch_decls are never read. *)
  Definition ed_decls (S : Sch)
    : Spec.base_term_type.term_decls Ty En Sym Fk Att Empty_set Empty_set Cls :=
    Spec.base_schema_check.sch_decls java_tys S.

  (* The sort check of one left side.  CQL: x.first.type(m, n,...). *)
  Definition ed_lhs_type (S : Sch) (e : ED) (t : stm)
    : Spec.base_term_type.type_result V Ty En Sym Fk Att Empty_set Empty_set
        Obj Cls :=
    Spec.base_term_type.term_type obj_test (ed_decls S) (ed_ctxt e) (ed_ctxe e)
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Spec.base_typeside_check.empty_eq_dec
      Spec.base_typeside_check.empty_eq_dec t.

  (* The answer of the check.
       edc_ok          accepted
       edc_bad w r     refused: Term.type stopped at the subterm w for
                       the reason r (CQL: the RuntimeException of
                       Term.type, passed out unchanged) *)
  Inductive ed_check_result : Type :=
  | edc_ok
  | edc_bad (at_term : stm) (why : reason).

  (* The loop over Awh: the left side of each equation, in list order;
     the first refusal is the answer. *)
  Fixpoint awh_check (S : Sch) (e : ED) (eqs : list (stm * stm))
    : ed_check_result :=
    match eqs with
    | [] => edc_ok
    | (l, _) :: eqs' =>
        match ed_lhs_type S e l with
        | Spec.base_term_type.type_bad w r => edc_bad w r
        | Spec.base_term_type.type_ok _ => awh_check S e eqs'
        end
    end.

  (* ED.validate (ED.java lines 920-961). *)
  Definition ed_validate (S : Sch) (e : ED) : ed_check_result :=
    awh_check S e (Spec.rel_sigma_eds.ed_awh e).

  (* Stated without computing: in the contexts of e, t has the sort s. *)
  Definition ed_has_sort (S : Sch) (e : ED) (t : stm) (s : srt) : Prop :=
    Spec.base_term_type.has_sort obj_test (ed_decls S) (ed_ctxt e) (ed_ctxe e)
      t s.

  (* e passes validate: the left side of every forall-where equation has
     a sort. Nothing is said about right sides, Es, Ewh, unique. *)
  Definition ed_valid (S : Sch) (e : ED) : Prop :=
    forall l r, In (l, r) (Spec.rel_sigma_eds.ed_awh e) ->
      exists s, ed_has_sort S e l s.

  (* The check of a list of EDs against one schema, in list order; the
     first refusal is the answer.  CQL: the loop of the Constraints
     constructor, Constraints.java lines 127-129. *)
  Fixpoint eds_validate (S : Sch) (l : list ED) : ed_check_result :=
    match l with
    | [] => edc_ok
    | e :: l' =>
        match ed_validate S e with
        | edc_ok => eds_validate S l'
        | edc_bad w r => edc_bad w r
        end
    end.

  (* The check of a constraints value: its EDs against its schema. *)
  Definition constraints_validate
      (C : Spec.rel_sigma_eds.constraints V Ty En Sym Fk Att Obj)
    : ed_check_result :=
    eds_validate (Spec.rel_sigma_eds.cs_schema C) (Spec.rel_sigma_eds.cs_eds C).

End EdCheck.

Arguments ty_entries {V Ty En} l.
Arguments en_entries {V Ty En} l.
Arguments ed_ctxt {V Ty En Sym Fk Att Obj} V_eq_dec e.
Arguments ed_ctxe {V Ty En Sym Fk Att Obj} V_eq_dec e.
Arguments ed_decls {V Ty En Sym Fk Att Obj Cls} java_tys S.
Arguments ed_lhs_type {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e t.
Arguments ed_check_result V Ty En Sym Fk Att Obj Cls : clear implicits.
Arguments edc_ok {V Ty En Sym Fk Att Obj Cls}.
Arguments edc_bad {V Ty En Sym Fk Att Obj Cls} at_term why.
Arguments awh_check {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e eqs.
Arguments ed_validate {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S e.
Arguments ed_has_sort {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec S e t s.
Arguments ed_valid {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec S e.
Arguments eds_validate {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec S l.
Arguments constraints_validate {V Ty En Sym Fk Att Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec C.

(* ------------------------------------------------------------------ *)
(* The Constraints constructor, with ED.validate.                      *)
(* ------------------------------------------------------------------ *)

Section Make.

  Variables V Ty En Sym Fk Att Obj Cls : Type.

  Local Abbreviation stm := (Spec.base_schema.sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation ED := (Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj).
  Local Abbreviation Sch := (Spec.base_schema.schema V Ty En Sym Fk Att Obj).
  Local Abbreviation CS := (Spec.rel_sigma_eds.constraints V Ty En Sym Fk Att Obj).
  Local Abbreviation reason :=
    (Spec.base_term_type.type_reason V Ty En Sym Fk Att Empty_set Empty_set
       Obj Cls).

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  (* The new name of a copied exists variable (CQL: v + "_des_0"), as in
     rel_sigma_eds.v. *)
  Variable des0 : V -> V.

  (* The answer of the constructor.
       csm_ok c        the constraints
       csm_bad w r     refused by ED.validate on one of the desugared EDs:
                       Term.type stopped at w for the reason r *)
  Inductive cs_make_result : Type :=
  | csm_ok (c : CS)
  | csm_bad (at_term : stm) (why : reason).

  (* new Constraints(schema, eds, options) (Constraints.java lines
     123-130): desugar, then validate each desugared ED, in order,
     against schema. *)
  Definition constraints_make_checked (S : Sch) (l : list ED) : cs_make_result :=
    let c := Spec.rel_sigma_eds.constraints_make V_eq_dec Ty_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Obj_eq_dec des0 S l in
    match constraints_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec c with
    | edc_ok => csm_ok c
    | edc_bad w r => csm_bad w r
    end.

End Make.

Arguments cs_make_result V Ty En Sym Fk Att Obj Cls : clear implicits.
Arguments csm_ok {V Ty En Sym Fk Att Obj Cls} c.
Arguments csm_bad {V Ty En Sym Fk Att Obj Cls} at_term why.
Arguments constraints_make_checked {V Ty En Sym Fk Att Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Obj_eq_dec des0 S l.

(* ------------------------------------------------------------------ *)
(* Statements (proved in Proofs/rel_eds_check.v).                      *)
(* ------------------------------------------------------------------ *)

(* The contexts are As split by sort: x stands for the type ty in the
   type context exactly when As maps x to the type ty (first entry
   counts), likewise for entities; and no variable is in both. *)
Definition ed_ctx_spec : Prop :=
  forall (V Ty En Sym Fk Att Obj : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj),
    (forall x ty,
       Spec.base_term_type.maps_to (ed_ctxt V_eq_dec e) x ty
       <-> Spec.base_term_type.maps_to (Spec.rel_sigma_eds.ed_as e) x
             (Spec.base_term_type.s_ty ty))
    /\ (forall x en,
       Spec.base_term_type.maps_to (ed_ctxe V_eq_dec e) x en
       <-> Spec.base_term_type.maps_to (Spec.rel_sigma_eds.ed_as e) x
             (Spec.base_term_type.s_en en))
    /\ (forall x,
       Spec.base_term_type.has_key (ed_ctxt V_eq_dec e) x ->
       Spec.base_term_type.no_key (ed_ctxe V_eq_dec e) x).

(* validate accepts e exactly when every forall-where left side has a
   sort. *)
Definition ed_validate_ok_iff : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj),
    ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e = edc_ok
    <-> ed_valid java_tys obj_test V_eq_dec S e.

(* Which refusal: validate refuses e at w for the reason r exactly when
   some forall-where equation (l, r') has the first fault (w, r) in its
   left side l and every equation before it has a well-sorted left
   side. *)
Definition ed_validate_bad_iff : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj)
         (w : Spec.base_schema.sch_term V Ty Sym Fk Att Obj)
         (r : Spec.base_term_type.type_reason V Ty En Sym Fk Att
                Empty_set Empty_set Obj Cls),
    ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e = edc_bad w r
    <-> exists pre l r' post,
          Spec.rel_sigma_eds.ed_awh e = pre ++ (l, r') :: post
          /\ (forall l0 r0, In (l0, r0) pre ->
                exists s, ed_has_sort java_tys obj_test V_eq_dec S e l0 s)
          /\ Spec.base_term_type.first_fault obj_test (ed_decls java_tys S)
               (ed_ctxt V_eq_dec e) (ed_ctxe V_eq_dec e) l w r.

(* The "name collision" refusal of Term.type is never the answer. *)
Definition ed_validate_no_collision : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (e : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj)
         (w : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) (x : V),
    ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e
    <> edc_bad w (Spec.base_term_type.tr_var_collision x).

(* What validate leaves alone: two EDs with the same forall variables
   and the same forall-where left sides, in the same order, get the
   same answer, whatever their right sides, exists variables,
   exists-where equations and `unique`. *)
Definition ed_validate_reads_only : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (e1 e2 : Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj),
    Spec.rel_sigma_eds.ed_as e1 = Spec.rel_sigma_eds.ed_as e2 ->
    map fst (Spec.rel_sigma_eds.ed_awh e1)
      = map fst (Spec.rel_sigma_eds.ed_awh e2) ->
    ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e1
    = ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec S e2.

(* A constraints value passes exactly when each of its EDs passes
   validate against its schema. *)
Definition constraints_validate_ok_iff : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (C : Spec.rel_sigma_eds.constraints V Ty En Sym Fk Att Obj),
    constraints_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec C = edc_ok
    <-> (forall e, In e (Spec.rel_sigma_eds.cs_eds C) ->
          ed_valid java_tys obj_test V_eq_dec (Spec.rel_sigma_eds.cs_schema C) e).

(* Which refusal for a constraints value: the refusal of the first ED,
   in list order, that validate refuses. *)
Definition constraints_validate_bad_iff : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (C : Spec.rel_sigma_eds.constraints V Ty En Sym Fk Att Obj)
         (w : Spec.base_schema.sch_term V Ty Sym Fk Att Obj)
         (r : Spec.base_term_type.type_reason V Ty En Sym Fk Att
                Empty_set Empty_set Obj Cls),
    constraints_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec C = edc_bad w r
    <-> exists pre e post,
          Spec.rel_sigma_eds.cs_eds C = pre ++ e :: post
          /\ (forall e0, In e0 pre ->
                ed_valid java_tys obj_test V_eq_dec
                  (Spec.rel_sigma_eds.cs_schema C) e0)
          /\ ed_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec
               (Spec.rel_sigma_eds.cs_schema C) e = edc_bad w r.

(* The checked constructor gives the unchecked one's constraints when
   every desugared ED passes validate against S, and otherwise refuses
   with validate's refusal. *)
Definition constraints_make_checked_spec : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (des0 : V -> V)
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (l : list (Spec.rel_sigma_eds.ed V Ty En Sym Fk Att Obj)),
    let ds := Spec.rel_sigma_eds.desugar V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Obj_eq_dec des0 l in
    (forall c,
       constraints_make_checked java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
         Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 S l = csm_ok c
       <-> c = Spec.rel_sigma_eds.Build_constraints S ds
           /\ (forall e, In e ds -> ed_valid java_tys obj_test V_eq_dec S e))
    /\ (forall w r,
       constraints_make_checked java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
         Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec des0 S l = csm_bad w r
       <-> eds_validate java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
             Sym_eq_dec Fk_eq_dec Att_eq_dec S ds = edc_bad w r).
