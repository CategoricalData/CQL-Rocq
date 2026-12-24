(* Piece base-typeside-check: reject an ill-formed typeside.
   The check of a typeside (base_typeside.v) as a function that answers
   "ok" or the reason for refusing, and what "well formed" means, stated
   without computing anything.
   What is checked, in this order:
     1. no equation's context names a variable twice
        (CQL: TyExpRaw.yyy, "Duplicate bound variable");
     2. the types and symbols form a signature: base_sig_check of
        base_sig.v, unchanged (CQL: first loop of TypeSide.validate);
     3. for each equation: every type in its context is declared; each
        side has a sort in that context (CQL: TypeSide.type, that is
        Term.type, here term_type of base_term_type.v); the two sorts
        are the same (CQL: second loop of TypeSide.validate,
        "lhs type is... but rhs type is...").
   Not here: the checks on external (Java) types, parsers and functions
   at the end of TypeSide.validate, and validateJava; the decider and
   the triviality check.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside.

(* Equality on a type with no values. Used for the entity, foreign-key,
   attribute, generator and labelled-null positions of a typeside term
   (CQL: Void). *)
Definition empty_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
  match x with end.

Section BaseTypesideCheck.

  (* What a typeside is built from (see base_typeside.v), and
       Cls  what an external type is given as its class of values
            (CQL: a String naming a Java class). LEFT OPEN, as in
            base_term_type.v. *)
  Variables V Ty Sym Obj Cls : Type.

  Local Abbreviation T    := (typeside V Ty Sym Obj).
  Local Abbreviation eqn  := (ts_eq V Ty Sym Obj).
  Local Abbreviation tm   := (ts_term V Ty Sym Obj).
  Local Abbreviation reason :=
    (type_reason V Ty Empty_set Sym Empty_set Empty_set Empty_set Empty_set
                 Obj Cls).

  (* What TypeSide.type hands to Term.type besides the context: the
     declared types and symbols, the external types (js.java_tys), and
     nothing for entities, attributes, foreign keys, generators and
     labelled nulls. The external types and the test of an external value
     against its class are LEFT OPEN: passed in, since the external part
     of a typeside is another piece. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Definition ts_decls (S : base_sig Ty Sym)
    : term_decls Ty Empty_set Sym Empty_set Empty_set Empty_set Empty_set Cls :=
    Build_term_decls S java_tys [] [] [] [] [].

  (* No entity context: an equation's context binds types only. *)
  Definition no_en_ctx : list (V * Empty_set) := [].

  (* ---------------------------------------------------------------- *)
  (* Well formed, stated without computing anything.                   *)
  (* ---------------------------------------------------------------- *)

  (* "In context ctx, t has the type ty" (Term.type with the typeside's
     declarations). *)
  Definition ts_has_type (S : base_sig Ty Sym) (ctx : list (V * Ty))
      (t : tm) (ty : Ty) : Prop :=
    has_sort obj_test (ts_decls S) ctx no_en_ctx t (s_ty ty).

  (* An equation of a typeside with signature S is well formed when
     (a) its context names each variable once;
     (b) every type in its context is a declared type;
     (c) both sides have one and the same type in that context. *)
  Definition ts_eq_wf (S : base_sig Ty Sym) (e : eqn) : Prop :=
    NoDup (map fst (ts_eq_ctx e))
    /\ (forall x ty, In (x, ty) (ts_eq_ctx e) -> sig_has_sort S ty)
    /\ exists ty, ts_has_type S (ts_eq_ctx e) (ts_eq_lhs e) ty
                  /\ ts_has_type S (ts_eq_ctx e) (ts_eq_rhs e) ty.

  (* A typeside is well formed when its types and symbols form a
     signature and each of its equations is well formed. *)
  Definition ts_wf (Ts : T) : Prop :=
    base_sig_wf (ts_sig Ts)
    /\ forall e, In e (ts_eqs Ts) -> ts_eq_wf (ts_sig Ts) e.

  (* ---------------------------------------------------------------- *)
  (* Reasons for refusing.                                             *)
  (* ---------------------------------------------------------------- *)

  Inductive ts_error : Type :=
  | tse_sig (e : sig_error Ty Sym)
      (* the types and symbols are not a signature (base_sig.v) *)
  | tse_dup_var (e : eqn) (x : V)
      (* the context of e names x twice *)
  | tse_ctx_undeclared (e : eqn) (x : V) (ty : Ty)
      (* the context of e gives x the type ty, which is not declared *)
  | tse_lhs (e : eqn) (w : tm) (r : reason)
      (* the left side of e has no sort: term_type stops at w for r *)
  | tse_rhs (e : eqn) (w : tm) (r : reason)
      (* the right side of e has no sort: term_type stops at w for r *)
  | tse_sorts_differ (e : eqn) (lhs_ty rhs_ty : Ty).
      (* the left side of e has type lhs_ty, the right side rhs_ty *)

  Inductive ts_check_result : Type :=
  | ts_ok
  | ts_bad (e : ts_error).

  (* When a complaint is true of the typeside Ts. *)
  Definition ts_error_holds (Ts : T) (err : ts_error) : Prop :=
    match err with
    | tse_sig e => sig_error_holds (ts_sig Ts) e
    | tse_dup_var e x =>
        In e (ts_eqs Ts)
        /\ exists l1 ty1 l2 ty2 l3,
             ts_eq_ctx e = l1 ++ (x, ty1) :: l2 ++ (x, ty2) :: l3
    | tse_ctx_undeclared e x ty =>
        In e (ts_eqs Ts) /\ In (x, ty) (ts_eq_ctx e)
        /\ ~ sig_has_sort (ts_sig Ts) ty
    | tse_lhs e w r =>
        In e (ts_eqs Ts)
        /\ first_fault obj_test (ts_decls (ts_sig Ts)) (ts_eq_ctx e) no_en_ctx
                       (ts_eq_lhs e) w r
    | tse_rhs e w r =>
        In e (ts_eqs Ts)
        /\ first_fault obj_test (ts_decls (ts_sig Ts)) (ts_eq_ctx e) no_en_ctx
                       (ts_eq_rhs e) w r
    | tse_sorts_differ e l r =>
        In e (ts_eqs Ts)
        /\ ts_has_type (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) l
        /\ ts_has_type (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) r
        /\ l <> r
    end.

  (* ---------------------------------------------------------------- *)
  (* The check. It needs to compare variables, types and symbols, and  *)
  (* the passed-in test of external values; nothing else. Every loop   *)
  (* goes down a list or a term once, so it always ends.               *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.

  (* The first variable of ctx that an earlier entry (or `seen`)
     already names.  CQL: TyExpRaw.yyy, which throws on the first
     repeated name. *)
  Fixpoint first_dup_var (seen : list V) (ctx : list (V * Ty)) : option V :=
    match ctx with
    | [] => None
    | (x, _) :: ctx' =>
        if mem_dec V_eq_dec x seen then Some x
        else first_dup_var (x :: seen) ctx'
    end.

  (* Step 1, over the equations in order. *)
  Fixpoint first_dup_eq (es : list eqn) : option ts_error :=
    match es with
    | [] => None
    | e :: es' =>
        match first_dup_var [] (ts_eq_ctx e) with
        | Some x => Some (tse_dup_var e x)
        | None => first_dup_eq es'
        end
    end.

  (* The first entry of ctx whose type is not among the types ts. *)
  Fixpoint first_ctx_undeclared (ts : list Ty) (ctx : list (V * Ty))
    : option (V * Ty) :=
    match ctx with
    | [] => None
    | (x, ty) :: ctx' =>
        if mem_dec Ty_eq_dec ty ts then first_ctx_undeclared ts ctx'
        else Some (x, ty)
    end.

  (* The sort of a typeside term in a context.  CQL: TypeSide.type. *)
  Definition ts_type (S : base_sig Ty Sym) (ctx : list (V * Ty)) (t : tm)
    : type_result V Ty Empty_set Sym Empty_set Empty_set Empty_set Empty_set
                  Obj Cls :=
    term_type obj_test (ts_decls S) ctx no_en_ctx
      V_eq_dec Ty_eq_dec empty_eq_dec Sym_eq_dec
      empty_eq_dec empty_eq_dec empty_eq_dec empty_eq_dec t.

  (* The type in a sort of a typeside term. There are no entities. *)
  Definition sort_ty (s : sort Ty Empty_set) : Ty :=
    match s with
    | s_ty ty => ty
    | s_en en => match en with end
    end.

  (* Step 3 for one equation: the context's types, the left side, the
     right side, then the two types compared.  CQL: the second loop of
     TypeSide.validate. *)
  Definition check_eq (S : base_sig Ty Sym) (e : eqn) : option ts_error :=
    match first_ctx_undeclared (sig_sorts S) (ts_eq_ctx e) with
    | Some (x, ty) => Some (tse_ctx_undeclared e x ty)
    | None =>
        match ts_type S (ts_eq_ctx e) (ts_eq_lhs e) with
        | type_bad w r => Some (tse_lhs e w r)
        | type_ok sl =>
            match ts_type S (ts_eq_ctx e) (ts_eq_rhs e) with
            | type_bad w r => Some (tse_rhs e w r)
            | type_ok sr =>
                if Ty_eq_dec (sort_ty sl) (sort_ty sr) then None
                else Some (tse_sorts_differ e (sort_ty sl) (sort_ty sr))
            end
        end
    end.

  (* Step 3, over the equations in order. *)
  Fixpoint first_bad_eq (S : base_sig Ty Sym) (es : list eqn)
    : option ts_error :=
    match es with
    | [] => None
    | e :: es' =>
        match check_eq S e with
        | Some err => Some err
        | None => first_bad_eq S es'
        end
    end.

  (* The check: step 1, step 2, step 3. The first complaint is
     returned. *)
  Definition ts_check (Ts : T) : ts_check_result :=
    match first_dup_eq (ts_eqs Ts) with
    | Some err => ts_bad err
    | None =>
        match base_sig_check Ty_eq_dec Sym_eq_dec (ts_sig Ts) with
        | sig_bad e => ts_bad (tse_sig e)
        | sig_ok =>
            match first_bad_eq (ts_sig Ts) (ts_eqs Ts) with
            | Some err => ts_bad err
            | None => ts_ok
            end
        end
    end.

End BaseTypesideCheck.

Arguments ts_decls {Ty Sym Cls} java_tys S.
Arguments no_en_ctx {V}.
Arguments ts_has_type {V Ty Sym Obj Cls} java_tys obj_test S ctx t ty.
Arguments ts_eq_wf {V Ty Sym Obj Cls} java_tys obj_test S e.
Arguments ts_wf {V Ty Sym Obj Cls} java_tys obj_test Ts.
Arguments tse_sig {V Ty Sym Obj Cls} e.
Arguments tse_dup_var {V Ty Sym Obj Cls} e x.
Arguments tse_ctx_undeclared {V Ty Sym Obj Cls} e x ty.
Arguments tse_lhs {V Ty Sym Obj Cls} e w r.
Arguments tse_rhs {V Ty Sym Obj Cls} e w r.
Arguments tse_sorts_differ {V Ty Sym Obj Cls} e lhs_ty rhs_ty.
Arguments ts_ok {V Ty Sym Obj Cls}.
Arguments ts_bad {V Ty Sym Obj Cls} e.
Arguments ts_error_holds {V Ty Sym Obj Cls} java_tys obj_test Ts err.
Arguments ts_type {V Ty Sym Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec Sym_eq_dec S ctx t.
Arguments sort_ty {Ty} s.
Arguments ts_check {V Ty Sym Obj Cls} java_tys obj_test
  V_eq_dec Ty_eq_dec Sym_eq_dec Ts.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_typeside_check.v.            *)
(* ------------------------------------------------------------------ *)

(* The check accepts exactly the well-formed typesides. *)
Definition ts_check_correct : Prop :=
  forall (V Ty Sym Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Ts : typeside V Ty Sym Obj),
    ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts = ts_ok
    <-> ts_wf java_tys obj_test Ts.

(* A complaint from the check is true of the typeside. *)
Definition ts_check_error_true : Prop :=
  forall (V Ty Sym Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Ts : typeside V Ty Sym Obj) (err : ts_error V Ty Sym Obj Cls),
    ts_check java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Ts = ts_bad err
    -> ts_error_holds java_tys obj_test Ts err.

(* In a well-formed typeside the two sides of each equation have one
   type, and only one: the paper's  Gamma |- (t = t'): s. *)
Definition ts_wf_eq_sort_unique : Prop :=
  forall (V Ty Sym Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (Ts : typeside V Ty Sym Obj) (e : ts_eq V Ty Sym Obj),
    ts_wf java_tys obj_test Ts -> In e (ts_eqs Ts) ->
    exists ty,
      ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) ty
      /\ ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) ty
      /\ forall ty',
           ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_lhs e) ty'
           \/ ts_has_type java_tys obj_test (ts_sig Ts) (ts_eq_ctx e) (ts_eq_rhs e) ty'
           -> ty' = ty.
