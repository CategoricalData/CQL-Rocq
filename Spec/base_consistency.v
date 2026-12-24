(* Piece base-consistency: CQL's require_consistency refusal
   (Instance.validate) with the test it reads (Algebra.hasFreeTypeAlgebra,
   as InitialAlgebra overrides it through talg_is_cons and the option
   fast_consistency_check).
   The test: every equation that remains in the simplified type algebra
   (base_talg_simplify.v, CQL's talg() = talg.talg.out) must be, as it
   stands (left side, right side, in that order), one of the typeside's
   equations with the empty context.  An equation holding a labelled
   null can never pass, since a typeside equation holds none.
   With fast_consistency_check = false, a type algebra with at least
   one equation over a typeside with at least one equation passes
   without the test (InitialAlgebra: talg_is_cons = true).
   With require_consistency = true, an instance whose type algebra does
   not pass is refused, and the refusal carries the type algebra (CQL's
   message prints it).
   Defaults, as in CQL: require_consistency = true,
   fast_consistency_check = true.
   Every function computes.
   Not here: building and simplifying the type algebra (base_talg.v,
   base_talg_simplify.v); validateNoTalg, which validate() runs first
   (base-instance-check); the type-algebra decision procedure dp_ty that
   InitialAlgebra builds after talg_is_cons; Delta's own answer (it
   passes on its input's); what CQL's Instance.size() counts.*)

From Stdlib Require Import List ZArith PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_talg_simplify.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* CQL's defaults (CqlOptions.getDefault): require_consistency -> true,
   fast_consistency_check -> true. *)
Definition require_consistency_default : bool := true.
Definition fast_consistency_check_default : bool := true.

(* LiteralInstance, DeltaInstance and SaturatedInstance call validate()
   only when size() < 16 * 1024. *)
Definition consistency_size_limit : nat := 16 * 1024.

Section Consistency.

  Variables V Ty Sym Sk Att Obj : Type.

  (* Equality on everything a type-algebra term holds.  CQL: Term
     equality (identity of hash-consed terms, i.e. equals2), and Chc and
     Pair equality on generators. *)
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att Obj).
  Local Abbreviation tside := (Spec.base_typeside.typeside V Ty Sym Obj).

  (* A typeside term read as a type-algebra term.  CQL compares a
     typeside term (labelled-null type Void) with a type-algebra term
     (labelled-null type Chc<Sk, Pair<Integer, Att>>) by structure
     (hash-consing through equals2); a typeside term has no labelled
     nulls, so it is read with none. *)
  Definition cons_ts_term (t : Spec.base_typeside.ts_term V Ty Sym Obj) : ttm :=
    @Spec.base_collage.col_ts_lift V Ty Sym Empty_set Empty_set Empty_set
      (Spec.base_talg.talg_gen Sk Att) Obj t.

  (* Is the type-algebra equation (l, r) one of the typeside's equations?
     CQL: schema().typeSide.eqs.contains(new Triple<>(Collections.EMPTY_MAP,
     eq.first, eq.second)): a typeside equation whose context is empty,
     whose left side is l and whose right side is r. *)
  Definition cons_ts_has_eq (ts : tside) (e : ttm * ttm) : bool :=
    existsb
      (fun q =>
         match Spec.base_typeside.ts_eq_ctx q with
         | [] =>
             andb (Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                     Att_eq_dec Sk_eq_dec Obj_eq_dec
                     (fst e) (cons_ts_term (Spec.base_typeside.ts_eq_lhs q)))
                  (Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                     Att_eq_dec Sk_eq_dec Obj_eq_dec
                     (snd e) (cons_ts_term (Spec.base_typeside.ts_eq_rhs q)))
         | _ :: _ => false
         end)
      (Spec.base_typeside.ts_eqs ts).

  (* CQL: Algebra.hasFreeTypeAlgebra: every equation of the type algebra
     A (talg().eqs) is one of the typeside's equations. *)
  Definition has_free_type_algebra (ts : tside) (A : ta) : bool :=
    forallb (cons_ts_has_eq ts) (Spec.base_talg.talg_eqs A).

  (* The equations of A that fail the test, in A's order. *)
  Definition cons_unlisted (ts : tside) (A : ta) : list (ttm * ttm) :=
    filter (fun e => negb (cons_ts_has_eq ts e)) (Spec.base_talg.talg_eqs A).

  (* CQL: InitialAlgebra's talg_is_cons.
       if (!fast && !talg.talg.out.eqsNoDefns().isEmpty()
           && !schema().typeSide.eqs.isEmpty())  talg_is_cons = true
       else talg_is_cons = super.hasFreeTypeAlgebra()
     A is the simplified type algebra (talg.talg.out). *)
  Definition talg_is_cons (fast : bool) (ts : tside) (A : ta) : bool :=
    match fast, Spec.base_talg.talg_eqs A, Spec.base_typeside.ts_eqs ts with
    | false, _ :: _, _ :: _ => true
    | _, _, _ => has_free_type_algebra ts A
    end.

  (* What the check gives.
       cons_accepted   validate() goes on
       cons_refused A  CQL throws "Not necessarily conservative over the
                       typeside (type algebra has equations).... Type
                       algebra is" followed by A *)
  Inductive cons_result : Type :=
  | cons_accepted
  | cons_refused (A : ta).

  (* CQL: if (requireConsistency() && !algebra().hasFreeTypeAlgebra())
     throw..., with hasFreeTypeAlgebra() = talg_is_cons fast. *)
  Definition consistency_check (require fast : bool) (ts : tside) (A : ta)
      : cons_result :=
    if andb require (negb (talg_is_cons fast ts A)) then cons_refused A
    else cons_accepted.

  (* The same, behind the size guard of LiteralInstance, DeltaInstance
     and SaturatedInstance: validate() runs only when the instance's
     size() is below 16 * 1024.  `size` is that number as CQL counts
     it; it is an argument here. *)
  Definition consistency_check_sized (size : nat) (require fast : bool)
      (ts : tside) (A : ta) : cons_result :=
    if Nat.ltb size consistency_size_limit
    then consistency_check require fast ts A
    else cons_accepted.

End Consistency.

Arguments cons_ts_term {V Ty Sym Sk Att Obj} t.
Arguments cons_ts_has_eq {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec ts e.
Arguments has_free_type_algebra {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ts A.
Arguments cons_unlisted {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec ts A.
Arguments talg_is_cons {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec Sym_eq_dec
  Att_eq_dec Sk_eq_dec Obj_eq_dec fast ts A.
Arguments cons_result V Ty Sym Sk Att Obj : clear implicits.
Arguments cons_accepted {V Ty Sym Sk Att Obj}.
Arguments cons_refused {V Ty Sym Sk Att Obj} A.
Arguments consistency_check {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec require fast ts A.
Arguments consistency_check_sized {V Ty Sym Sk Att Obj} V_eq_dec Ty_eq_dec
  Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec size require fast ts A.

(* ------------------------------------------------------------------ *)
(* From an instance presentation: simplify its type algebra           *)
(* (base_talg_simplify.v, with the order of its equations given), then *)
(* check.  CQL: InstExpRaw builds the InitialAlgebra with the options  *)
(* strat and hands strat's require_consistency to LiteralInstance,     *)
(* whose constructor calls validate().                                 *)
(* ------------------------------------------------------------------ *)

(* What the whole path gives.
     ci_accepted R    the check passed; R is the simplified type algebra
                      and its definitions
     ci_refused A     the check refused; A is the simplified type algebra
     ci_bad_order o   `order` is not a permutation of the equations
     ci_talg_stop w   building the type algebra stopped (base_talg.v)
     ci_simp_stop w   the simplification stopped (base_talg_simplify.v) *)
Inductive ci_run (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| ci_accepted (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att Obj)
| ci_refused (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
| ci_bad_order (order : list nat)
| ci_talg_stop (why : Spec.base_talg.talg_stop V Ty En Sym Fk Att Gen Sk Obj)
| ci_simp_stop (why : Spec.base_talg_simplify.ts_stop V Ty Sym Sk Att Obj).

Arguments ci_accepted {V Ty En Sym Fk Att Gen Sk Obj} R.
Arguments ci_refused {V Ty En Sym Fk Att Gen Sk Obj} A.
Arguments ci_bad_order {V Ty En Sym Fk Att Gen Sk Obj} order.
Arguments ci_talg_stop {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments ci_simp_stop {V Ty En Sym Fk Att Gen Sk Obj} why.

(* The typeside the check compares against is the one of the instance's
   schema (CQL: schema().typeSide). *)
Definition consistency_inst {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (order : list nat) (reduction : Z) (require fast : bool)
    : ci_run V Ty En Sym Fk Att Gen Sk Obj :=
  match Spec.base_talg_simplify.talg_simplify_inst V_eq_dec Ty_eq_dec En_eq_dec
          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          d fuel I order reduction with
  | Spec.base_talg_simplify.tsi_bad_order o => ci_bad_order o
  | Spec.base_talg_simplify.tsi_talg_stop w => ci_talg_stop w
  | Spec.base_talg_simplify.tsi_simp_stop w => ci_simp_stop w
  | Spec.base_talg_simplify.tsi_ok R =>
      match consistency_check V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
              Sk_eq_dec Obj_eq_dec require fast
              (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I))
              (Spec.base_talg_simplify.ts_talg R) with
      | cons_accepted => ci_accepted R
      | cons_refused A => ci_refused A
      end
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_consistency.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* The syntactic test says exactly: every equation (l, r) of A is, side
   for side, a typeside equation with the empty context. *)
Definition has_free_type_algebra_spec : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (ts : Spec.base_typeside.typeside V Ty Sym Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj),
    has_free_type_algebra V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec ts A = true
    <-> (forall l r, In (l, r) (Spec.base_talg.talg_eqs A) ->
          exists q, In q (Spec.base_typeside.ts_eqs ts)
                    /\ Spec.base_typeside.ts_eq_ctx q = []
                    /\ l = cons_ts_term (Sk := Sk) (Att := Att)
                             (Spec.base_typeside.ts_eq_lhs q)
                    /\ r = cons_ts_term (Sk := Sk) (Att := Att)
                             (Spec.base_typeside.ts_eq_rhs q)).

(* The check refuses exactly when consistency is required and
   talg_is_cons says no; a refusal carries the type algebra checked. *)
Definition consistency_check_spec : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (require fast : bool)
         (ts : Spec.base_typeside.typeside V Ty Sym Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj),
    (consistency_check V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
       Obj_eq_dec require fast ts A = cons_accepted
     <-> (require = false
          \/ talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
               Obj_eq_dec fast ts A = true))
    /\ (forall A',
          consistency_check V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
            Obj_eq_dec require fast ts A = cons_refused A' -> A' = A).

(* Over a typeside with no equations, fast_consistency_check makes no
   difference: both settings run the syntactic test. *)
Definition talg_is_cons_no_ts_eqs : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (fast : bool)
         (ts : Spec.base_typeside.typeside V Ty Sym Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj),
    Spec.base_typeside.ts_eqs ts = [] ->
    talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      fast ts A
    = has_free_type_algebra V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
        Obj_eq_dec ts A.

(* With fast_consistency_check = false, a type algebra with an equation
   over a typeside with an equation passes without any test. *)
Definition talg_is_cons_slow_unchecked : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (ts : Spec.base_typeside.typeside V Ty Sym Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj),
    Spec.base_talg.talg_eqs A <> [] ->
    Spec.base_typeside.ts_eqs ts <> [] ->
    talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
      false ts A = true.

(* Under the syntactic test, a remaining equation that holds a labelled
   null (on either side) makes a required check refuse. *)
Definition consistency_null_eq_refused : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (ts : Spec.base_typeside.typeside V Ty Sym Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
         (l r : Spec.base_talg.talg_term V Ty Sym Sk Att Obj)
         (y : Spec.base_talg.talg_gen Sk Att),
    In (l, r) (Spec.base_talg.talg_eqs A) ->
    (Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y l = true
     \/ Spec.base_talg_simplify.ts_occurs Att_eq_dec Sk_eq_dec y r = true) ->
    consistency_check V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec true true ts A = cons_refused A.
