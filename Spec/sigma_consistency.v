(* Piece sigma-consistency: Sigma reports when it forces data values to
   become equal.
   CQL's SigmaInstance builds the tables of Sigma_M(I) and then runs
   validate(), whose require_consistency test refuses a result whose
   type algebra holds an equation that is not one of the typeside's
   equations (CQL: "Not necessarily conservative over the typeside (type
   algebra has equations).... Type algebra is" and the type algebra).
   Here, in CQL's order:
     1. I's equations taken in the order `order` (positions, each once;
        ts_inst_in_order of base_talg_simplify.v); a list that is not
        such a permutation is reported, not repaired;
     2. Sigma_M(I) as tables (sigma_tables of sigma_tables.v);
     3. the simplification of its type algebra with `reduction` rounds
        (talg_simplify of base_talg_simplify.v; CQL: TalgSimplifier in
        the InitialAlgebra constructor, and talg() is talg.talg.out);
        its "Contradictions" stop is reported whatever
        require_consistency says, as in CQL, where it is thrown inside
        the InitialAlgebra constructor before the option is read;
     4. the consistency check (consistency_check of base_consistency.v)
        on that simplified type algebra and the typeside of M's target
        schema (CQL: schema().typeSide with schema() = F.dst), with the
        values of require_consistency and fast_consistency_check in
        force for the sigma expression.  No size guard: SigmaInstance
        calls validate() itself after building J, at every size.
   The answer is the tables with the simplified type algebra, or the
   refusal carrying the simplified type algebra, or the first step that
   stopped and why.  Every function computes; the only loop is
   saturation's, bounded by `fuel` (inside sigma_tables).
   On CQL's path but not modelled here: the building of the type-side
   decider dp_ty (end of the InitialAlgebra constructor, after the test
   value is computed and before it is read; the test does not read
   dp_ty); validateNoTalg, which validate() runs between step 3 and
   step 4 (sorts of generators, nulls and equations: base-instance-
   check); validateMore, which runs only after the check passed or was
   switched off.  So the answer here is CQL's for inputs on which those
   three do not throw.
   Not here either: the tables themselves (sigma-tables); the check
   itself and the test it reads (base-consistency); the simplification
   (base-talg-simplify); reading option texts; the check that I is over
   M's source (sigma-check); transforms (sigma-trans, sd-unit,
   sd-counit); when Sigma keeps the type algebra (sigma-types-iff).
   allow_java_eqs_unsafe has no argument: its one use on this path is
   commented out in CQL.*)

From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_decide Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_talg Spec.base_diverge_guard
  Spec.sigma_pres.
From CqlCoq Require Spec.sigma_tables Spec.base_talg_simplify
  Spec.base_consistency.

(* ------------------------------------------------------------------ *)
(* The answer.                                                         *)
(* ------------------------------------------------------------------ *)

(* Why there is no answer.
     scs_bad_order o  `order` is not a permutation of I's equations
     scs_tables w     Sigma's tables stopped (sigma_tables.v: the
                      presentation, the divergence pre-check,
                      saturation, or the type algebra)
     scs_simp w       the simplification of the type algebra stopped
                      (base_talg_simplify.v: a contradiction between
                      two external values) *)
Inductive sigma_cons_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| scs_bad_order (order : list nat)
| scs_tables (w : Spec.sigma_tables.sigma_tables_stop
                    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| scs_simp (w : Spec.base_talg_simplify.ts_stop V Ty Sym Sk Att2 Obj).

(* What the whole run gives.
     sc_accepted o R  the check passed; o is Sigma's tables
                      (sigma_tables.v), R the simplified type algebra
                      and its definitions
     sc_refused A     consistency was required and the check refused;
                      A is the simplified type algebra (CQL prints it
                      after "Type algebra is")
     sc_stop why      a step before the check stopped *)
Inductive sigma_cons_result (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| sc_accepted
    (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
| sc_refused (A : talg V Ty Sym Sk Att2 Obj)
| sc_stop (why : sigma_cons_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments scs_bad_order {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} order.
Arguments scs_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments scs_simp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments sc_accepted {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} o R.
Arguments sc_refused {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} A.
Arguments sc_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.

(* ------------------------------------------------------------------ *)
(* Sigma, then its consistency check.                                  *)
(* ------------------------------------------------------------------ *)

Section SigmaConsistency.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres1 := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation col2 := (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation dec2 := (decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj col2).
  Local Abbreviation res :=
    (sigma_cons_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* Sigma along M of I, with its consistency check.
       dv         diverge_warn and diverge_limit (as sigma_tables)
       d          the entity-side decider over M's target (as
                  sigma_tables)
       fuel       the step limit passed to saturation (as sigma_tables)
       order      the order of I's equations (positions, each once)
       reduction  talg_reduction (default ts_reduction_default)
       require    require_consistency in force for the sigma expression
                  (default require_consistency_default = true)
       fast       fast_consistency_check in force for the sigma
                  expression (default fast_consistency_check_default =
                  true)
     Order: the equation order, the tables, the simplification, the
     check; the first that stops is reported. *)
  Definition sigma_consistency (dv : diverge_opts) (d : dec2) (fuel : nat)
      (order : list nat) (reduction : Z) (require fast : bool)
      (M : mp) (I : pres1) : res :=
    match Spec.base_talg_simplify.ts_inst_in_order order I with
    | None => sc_stop (scs_bad_order order)
    | Some I' =>
        match Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I' with
        | Spec.sigma_tables.sgt_stop w => sc_stop (scs_tables w)
        | Spec.sigma_tables.sgt_ok o =>
            match Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec
                    Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                    (Spec.sigma_tables.sgt_out_talg o) reduction with
            | Spec.base_talg_simplify.ts_fail w => sc_stop (scs_simp w)
            | Spec.base_talg_simplify.ts_ok R =>
                match Spec.base_consistency.consistency_check V_eq_dec
                        Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                        require fast (sch_ts (map_dst M))
                        (Spec.base_talg_simplify.ts_talg R) with
                | Spec.base_consistency.cons_accepted => sc_accepted o R
                | Spec.base_consistency.cons_refused A => sc_refused A
                end
            end
        end
    end.

  (* With CQL's defaults for the two consistency options (an expression
     and a program that set neither). *)
  Definition sigma_consistency_default (dv : diverge_opts) (d : dec2)
      (fuel : nat) (order : list nat) (reduction : Z) (M : mp) (I : pres1)
      : res :=
    sigma_consistency dv d fuel order reduction
      Spec.base_consistency.require_consistency_default
      Spec.base_consistency.fast_consistency_check_default M I.

End SigmaConsistency.

Arguments sigma_consistency {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dv d fuel order reduction require fast M I.
Arguments sigma_consistency_default
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  dv d fuel order reduction M I.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_consistency.v). Statements only.     *)
(* ------------------------------------------------------------------ *)

(* Refused exactly when: the order is good, Sigma's tables are built,
   the simplification finishes, consistency is required, and
   talg_is_cons says no on the simplified type algebra over the
   typeside of M's target; the refusal carries that type algebra. *)
Definition sigma_consistency_refused_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att2 Obj),
    sigma_consistency V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel order reduction require fast M I = sc_refused A
    <->
    exists I' o R,
      Spec.base_talg_simplify.ts_inst_in_order order I = Some I' /\
      Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I'
        = Spec.sigma_tables.sgt_ok o /\
      Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec (Spec.sigma_tables.sgt_out_talg o)
        reduction = Spec.base_talg_simplify.ts_ok R /\
      require = true /\
      Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec fast (sch_ts (map_dst M))
        (Spec.base_talg_simplify.ts_talg R) = false /\
      A = Spec.base_talg_simplify.ts_talg R.

(* Accepted exactly when: the order is good, Sigma's tables o are
   built, the simplification gives R, and either consistency is not
   required or talg_is_cons says yes on R's type algebra over the
   typeside of M's target.  The answer is then Sigma's tables
   unchanged. *)
Definition sigma_consistency_accepted_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj),
    sigma_consistency V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel order reduction require fast M I = sc_accepted o R
    <->
    exists I',
      Spec.base_talg_simplify.ts_inst_in_order order I = Some I' /\
      Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I'
        = Spec.sigma_tables.sgt_ok o /\
      Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec (Spec.sigma_tables.sgt_out_talg o)
        reduction = Spec.base_talg_simplify.ts_ok R /\
      (require = false \/
       Spec.base_consistency.talg_is_cons V_eq_dec Ty_eq_dec Sym_eq_dec
         Att2_eq_dec Sk_eq_dec Obj_eq_dec fast (sch_ts (map_dst M))
         (Spec.base_talg_simplify.ts_talg R) = true).

(* With require_consistency = false the answer is never a refusal. *)
Definition sigma_consistency_not_required : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (fast : bool)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att2 Obj),
    sigma_consistency V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel order reduction false fast M I <> sc_refused A.

(* The check adds only a refusal: every stop of the steps before it is
   passed on unchanged, and the check itself never stops. *)
Definition sigma_consistency_stop_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat) (order : list nat) (reduction : Z) (require fast : bool)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    let run := sigma_consistency V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                 Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel order reduction
                 require fast M I in
    let tables := fun I' =>
      Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I' in
    (run = sc_stop (scs_bad_order order)
       <-> Spec.base_talg_simplify.ts_inst_in_order order I = None) /\
    (forall w, run = sc_stop (scs_tables w)
       <-> exists I', Spec.base_talg_simplify.ts_inst_in_order order I = Some I'
                      /\ tables I' = Spec.sigma_tables.sgt_stop w) /\
    (forall w, run = sc_stop (scs_simp w)
       <-> exists I' o,
             Spec.base_talg_simplify.ts_inst_in_order order I = Some I' /\
             tables I' = Spec.sigma_tables.sgt_ok o /\
             Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec
               Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
               (Spec.sigma_tables.sgt_out_talg o) reduction
             = Spec.base_talg_simplify.ts_fail w).

(* "Sigma reports when it forces data values to become equal", with
   CQL's defaults (require_consistency = true, fast_consistency_check =
   true): if Sigma's tables are built and simplified, and an equation
   (l, r) remains in the simplified type algebra that is not, side for
   side, a typeside equation of M's target with the empty context (for
   example two distinct constants made equal by merging rows), the
   answer is the refusal carrying that type algebra. *)
Definition sigma_consistency_default_refuses : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat) (order : list nat) (reduction : Z)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (I' : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att2 Obj)
         (l r : talg_term V Ty Sym Sk Att2 Obj),
    Spec.base_talg_simplify.ts_inst_in_order order I = Some I' ->
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I'
      = Spec.sigma_tables.sgt_ok o ->
    Spec.base_talg_simplify.talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec
      Att2_eq_dec Sk_eq_dec Obj_eq_dec (Spec.sigma_tables.sgt_out_talg o)
      reduction = Spec.base_talg_simplify.ts_ok R ->
    In (l, r) (talg_eqs (Spec.base_talg_simplify.ts_talg R)) ->
    Spec.base_consistency.cons_ts_has_eq V_eq_dec Ty_eq_dec Sym_eq_dec
      Att2_eq_dec Sk_eq_dec Obj_eq_dec (sch_ts (map_dst M)) (l, r) = false ->
    sigma_consistency_default V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel order reduction M I
    = sc_refused (Spec.base_talg_simplify.ts_talg R).

(* A stop does not depend on the two consistency options: the steps
   before the check (the order, the tables, the simplification and its
   contradictions) stop the same way whatever require_consistency and
   fast_consistency_check say. *)
Definition sigma_consistency_stop_any_options : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat) (order : list nat) (reduction : Z)
         (require1 fast1 require2 fast2 : bool)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (w : sigma_cons_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    sigma_consistency V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel order reduction require1 fast1 M I = sc_stop w
    <->
    sigma_consistency V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel order reduction require2 fast2 M I = sc_stop w.
