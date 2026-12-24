(* Piece base-dp-ty: the decider for the values of an instance (CQL's
   dp_ty, built at the end of the five-argument InitialAlgebra
   constructor), and when building it refuses.
   CQL builds it from:
     - the theory TAlg.toCollage(typeSide, true): the typeside's types
       and function symbols, the type algebra's generators (labelled
       nulls and row.attribute generators) with their types, and as
       equations first the typeside's own equations, then each equation
       of the type algebra with an empty context; no entities, foreign
       keys, attributes or instance generators;
     - the options of the instance with CQL's prover option replaced by the value
       of `second_prover` (default auto) and `completion_precedence`
       cleared;
     - CqlProver.createInstance, so no triviality check.
   Inside CqlProver: the collage is simplified first (Spec.base_decide_simplify, build_simplified), then the decider the
   name gives is built from the simplified theory; for `auto` the choice
   is made on the simplified theory (Spec.base_decide_auto), and
   no choice is CQL's refusal (CqlProver's "Cannot automatically chose"
   message).
   Our `auto` has no `program` case (base_decide_auto), so where
   CQL's auto would pick `program` and build, ours refuses.
   The type algebra is an argument: any presentation passed in (base_talg's
   record talg). Which presentation CQL passes in (its type algebra after
   up to talg_reduction steps of TalgSimplifier; by default
   talg_reduction is Integer.MAX_VALUE, so the fully simplified type
   algebra) is not fixed here.
   Names of CQL's provers whose decider is not in the first slice (monoidal_fixed,
   program, completion, fail, e, vampire, egglog) give a separate result,
   dpt_not_in_slice, never a decider and never CQL's refusal.
   Not here: reading option values (base_option_values), the
   seven-argument InitialAlgebra constructor, how InitialAlgebra.eq
   routes value questions to dp_ty (intoY), the egglog chase result,
   the typeside's own CQL prover built by Schema.terminal, external (Java)
   values in KBtoDP, the consistency flag talg_is_cons.
   Sources: CQL InitialAlgebra.java,
   Algebra.java (talg, TAlg, toCollage), TalgSimplifier.java,
   TypeSide.java (collage), Eq.java, Schema.java (terminal),
   CqlProver.java (ProverName, createInstance, constructor, auto),
   Collage.java (isGround), CqlOptions.java, CqlHelp.java, CQL's
   tests.*)

From Stdlib Require Import List String ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_typeside
  Spec.base_decide Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_monoidal Spec.base_decide_auto Spec.base_collage
  Spec.base_decide_simplify Spec.base_talg Spec.base_option_values.

(* ------------------------------------------------------------------ *)
(* The option second_prover.                                           *)
(* ------------------------------------------------------------------ *)

(* CQL's default for second_prover (CqlOptions.java:370). The value
   arrives already read (base_option_values); a caller with no value
   passes this one. *)
Definition dp_ty_default_prover : ov_prover := pn_auto.

(* The names of CQL's provers that have a decider here: CQL's auto, free,
   congruence, monoidal. *)
Inductive dp_ty_choice : Type :=
| dc_auto
| dc_free
| dc_congruence
| dc_monoidal.

Definition dp_ty_choice_of (p : ov_prover) : option dp_ty_choice :=
  match p with
  | pn_auto => Some dc_auto
  | pn_free => Some dc_free
  | pn_congruence => Some dc_congruence
  | pn_monoidal => Some dc_monoidal
  | pn_monoidal_fixed | pn_program | pn_completion | pn_fail
  | pn_e | pn_vampire | pn_egglog => None
  end.

(* CqlProver's test name.equals(ProverName.auto), used by the
   simplification step (should_simplify). *)
Definition dp_ty_choice_is_auto (ch : dp_ty_choice) : bool :=
  match ch with
  | dc_auto => true
  | _ => false
  end.

(* ------------------------------------------------------------------ *)
(* The theory dp_ty is built on.                                       *)
(* ------------------------------------------------------------------ *)

Section DpTy.

  Context {V Ty Sym Sk Att Obj : Type}.

  Local Abbreviation tgen := (talg_gen Sk Att).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation dcol :=
    (collage V Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Obj).
  Local Abbreviation dceq :=
    (col_eq V Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Obj).
  Local Abbreviation dbuilt :=
    (built V Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Obj).
  Local Abbreviation dtheory :=
    (kb_theory V Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Obj).

  (* One equation of the type algebra as a collage equation: empty
     context (TAlg.toCollage: new Eq<>(null, x.first, x.second); the Eq
     constructor turns null into the empty map). A type-algebra term is
     already a collage term with no foreign keys, attributes or instance
     generators and with the type algebra's generators as nulls. *)
  Definition dp_ty_talg_eq (e : ttm * ttm) : dceq :=
    Build_col_eq [] (fst e) (snd e).

  (* TAlg.toCollage(ts, true), on typeside T and type algebra A:
       tys, syms   the typeside's            (ts.tys, ts.syms)
       entities, attributes, foreign keys, generators: none
       sks         the type algebra's generators with their types
       eqs         the typeside's equations (ts.collage().eqs()), then
                   the type algebra's (Iterators.concat, in that order). *)
  Definition dp_ty_collage (T : typeside V Ty Sym Obj)
      (A : talg V Ty Sym Sk Att Obj) : dcol :=
    Build_collage (ts_sig T) [] [] [] [] (talg_sks A)
      (map ts_eq_to_col (ts_eqs T) ++ map dp_ty_talg_eq (talg_eqs A)).

  (* ---------------------------------------------------------------- *)
  (* Building dp_ty.                                                   *)
  (* ---------------------------------------------------------------- *)

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation ee := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tg_dec := (talg_gen_eq_dec Att_eq_dec Sk_eq_dec).

  (* The decider each name gives, on the (simplified) theory. *)
  Definition dp_ty_chosen (ch : dp_ty_choice)
      : decider V Ty Empty_set Sym Empty_set Empty_set Empty_set tgen Obj
                dtheory :=
    match ch with
    | dc_auto =>
        auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec ee ee ee tg_dec
                     Obj_eq_dec ee
    | dc_free =>
        free_decider V_eq_dec Ty_eq_dec Sym_eq_dec ee ee ee tg_dec
                     Obj_eq_dec
    | dc_congruence =>
        cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec ee ee ee tg_dec
                     Obj_eq_dec ee
    | dc_monoidal =>
        monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec ee ee ee tg_dec
                         Obj_eq_dec ee
    end.

  (* The result of building dp_ty:
       dpt_built b          the name has a decider here; b is CQL's
                            outcome: built, or refused with a reason
       dpt_not_in_slice p   the name p has no decider in the first slice;
                            this says nothing about what CQL would do *)
  Inductive dp_ty_result : Type :=
  | dpt_built (b : dbuilt)
  | dpt_not_in_slice (p : ov_prover).

  (* dp_ty for the CQL prover name p (the value of second_prover), the
     option prover_simplify_max of the instance (simplify_max), a step
     limit, typeside T and type algebra A. CQL: CqlProver.createInstance
     (lll, talg().toCollage(typeSide, true), Schema.terminal(typeSide)),
     with lll's CQL prover = p. *)
  Definition dp_ty (p : ov_prover) (simplify_max : Z) (fuel : nat)
      (T : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj)
      : dp_ty_result :=
    match dp_ty_choice_of p with
    | None => dpt_not_in_slice p
    | Some ch =>
        dpt_built
          (build_simplified V_eq_dec Ty_eq_dec Sym_eq_dec ee ee ee tg_dec
             Obj_eq_dec ee (dp_ty_chosen ch) fuel (dp_ty_choice_is_auto ch)
             simplify_max (dp_ty_collage T A))
    end.

End DpTy.

(* Our message when the name has no decider here. Not CQL's. *)
Definition dp_ty_not_in_slice_msg (p : ov_prover) : string :=
  ("second_prover = " ++ ov_prover_text p ++
   ": this prover is not in the first slice of this engine")%string.

Arguments dp_ty_result V Ty Sym Sk Att Obj : clear implicits.
Arguments dpt_built {V Ty Sym Sk Att Obj} b.
Arguments dpt_not_in_slice {V Ty Sym Sk Att Obj} p.
Arguments dp_ty_talg_eq {V Ty Sym Sk Att Obj} e.
Arguments dp_ty_collage {V Ty Sym Sk Att Obj} T A.
Arguments dp_ty_chosen {V Ty Sym Sk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec ch _ _.
Arguments dp_ty {V Ty Sym Sk Att Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
  p simplify_max fuel T A.

(* For a caller that needs a decider in every case: a name with no
   decider here becomes a refusal with our own message. *)
Definition dp_ty_as_built {V Ty Sym Sk Att Obj : Type}
    (r : dp_ty_result V Ty Sym Sk Att Obj)
    : built V Ty Empty_set Sym Empty_set Empty_set Empty_set
            (talg_gen Sk Att) Obj :=
  match r with
  | dpt_built b => b
  | dpt_not_in_slice p => built_refused (dr_cannot (dp_ty_not_in_slice_msg p))
  end.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_dp_ty.v.                     *)
(* ------------------------------------------------------------------ *)

(* The theory: the typeside's types and symbols, the type algebra's
   generators, no entity side, and the equations in CQL's order: the
   typeside's (with their contexts), then the type algebra's (with
   empty contexts). *)
Definition dp_ty_collage_spec : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (T : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj),
    col_sig (dp_ty_collage T A) = ts_sig T /\
    col_ens (dp_ty_collage T A) = [] /\
    col_atts (dp_ty_collage T A) = [] /\
    col_fks (dp_ty_collage T A) = [] /\
    col_gens (dp_ty_collage T A) = [] /\
    col_sks (dp_ty_collage T A) = talg_sks A /\
    col_eqs (dp_ty_collage T A) =
      map ts_eq_to_col (ts_eqs T) ++
      map (fun e => Build_col_eq [] (fst e) (snd e)) (talg_eqs A).

(* Which decider is built: for a name with a decider here, the collage
   is simplified as for any CQL prover (simplification skipped exactly
   as should_simplify says, with `auto` told apart) and the decider the
   name gives is built from the simplified theory with the same step
   limit. *)
Definition dp_ty_builds_named : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p : ov_prover) (ch : dp_ty_choice) (simplify_max : Z) (fuel : nat)
         (T : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj),
    dp_ty_choice_of p = Some ch ->
    dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
          p simplify_max fuel T A
    = dpt_built
        (build_simplified V_eq_dec Ty_eq_dec Sym_eq_dec
           Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
           Spec.base_talg.empty_set_eq_dec
           (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
           Spec.base_talg.empty_set_eq_dec
           (dp_ty_chosen V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
                         Obj_eq_dec ch)
           fuel (dp_ty_choice_is_auto ch) simplify_max (dp_ty_collage T A)).

(* Exactly the names auto, free, congruence, monoidal have a decider
   here; every other name gives dpt_not_in_slice with that name. *)
Definition dp_ty_not_in_slice_iff : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (p q : ov_prover) (simplify_max : Z) (fuel : nat)
         (T : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj),
    dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
          p simplify_max fuel T A = dpt_not_in_slice q
    <-> q = p /\ p <> pn_auto /\ p <> pn_free /\ p <> pn_congruence
        /\ p <> pn_monoidal.

(* CQL's refusal ("Cannot automatically chose ..."): with second_prover =
   auto, building dp_ty refuses with CQL's message exactly when the
   simplification step succeeds and our `auto` (no `program` case)
   finds no decider for the simplified theory. Where CQL's auto would
   pick `program`, ours refuses and CQL does not. *)
Definition dp_ty_auto_refuses_iff : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (simplify_max : Z) (fuel : nat)
         (T : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj),
    dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
          pn_auto simplify_max fuel T A
    = dpt_built (built_refused (dr_cannot auto_refusal_msg))
    <-> exists o,
          simplify_for_prover V_eq_dec Ty_eq_dec Sym_eq_dec
            Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
            Spec.base_talg.empty_set_eq_dec
            (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec
            Spec.base_talg.empty_set_eq_dec
            true simplify_max (dp_ty_collage T A) = simp_ok o
          /\ auto_choose (col_to_kb (so_collage o)) = None.

(* A type algebra and typeside with no equations at all: with
   second_prover = auto, dp_ty is built (the free decider; CqlProver's
   shortcut for no equations), whatever the step limit. *)
Definition dp_ty_auto_no_eqs_builds : Prop :=
  forall (V Ty Sym Sk Att Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (simplify_max : Z) (fuel : nat)
         (T : typeside V Ty Sym Obj) (A : talg V Ty Sym Sk Att Obj),
    ts_eqs T = [] -> talg_eqs A = [] ->
    exists q,
      dp_ty V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
            pn_auto simplify_max fuel T A = dpt_built (built_ok q).
