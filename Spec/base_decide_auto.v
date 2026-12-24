(* Piece base-decide-auto: choosing the decider automatically, in the common form of a decider
   (Spec.base_decide).
   The equations are tested in CQL's order: no equations, the free
   decider; every equation without variables, the congruence decider;
   every equation accepted by the monoidal decider's own test on
   equations (mn_theory_monoidal), the monoidal decider. Otherwise the
   choice refuses, with the first sentence of CQL's message. CQL's
   fourth case, the program decider, is not tried (left out of the
   first slice), so where CQL would pick it, this choice refuses.
   The chosen decider is then built from the same theory with the same
   step limit; its own refusals, if any, are passed on unchanged.
   Not here: reading CQL's prover option by name, the simplifier
   (CollageSimplifier), the program and completion deciders, the
   KBtoDP wrapper beyond base_decide's same_term_first, the triviality
   check.
   Sources: CQL `CqlProver.java` constructor and `auto`,
   `Collage.isGround`, `MonoidalFreeDP.ok`, `CqlHelp.java`,
   `CqlProverTest.java`; the specs base_decide, base_decide_free,
   base_decide_cong, base_decide_monoidal, base_decide_sound.*)

From Stdlib Require Import List Bool String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Spec.base_decide_sound.
From CqlCoq Require Import Spec.base_decide_monoidal.

(* CQL's message when `auto` finds no decider (CqlProver.java:94), its
   first sentence only. CQL goes on with a list of possible solutions
   and the printed collage; those are left out here. The spelling
   "chose" is CQL's. *)
Definition auto_refusal_msg : string :=
  "Cannot automatically chose prover: theory is not free, ground, monoidal, or program."%string.

(* The deciders `auto` can choose in the first slice (CQL's ProverName
   values free, congruence, monoidal). *)
Inductive auto_choice : Type :=
| ac_free
| ac_congruence
| ac_monoidal.

Section AutoDecider.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).

  (* CQL's `auto` (CqlProver.java:226-242), without its program case:
       no equations                  -> free        (col.eqs().isEmpty())
       every equation has no
       variables                     -> congruence  (col.isGround())
       the monoidal decider's test
       on equations accepts          -> monoidal    (in place of
                                                     MonoidalFreeDP.ok)
       otherwise                     -> None, a refusal.
     It reads only the equations, and needs no equality test. *)
  Definition auto_choose (th : theory) : option auto_choice :=
    match kb_eqs th with
    | [] => Some ac_free
    | _ :: _ =>
        if cong_ground th then Some ac_congruence
        else if mn_theory_monoidal th then Some ac_monoidal
        else None
    end.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  (* The decider each choice names. *)
  Definition auto_chosen_decider (ch : auto_choice)
      : decider V Ty En Sym Fk Att Gen Sk Obj theory :=
    match ch with
    | ac_free =>
        free_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec
    | ac_congruence =>
        cong_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                     Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    | ac_monoidal =>
        monoidal_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    end.

  (* The decider `auto`: choose, then build the chosen decider from the
     same theory with the same step limit (CqlProver.java:89-99, then
     the switch at:101-173). No decider chosen: refuse with CQL's
     message, as a "cannot" reason. *)
  Definition auto_decider : decider V Ty En Sym Fk Att Gen Sk Obj theory :=
    fun fuel th =>
      match auto_choose th with
      | Some ch => auto_chosen_decider ch fuel th
      | None => built_refused (dr_cannot auto_refusal_msg)
      end.

End AutoDecider.

Arguments auto_choose {V Ty En Sym Fk Att Gen Sk Obj} th.
Arguments auto_chosen_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec ch _ _.
Arguments auto_decider {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec _ th.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_decide_auto.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* The order of the tests: the choice is free exactly when there are no
   equations; congruence exactly when there are equations and none has
   variables; monoidal exactly when some equation has variables and the
   monoidal decider's test on equations accepts; no choice otherwise. *)
Definition auto_choose_spec : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (auto_choose th = Some ac_free <-> kb_eqs th = []) /\
    (auto_choose th = Some ac_congruence <->
       kb_eqs th <> [] /\ cong_ground th = true) /\
    (auto_choose th = Some ac_monoidal <->
       cong_ground th = false /\ mn_theory_monoidal th = true) /\
    (auto_choose th = None <->
       cong_ground th = false /\ mn_theory_monoidal th = false).

(* Building `auto` is building the chosen decider, with the same step
   limit and theory; with no choice, it refuses with CQL's message. *)
Definition auto_decider_builds_chosen : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (forall ch : auto_choice,
       auto_choose th = Some ch ->
       auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
       = auto_chosen_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                             Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                             En_eq_dec ch fuel th) /\
    (auto_choose th = None ->
       auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
       = built_refused (dr_cannot auto_refusal_msg)).

(* Building `auto` refuses exactly when the theory has an equation and
   is not well-sorted, or has an equation with variables and the
   monoidal decider's test on equations does not accept it, whatever
   the step limit. (A theory with no equations is never refused: the
   free decider builds on any such theory.) *)
Definition auto_refuses_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj),
    (exists why,
       auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                    Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec fuel th
       = built_refused why)
    <-> ((kb_eqs th <> [] /\
          cong_theory_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                         Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th = false)
         \/ (cong_ground th = false /\ mn_theory_monoidal th = false)).

(* The answers of `auto` are right (base_decide_sound's decider_right):
   "equal" only when the terms are provable equal from the theory's
   equations, "not equal" only when they are not. *)
Definition auto_decider_right : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y}),
    decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                  (auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                                En_eq_dec).
