(* Piece ent-conserv-lits: an entity-sorted equation provable in an
   instance's collage with external values declared is provable in the
   plain collage (entity conservativity of declared literals).

   The plain collage is inst_collage P, for an instance presentation P.
   "Declared" is each of the three ways the pieces declare
   external values on it, one proposition each:
     - ent_conserv_lits_with_vals    sigma_types_iff.v's
                                     with_vals (inst_collage P) l,
                                     any context c;
     - ent_conserv_lits_dec_collage  pi_inst.v's pi_dec_collage P js,
                                     any context c;
     - ent_conserv_lits_th_with      pi_universal.v's
                                     pu_th_with... P js ts, against
                                     col_theory (inst_collage P), in the
                                     empty context.

   "Entity-sorted": the left-hand side t has the sort inr en (an
   entity) in the larger, declared theory, in the same context as the
   equation. The right-hand side then has that sort too
   (base_decide_sound.v's provable_well_sorted).

   No condition on the declared values: any list, accepted by the class
   test or not, of an inhabited type or not. Type-sorted equations are
   not covered.

   The conclusion is in the same context and uses the same terms; only
   the theory changes.

   Named propositions only, no proofs (they go in
   Proofs/ent_conserv_lits.v).
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_sound Spec.base_collage
  Spec.base_saturate_correct Spec.base_instance
  Spec.sigma_types_iff Spec.pi_inst Spec.pi_universal.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* with_vals: the values of l declared on the instance's collage.      *)
(* ------------------------------------------------------------------ *)

(* If t has an entity sort en in context c over the theory of
   with_vals (inst_collage P) l, and t = t' is provable in c there,
   then t = t' is provable in c over the theory of inst_collage P. *)
Definition ent_conserv_lits_with_vals : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (l : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t t' : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (en : En),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb
         (Spec.sigma_types_iff.with_vals
            (Spec.base_collage.inst_collage P) l))
      c t = Some (@inr Ty En en) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb
         (Spec.sigma_types_iff.with_vals
            (Spec.base_collage.inst_collage P) l))
      c t t' ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P))
      c t t'.

(* ------------------------------------------------------------------ *)
(* pi_dec_collage: the collage Pi's decider is built on.               *)
(* ------------------------------------------------------------------ *)

(* If t has an entity sort en in context c over the theory of
   pi_dec_collage P js, and t = t' is provable in c there, then
   t = t' is provable in c over the theory of inst_collage P. *)
Definition ent_conserv_lits_dec_collage : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t t' : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (en : En),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb (Spec.pi_inst.pi_dec_collage P js))
      c t = Some (@inr Ty En en) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb (Spec.pi_inst.pi_dec_collage P js))
      c t t' ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb (Spec.base_collage.inst_collage P))
      c t t'.

(* ------------------------------------------------------------------ *)
(* pu_th_with: the theory a judgment of Pi's universal property is     *)
(* read in.                                                            *)
(* ------------------------------------------------------------------ *)

(* For any java_tys, obj_test, js and judged terms ts: if t has an
   entity sort en in the empty context over pu_th_with... P js ts, and
   t = t' is provable in the empty context there, then t = t' is
   provable in the empty context over col_theory (inst_collage P)
   (base_saturate_correct.v's pres_provable P t t'). *)
Definition ent_conserv_lits_th_with : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
         (t t' : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (en : En),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js ts)
      [] t = Some (@inr Ty En en) ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js ts)
      [] t t' ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage P))
      [] t t'.
