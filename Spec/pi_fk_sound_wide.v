(* Piece pi-fk-sound-wide: Pi's foreign-key and attribute tables respect
   T's equations (evaluation soundness), with observation values judged
   by the wide reading of external values.

   The same fact as pi_fk_sound.v's pi_fk_sound, in the same setting
   (pi_universal.v's pu_setting_pi, NoDup on the entity lists of S and
   of T), with the same quantifiers and the same evaluator pfs_eval of
   pi_fk_sound.v. For every row (t, j) of Pi_M(I) and every equation
       forall (x: t). lhs = rhs
   of T, both sides evaluate at (t, j), x standing for the row, and give
     - the same row (t', j'), when both values are rows (a path
       equation), as in pi_fk_sound;
     - terms of I that are equal by sigma_pointwise.v's shared wide rule
       lit_provable, when both values are terms (an observation
       equation): provable in the theory of I's collage
       (col_theory (inst_collage IP)), in the empty context, with some
       finite list of external values added that I's schema accepts
       (lit_ok java_tys obj_test (inst_sch IP)).
   This replaces pi_fk_sound's pu_eqI (provable with pi_inst.v's
   declared values po_declared o) in the observation case only.

   This file defines one helper (pfsw_val_same, the wide "same value")
   and the statement. Everything else is imported and written with its
   full name.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_fk_sound Spec.sigma_pointwise
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_decide
  Spec.base_collage Spec.base_saturate_correct Spec.base_term_type
  Spec.pi_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Two values are the same in Pi_M(I), wide reading.                  *)
(* ------------------------------------------------------------------ *)

(* The same row; or terms of I provably equal, in the empty context, in
   the theory of I's collage with some finite list of external values
   added, each accepted by I's schema (sigma_pointwise.v's lit_provable
   with lit_ok on inst_sch IP). A row and a term are never the same.
   Differs from pi_universal.v's pu_val_same only in the term case. *)
Definition pfsw_val_same
    {V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (a b : Spec.pi_universal.pu_val En2 (term V Ty Sym Fk1 Att1 Gen Sk Obj))
    : Prop :=
  match a, b with
  | Spec.pi_universal.pv_row r, Spec.pi_universal.pv_row r' => r = r'
  | Spec.pi_universal.pv_tm u, Spec.pi_universal.pv_tm u' =>
      Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (Spec.base_saturate_correct.col_theory
           (Spec.base_collage.inst_collage IP))
        (Spec.sigma_pointwise.lit_ok java_tys obj_test
           (Spec.base_instance.inst_sch IP))
        [] u u'
  | _, _ => False
  end.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_fk_sound_wide.v). Statement only.       *)
(* ------------------------------------------------------------------ *)

(* In pi_universal.v's setting (S, T and M well formed over one
   typeside, M respecting S's equations, I a well-formed instance on
   M's source schema, the deciders dI and dY answering rightly, and
   Pi_M(I) finished with answer o), with no entity listed twice in S
   or in T: for every row (t, j) of Pi_M(I) and every equation
   forall (x: t). lhs = rhs  of T, both sides evaluate at (t, j) (x
   standing for the row) and give the same value in the wide reading:
   the same row for a path equation, terms of I equal by lit_provable
   for an observation equation. *)
Definition pi_fk_sound_wide : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
    Spec.base_schema.sch_eq_en e = t ->
    exists a b,
      Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
        (Spec.base_schema.sch_eq_var e) (t, j)
        (Spec.base_schema.sch_eq_lhs e) = Spec.pi_universal.pu_ok a
      /\ Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
           (Spec.base_schema.sch_eq_var e) (t, j)
           (Spec.base_schema.sch_eq_rhs e) = Spec.pi_universal.pu_ok b
      /\ pfsw_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           IP a b.
