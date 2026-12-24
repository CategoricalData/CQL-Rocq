(* Piece pi-functor: Pi respects identity and composition of transforms.
   For a mapping M from a schema S to a schema T, Pi along M on
   transforms (pi_trans of pi_trans.v) is a functor:
     - Pi_M of the identity transform on I is the identity on Pi_M(I);
     - Pi_M of the composite [t; u] is the composite of Pi_M(t) and
       Pi_M(u).
   Pi_M(I) is computed as tables (pi_inst.v): rows (t, j), with data
   values that are terms of I. Pi_M(h) is computed (pi_trans.v) as a map
   of rows pto_map and, for every row and attribute, h applied to the
   data value (pto_vals). So the laws are stated on those two parts:
     - identity: Pi_M(I) on both sides, every row goes to itself, every
       data value is kept;
     - composite: the row map of Pi_M([t; u]) is the row map of Pi_M(t)
       followed by that of Pi_M(u), and its data values are u applied
       to the data values of Pi_M(t).
   Pi_M(h) can stop (a step limit runs out, a decider does not decide,
   an image is missing); the laws are stated for the runs that finish.
   Rows of Pi_M(I2) are matched (pi_trans.v pt_find) by the decider of
   the target instance. The laws ask that this decider is consistent
   with some equivalence of terms (as provable equality is), and, for
   the composite, that u (a transform, hence a natural transformation)
   sends terms of the same row to terms of the same row and equal terms
   to equal terms.
   The identity law also asks that neither schema of M lists an entity
   twice (List.NoDup on sch_ens of the source and of the target). CQL
   holds a schema's entities as a set, so a name written twice is one
   entity; sch_ens is a list, and the Pi walks it as given, so
   a repeated entity there gives repeated generator or null names in
   Delta_M(y(t)), whose rows Pi_M(tf_id I) can no longer tell apart.
   The composite law does not ask it.
   Not here: Pi on instances (pi-inst) and on transforms (pi-trans);
   the identity and composite transforms (base-transform-id-comp); the
   adjunction (pi-universal).
   Sources: paper 7-migration.tex: Pi_F a
   functor, right adjoint to Delta_F; 6-instances.tex: transforms are
   natural transformations; Lean P7_3.piF, Statements.Pi: Instance S
   ⥤ Instance T (map_id, map_comp), X7_a.piE_map_I; CQL TransExpPi,
   IdentityTransform, ComposeTransform; ERRATA 4.34.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_transform_id_comp Spec.base_mapping Spec.base_term_type
  Spec.pi_inst Spec.pi_trans.
From CqlCoq Require Spec.base_schema.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Words for the laws. All of them compute.                            *)
(* ------------------------------------------------------------------ *)

(* Decidable equality of rows (t, j) of a Pi_M(I). *)
Definition pf_row_eq_dec {En2 : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    : forall r r' : En2 * nat, {r = r'} + {r <> r'}.
Proof. decide equality; first [apply Nat.eq_dec | apply En2_eq_dec]. Defined.

(* The row map m1 followed by the row map m2: each (r, r1) of m1, in
   m1's order, becomes (r, r2) where r2 is m2's row for r1 (its first
   entry). inr r1: m2 has no row for r1. *)
Fixpoint pf_map_comp {En2 : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (m1 m2 : list ((En2 * nat) * (En2 * nat)))
    : list ((En2 * nat) * (En2 * nat)) + (En2 * nat) :=
  match m1 with
  | [] => inl []
  | (r, r1) :: m1' =>
      match Spec.base_saturate.key_lookup (pf_row_eq_dec En2_eq_dec) r1 m2 with
      | None => inr r1
      | Some r2 =>
          match pf_map_comp En2_eq_dec m1' m2 with
          | inl l => inl ((r, r2) :: l)
          | inr e => inr e
          end
      end
  end.

(* u applied to every data value of vals (pto_vals of a Pi_M(t)), in
   order. inr m: the first generator or labelled null without an image
   under u (base_transform.v tf_apply). *)
Fixpoint pf_vals_after {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj En2 Att2 : Type}
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (vals : list ((En2 * nat)
                  * list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)))
    : list ((En2 * nat)
            * list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj))
      + Spec.base_transform.tf_missing Gen2 Sk2 :=
  match vals with
  | [] => inl []
  | (r, avs) :: vals' =>
      match (fix go (l : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj))
               : list (Att2 * Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj)
                 + Spec.base_transform.tf_missing Gen2 Sk2 :=
               match l with
               | [] => inl []
               | (a, v) :: l' =>
                   match Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u v with
                   | inr m => inr m
                   | inl w =>
                       match go l' with
                       | inl ws => inl ((a, w) :: ws)
                       | inr m => inr m
                       end
                   end
               end) avs with
      | inr m => inr m
      | inl avs' =>
          match pf_vals_after Gen2_eq_dec Sk2_eq_dec u vals' with
          | inl l => inl ((r, avs') :: l)
          | inr m => inr m
          end
      end
  end.

(* The built decider b agrees with the relation R on terms: R is an
   equivalence; when b answers "equal" (empty context, as pi_trans.v
   asks), R holds; when b answers "not equal", R does not hold. "Did
   not decide" says nothing. Provable equality from the instance's
   equations is such an R for a sound decider. *)
Definition pf_dec_fits {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (b : Spec.base_decide.built V Ty En Sym Fk Att Gen Sk Obj)
    (R : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj ->
         Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj -> Prop) : Prop :=
  (forall x, R x x)
  /\ (forall x y, R x y -> R y x)
  /\ (forall x y z, R x y -> R y z -> R x z)
  /\ (forall x y, Spec.base_decide.ask b [] x y = Spec.base_decide.d_equal -> R x y)
  /\ (forall x y, Spec.base_decide.ask b [] x y = Spec.base_decide.d_not_equal ->
                  ~ R x y).

(* u: J -> K sends terms in the same row of J's tables (IT2) to terms
   in the same row of K's tables (IT3) (rows found by base_talg.v
   talg_nf, as pi_trans.v finds them). *)
Definition pf_respects_rows {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
    (IT2 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj)
    (IT3 : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen3 Sk3 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    : Prop :=
  forall e1 e2 e1' e2' x,
    Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec IT2 e1 = Some x ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen2_eq_dec IT2 e2 = Some x ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u e1 = inl e1' ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u e2 = inl e2' ->
    Spec.base_talg.talg_nf Fk_eq_dec Gen3_eq_dec IT3 e1'
    = Spec.base_talg.talg_nf Fk_eq_dec Gen3_eq_dec IT3 e2'.

(* u sends R2-equal terms to R3-equal terms. *)
Definition pf_respects_eq {V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (R2 : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj ->
          Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop)
    (R3 : Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj ->
          Spec.base_term.term V Ty Sym Fk Att Gen3 Sk3 Obj -> Prop) : Prop :=
  forall x y x' y',
    R2 x y ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u x = inl x' ->
    Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u y = inl y' ->
    R3 x' y'.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_functor.v). Statements only.            *)
(* ------------------------------------------------------------------ *)

(* Pi_M of the identity transform on I is the identity on Pi_M(I):
   whenever Pi_M(tf_id I) is computed, with the one decider dI of I on
   both sides, neither schema of M lists an entity twice, and that
   decider (as built for Pi_M(I)) fits some equivalence R, the source and target are the same Pi_M(I), every row
   goes to itself, and every data value is kept. *)
Definition pi_functor_id : Prop :=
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Gen Sk Obj)
         (R : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj ->
              Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop),
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dI dI dY fuel size M (Spec.base_transform_id_comp.tf_id I)
    = Spec.pi_trans.ptr_ok o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    pf_dec_fits
      (dI fuel (Spec.pi_inst.pi_dec_collage I
                  (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst o)))) R ->
    Spec.pi_trans.pto_src o = Spec.pi_trans.pto_dst o
    /\ Spec.pi_trans.pto_map o
       = map (fun p => (fst p, fst p)) (Spec.pi_trans.pto_map o)
    /\ Spec.pi_trans.pto_vals o
       = Spec.pi_inst.po_atts (Spec.pi_trans.pto_src o).

(* Pi_M of the composite [t; u] (base_transform_id_comp.v tf_comp) is
   Pi_M(t) followed by Pi_M(u): whenever the composite c and the three
   Pi's are computed, each instance with its one decider (dI1 for t's
   source, dI2 for t's target = u's source, dI3 for u's target), the
   same dY, fuel and size throughout; and the deciders of J and K (as
   built for Pi_M(J), Pi_M(K)) fit equivalences R2, R3 that u respects,
   u also respecting the rows of J's and K's tables; then Pi_M(c) has
   Pi_M(t)'s source and Pi_M(u)'s target, its row map is Pi_M(t)'s
   followed by Pi_M(u)'s, and its data values are u applied to those of
   Pi_M(t). *)
Definition pi_functor_comp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls
            : Type)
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
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Pres2_eq_dec :
            forall I J : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj,
              {I = J} + {I <> J})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (dI3 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj)
         (ot : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Gen2 Sk2 Obj)
         (ou : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Gen3 Sk3 Obj)
         (oc : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Gen3 Sk3 Obj)
         (IT2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (IT3 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj)
         (R2 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj ->
               Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj -> Prop)
         (R3 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj ->
               Spec.base_term.term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj -> Prop),
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M t = Spec.pi_trans.ptr_ok ot ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI2 dI3 dY fuel size M u = Spec.pi_trans.ptr_ok ou ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI1 dI3 dY fuel size M c = Spec.pi_trans.ptr_ok oc ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
      dI2 fuel (Spec.base_transform.tf_dst t) = Spec.base_saturate.run_ok IT2 ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen3_eq_dec
      dI3 fuel (Spec.base_transform.tf_dst u) = Spec.base_saturate.run_ok IT3 ->
    pf_respects_rows Fk1_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec IT2 IT3 u ->
    pf_dec_fits
      (dI2 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst t)
                   (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst ot)))) R2 ->
    pf_dec_fits
      (dI3 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst u)
                   (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst ou)))) R3 ->
    pf_respects_eq Gen2_eq_dec Sk2_eq_dec u R2 R3 ->
    Spec.pi_trans.pto_src oc = Spec.pi_trans.pto_src ot
    /\ Spec.pi_trans.pto_dst oc = Spec.pi_trans.pto_dst ou
    /\ pf_map_comp En2_eq_dec (Spec.pi_trans.pto_map ot) (Spec.pi_trans.pto_map ou)
       = inl (Spec.pi_trans.pto_map oc)
    /\ pf_vals_after Gen2_eq_dec Sk2_eq_dec u (Spec.pi_trans.pto_vals ot)
       = inl (Spec.pi_trans.pto_vals oc).
