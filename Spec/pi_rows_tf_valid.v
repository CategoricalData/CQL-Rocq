(* Piece pi-rows-tf-valid: every row of a finished Pi run is a valid
   transform into I, judged as pi-universal judges transforms into I.

   pi_inst.v computes Pi_M(I) as tables; a row alpha of the part P of
   an entity t of T is a transform
       pe_tf alpha: Delta_M(y(t)) -> I,
   with source the presentation dlo_pres (pp_delta P). Stated here: in
   pi_universal.v's setting (pu_setting_pi, which includes that the
   run finished with answer o and that I's decider dI answers rightly),
   pe_tf alpha is valid in the sense of pi_universal.v's pu_tf_valid,
   with the sort and provable equality of I that pu_flat_valid_tf uses:
   pu_sortI IP o and pu_eqI IP o, both read in I's collage with the
   external values the run declared (po_declared o) and the accepted
   external values of the judged terms declared. That is:
     - its source is dlo_pres (pp_delta P) and its target is IP;
     - every generator of Delta_M(y(t)), of entity en, has an image
       whose sort in I is en;
     - every labelled null of Delta_M(y(t)), of type ty, has an image
       whose sort in I is ty;
     - every equation of Delta_M(y(t)) carries over to two terms
       provably equal in I.

   The source's equality tests are the ones pi_inst.v reads the row's
   images with (pi_row_eq_dec, pi_ygen_eq_dec); they are
   pu_flat_valid_tf's pu_row_eq_dec and pu_yJ_eq_dec at SkJ = Empty_set.

   Statement only; no proof.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_decide Spec.base_collage Spec.base_term_type
  Spec.base_mapping Spec.base_instance Spec.base_transform
  Spec.delta_inst Spec.pi_inst Spec.pi_universal.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_rows_tf_valid.v). Statement only.       *)
(* ------------------------------------------------------------------ *)

(* In pi_universal.v's setting (S, T and M well formed over one
   typeside, M respecting S's equations, I a well-formed instance on
   M's source schema, the deciders dI and dY answering rightly, and
   Pi_M(I) finished with answer o): for every part P of the answer and
   every row alpha of P, alpha's transform is valid from
   Delta_M(y(t)) = dlo_pres (pp_delta P) to I, with sorts pu_sortI IP o
   and provable equality pu_eqI IP o. *)
Definition pi_rows_tf_valid : Prop :=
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
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    In P (Spec.pi_inst.po_parts o) ->
    In alpha (Spec.pi_inst.pp_elems P) ->
    Spec.pi_universal.pu_tf_valid
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP o)
      (Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP o)
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))
      IP
      (Spec.pi_inst.pe_tf alpha).
