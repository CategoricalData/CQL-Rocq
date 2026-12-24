(* Piece check-sort-to-sort-of (bridge).
   The converse of sort_with_check_agree.v's sort_with_check_agree.
   Two computations give a term of an instance its sort:
     - tfc_dst_type of base_transform_check.v: the sort the transform
       check computes for a term of the target instance
       (base_term_type.v's term_type with two empty contexts; CQL:
       dst().type, Term.type);
     - sort_of of base_decide_sound.v (base_decide_cong.v's kb_sort;
       CQL: KBExp.type) in pi_universal.v's pu_th_with theory: the
       theory of the instance's collage with a list js of external
       values declared and every accepted external value of a list us
       of terms declared.
   The statements say:
     check_sort_to_sort_of
        if the check gives a term u of the target instance of T a sort,
        then for every js and every list us holding u, sort_of in the
        empty context of pu_th_with (tf_dst T) js us gives u that same
        sort (sws_sort turning the one encoding into the other);
     check_sort_to_sort_with
        the case us = [u]: pu_sort_with (tf_dst T) js u gives that
        sort. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_instance
  Spec.base_transform Spec.base_transform_check Spec.base_decide_sound
  Spec.pi_universal Spec.sort_with_check_agree.

(* ------------------------------------------------------------------ *)
(* The statements (to be proved in Proofs/check_sort_to_sort_of.v) *)
(* ------------------------------------------------------------------ *)

(* A sort the check computes for a term u of the target instance of T
   is the sort sort_of gives u, in the empty context, in the theory of
   the target's collage with js and the accepted external values of the
   terms us declared, for any us that holds u. The sort is written
   Ty + En on the theory side and sort Ty En on the check side; s is
   the former and sws_sort s the latter. *)
Definition check_sort_to_sort_of : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (T : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (js : list (Obj * Ty))
         (us : list (Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj))
         (u : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (s : Ty + En),
    (* u is one of the terms whose accepted values are declared *)
    In u us ->
    (* the check gives u the sort s *)
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
      Sk2_eq_dec T u
    = Spec.base_term_type.type_ok (Spec.sort_with_check_agree.sws_sort s) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
      (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec
         (Spec.base_transform.tf_dst T) js us)
      [] u
    = Some s.

(* The case us = [u]: a sort the check computes for u is the sort
   pu_sort_with gives u. The converse of sort_with_check_agree. *)
Definition check_sort_to_sort_with : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (T : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (js : list (Obj * Ty))
         (u : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (s : Ty + En),
    Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
      Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
      Sk2_eq_dec T u
    = Spec.base_term_type.type_ok (Spec.sort_with_check_agree.sws_sort s) ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec (Spec.base_transform.tf_dst T) js u
    = Some s.
