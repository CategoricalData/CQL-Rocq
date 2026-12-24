(* Piece pi-decider-to-eqI: a d_equal answer of the decider pi_inst
   builds for I gives provable equality in I, read as pi-universal
   reads it.

   pi_inst.v builds I's decider as dI fuel (pi_dec_collage IP js) (I's
   collage with the external values js declared) and records js as
   po_declared of its answer. When that decider is asked, with the
   empty context, about two terms w, v of I, and the question is one
   the provability relation is about in the decider's own theory
   (question_ok: both terms have one sort there), then a d_equal answer
   means w and v are provably equal in I in the sense of
   pi_universal.v's pu_eq_with (and pu_eqI, at js = po_declared o).

   The terms w and v are any terms of I's collage; where they come
   from (images under transforms, listed values) is the caller's
   concern, as is showing that they pass question_ok.

   Stated here:
     pde_dec_theory          the theory of the collage I's decider is
                             built on, pi_dec_collage IP js. Computes.
     pi_decider_to_eq_with   (a) any decider answering rightly
                             (pu_decider_right), any step limit, any
                             list js: d_equal gives pu_eq_with IP js.
     pi_decider_to_eqI       (b) the same with js = po_declared o, as
                             pi_inst and its consumers write the
                             decider: d_equal gives pu_eqI IP o.
   Not here: that the terms pass question_ok (rows pi-values-sorted,
   pi-apply-all-sorted); anything about d_not_equal; contexts other
   than the empty one.
   Definitions and named propositions only; no proofs.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_sound Spec.base_collage
  Spec.base_saturate_correct Spec.base_instance Spec.pi_inst
  Spec.pi_universal.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* The theory of the collage I's decider is built on: I's collage with
   the external values js declared (pi_inst.v's pi_dec_collage).
   Computes. *)
Definition pde_dec_theory {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP js).

(* (a) A decider d that answers rightly (pu_decider_right), built with
   any step limit on I's collage with any list js declared, answers
   d_equal to the question w = v in the empty context; the question is
   one the relation is about in the decider's theory (question_ok).
   Then w and v are provably equal in I with js declared, as
   pi_universal.v reads it (pu_eq_with). *)
Definition pi_decider_to_eq_with : Prop :=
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
         (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
                (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat)
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (w v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec d ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (pde_dec_theory IP js) [] w v ->
    Spec.base_decide.ask (d fuel (Spec.pi_inst.pi_dec_collage IP js)) [] w v
      = Spec.base_decide.d_equal ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec IP js w v.

(* (b) The decider as pi_inst builds it and its consumers write it,
   dI fuel (pi_dec_collage IP (po_declared o)): a d_equal answer to
   w = v (empty context), on a question that passes question_ok in that
   decider's theory, gives pu_eqI IP o w v. *)
Definition pi_decider_to_eqI : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (fuel : nat)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (w v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI ->
    Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (pde_dec_theory IP (Spec.pi_inst.po_declared o)) [] w v ->
    Spec.base_decide.ask
      (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      [] w v
      = Spec.base_decide.d_equal ->
    Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec IP o w v.
