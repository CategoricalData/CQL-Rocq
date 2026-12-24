(* Piece prov-eq-cong-declared: the congruence of prov-eq-transform-cong
   with external values declared.

   A transform h from D = tf_src h to I = tf_dst h over one schema, valid
   when judged in I with the list jsI of external values declared
   (pi_inst.v's pi_dec_collage I jsI), sends every equation provable in D
   with a list jsD declared (pi_inst.v's pi_declare on D's collage) to an
   equation provable in I with jsI declared, whenever every entry of jsD
   is an entry of jsI. And two such transforms whose images of every
   generator and labelled null are provably equal (in I with jsI
   declared) send each term of D (sorted in D with jsD declared) to
   provably equal terms.

   jsD = [] is D's own collage theory up to col_eqs C ++ [] (app_nil_r);
   jsI = [] is I's (pi_dec_collage I [] = inst_collage I, likewise). All judgments are in the
   empty context, as in prov_eq_transform_cong.v.

   Stated here:
     pcd_th_src     the theory of D's collage with js declared
                    (pi_declare). Computes.
     pcd_th_dst     the theory of I's collage with js declared
                    (pi_dec_collage). Computes.
     pcd_sort       the sort of a term in a theory, empty context.
                    Computes.
     pcd_eq         provable equality in a theory, empty context.
     prov_eq_cong_declared   (1) the congruence.
     prov_eq_same_declared   (2) the agreement form.
   Not here: that pi_dec_collage I js is the collage of a presentation;
   the class test on the declared values (pi_declare does not read it);
   moving a judgment from one declared list to a larger one (the row
   declare-monotone).
   Definitions and named propositions only; no proofs.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_instance
  Spec.base_collage Spec.base_decide_free Spec.base_decide_sound
  Spec.base_transform Spec.base_saturate_correct Spec.pi_inst
  Spec.pi_universal Spec.prov_eq_transform_cong.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The two theories.                                                   *)
(* ------------------------------------------------------------------ *)

(* The source side: the theory of P's collage with the external values
   js declared, pi_declare (inst_collage P) js. Computes. *)
Definition pcd_th_src {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_saturate_correct.col_theory
    (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage P) js).

(* The target side: the theory of pi_dec_collage P js, the collage
   pi_inst.v builds I's decider on. Computes. *)
Definition pcd_th_dst {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage P js).

(* The sort of u in the theory th, empty context. Computes. *)
Definition pcd_sort {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
    : option (Ty + En) :=
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th [] u.

(* u = v is provable in the theory th, empty context. *)
Definition pcd_eq {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
    (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th [] u v.

(* ------------------------------------------------------------------ *)
(* (1) The congruence. h a transform from D to I over one schema,      *)
(* valid when judged in I with jsI declared (pi_universal.v's          *)
(* pu_tf_valid: images of the right sort, D's equations carried to     *)
(* provably equal terms); every entry of jsD an entry of jsI; t and t' *)
(* provably equal in D with jsD declared. Then applying h to t and to  *)
(* t' succeeds, and the results are provably equal in I with jsI       *)
(* declared.                                                           *)
(* ------------------------------------------------------------------ *)

Definition prov_eq_cong_declared : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (jsD jsI : list (Obj * Ty)),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h) ->
    Spec.pi_universal.pu_tf_valid Gen1_eq_dec Sk1_eq_dec
      (pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h) jsI))
      (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h) jsI))
      (Spec.base_transform.tf_src h) (Spec.base_transform.tf_dst h) h ->
    incl jsD jsI ->
    forall t t' : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj,
      pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
        (pcd_th_src (Spec.base_transform.tf_src h) jsD) t t' ->
      Spec.prov_eq_transform_cong.ptc_images Gen1_eq_dec Sk1_eq_dec
        (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
           (pcd_th_dst (Spec.base_transform.tf_dst h) jsI))
        h h t t'.

(* ------------------------------------------------------------------ *)
(* (2) The agreement form. h1 and h2 transforms from D to I over one   *)
(* schema, both valid judged in I with jsI declared, with provably     *)
(* equal images (in I with jsI declared) of every generator and        *)
(* labelled null of D (pi_universal.v's pu_tf_same); every entry of    *)
(* jsD an entry of jsI; t a term of D (it has a sort in D's theory     *)
(* with jsD declared). Then applying h1 and h2 to t succeeds, and the  *)
(* results are provably equal in I with jsI declared.                  *)
(* ------------------------------------------------------------------ *)

Definition prov_eq_same_declared : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (h1 h2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (jsD jsI : list (Obj * Ty)),
    Spec.base_transform.tf_src h1 = Spec.base_transform.tf_src h2 ->
    Spec.base_transform.tf_dst h1 = Spec.base_transform.tf_dst h2 ->
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src h1)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h1) ->
    Spec.pi_universal.pu_tf_valid Gen1_eq_dec Sk1_eq_dec
      (pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h1) jsI))
      (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h1) jsI))
      (Spec.base_transform.tf_src h1) (Spec.base_transform.tf_dst h1) h1 ->
    Spec.pi_universal.pu_tf_valid Gen1_eq_dec Sk1_eq_dec
      (pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h1) jsI))
      (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h1) jsI))
      (Spec.base_transform.tf_src h1) (Spec.base_transform.tf_dst h1) h2 ->
    Spec.pi_universal.pu_tf_same Gen1_eq_dec Sk1_eq_dec
      (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
         (pcd_th_dst (Spec.base_transform.tf_dst h1) jsI))
      (Spec.base_transform.tf_src h1) h1 h2 ->
    incl jsD jsI ->
    forall (t : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj) (s : Ty + En),
      pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
        (pcd_th_src (Spec.base_transform.tf_src h1) jsD) t = Some s ->
      Spec.prov_eq_transform_cong.ptc_images Gen1_eq_dec Sk1_eq_dec
        (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
           (pcd_th_dst (Spec.base_transform.tf_dst h1) jsI))
        h1 h2 t t.
