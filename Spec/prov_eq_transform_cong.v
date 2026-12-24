(* Piece prov-eq-transform-cong: a transform D -> I that respects D's
   equations up to provable equality in I sends every equation provable
   in D to one provable in I (congruence).
   A bridge fact with no paper item, Lean lemma or CQL method of its own
   for instance transforms. Its sources are the specs it is stated
   over and the general form for presentations: paper def:APr and
   def:presented_algebra (a morphism sends each equation to a provable
   one), Lean `Provable.elimK` (generators are constants; replacing them
   by terms keeps provability, given the source axioms go to provable
   equations), and CQL Transform.validate / Transform.repr (CQL checks
   only the source's own equations and relies on this fact).

   "Provable in D" and "provable in I" are base-saturate-correct's
   pres_provable: base-decide-sound's `provable` on the theory of the
   instance's whole collage (typeside, schema, instance equations), in
   the empty context. Applying the transform is base-transform's
   tf_apply.

   Stated here:
     ptc_dst_sort       the sort of a term of the target instance
                        (empty context, the target collage's theory).
     ptc_valid          h is a transform whose images have the right
                        sorts in the target and whose source equations
                        carry over to provable equations of the target.
     ptc_same           h1 and h2 send every source generator and
                        labelled null to provably equal terms.
     ptc_images         tf_apply of h1 on t and of h2 on t' both succeed
                        and the results are related by R.
     prov_eq_transform_cong   (1) D-provable t = t' gives I-provable
                              h(t) = h(t').
     prov_eq_transform_same   (2) two such transforms with provably
                              equal images send each term of D to
                              provably equal terms.
   Not here: provable equality read with external values declared
   (pi-universal's pu_eq_with; moving between such theories is the row
   declare-conservative), lemmas relating tf_apply to tm_subst (proof
   business), CQL's decider-based check (base-transform-check).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_collage Spec.base_decide_sound
  Spec.base_transform Spec.base_transform_check Spec.base_saturate_correct.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The sort of a target term: its sort against the symbol table of the *)
(* target instance's collage theory, in the empty context. The same    *)
(* table and context pres_provable reads. Computes.                    *)
(* ------------------------------------------------------------------ *)

Definition ptc_dst_sort {V Ty En Sym Fk Att Gen2 Sk2 Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
    (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
    (u : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj) : option (Ty + En) :=
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)) [] u.

(* ------------------------------------------------------------------ *)
(* h is a valid transform from D = tf_src h to I = tf_dst h, judged    *)
(* with provable equality in I:                                        *)
(*   - every generator g of D, of entity en (the first entry for g in  *)
(*     D's generator list), has an image whose sort in I is en;        *)
(*   - every labelled null s of D, of type ty, has an image whose sort *)
(*     in I is ty;                                                     *)
(*   - every equation of D (inst_eqs D, the instance's own equations)  *)
(*     carries over to two terms provably equal in I.                  *)
(* ------------------------------------------------------------------ *)

Definition ptc_valid {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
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
    (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) : Prop :=
  (forall g en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g en ->
     exists u,
       Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u /\
       ptc_dst_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h) u
       = Some (inr en)) /\
  (forall s ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s ty ->
     exists u,
       Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some u /\
       ptc_dst_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h) u
       = Some (inl ty)) /\
  Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
    (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h)) h.

(* ------------------------------------------------------------------ *)
(* h1 and h2 agree up to provable equality in I = tf_dst h1 on every   *)
(* generator and every labelled null of D = tf_src h1: both have an    *)
(* image and the two images are provably equal in I.                   *)
(* ------------------------------------------------------------------ *)

Definition ptc_same {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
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
    (h1 h2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) : Prop :=
  (forall g en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h1)) g en ->
     exists u1 u2,
       Spec.base_transform.tf_gen_img Gen1_eq_dec h1 g = Some u1 /\
       Spec.base_transform.tf_gen_img Gen1_eq_dec h2 g = Some u2 /\
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h1) u1 u2) /\
  (forall s ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h1)) s ty ->
     exists u1 u2,
       Spec.base_transform.tf_sk_img Sk1_eq_dec h1 s = Some u1 /\
       Spec.base_transform.tf_sk_img Sk1_eq_dec h2 s = Some u2 /\
       Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h1) u1 u2).

(* ------------------------------------------------------------------ *)
(* Applying h1 to t and h2 to t' both succeed (no generator or         *)
(* labelled null without an image), giving u and u' related by R.      *)
(* ------------------------------------------------------------------ *)

Definition ptc_images {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (R : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj ->
         Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop)
    (h1 h2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (t t' : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj) : Prop :=
  exists u u',
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h1 t = inl u /\
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h2 t' = inl u' /\
    R u u'.

(* ------------------------------------------------------------------ *)
(* (1) The congruence. h a valid transform from D to I over the same   *)
(* schema; t and t' provably equal in D. Then applying h to t and to   *)
(* t' succeeds, and the two results are provably equal in I.           *)
(* ------------------------------------------------------------------ *)

Definition prov_eq_transform_cong : Prop :=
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
         (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h) ->
    ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h ->
    forall t t' : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj,
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_src h) t t' ->
      ptc_images Gen1_eq_dec Sk1_eq_dec
        (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h))
        h h t t'.

(* ------------------------------------------------------------------ *)
(* (2) Two transforms that agree on generators and labelled nulls up   *)
(* to provable equality agree on every term. h1 and h2 valid           *)
(* transforms from D to I over the same schema, with provably equal    *)
(* images of every generator and labelled null of D; t a term of D     *)
(* (it has a sort in D's collage theory, empty context). Then applying *)
(* h1 and h2 to t succeeds, and the two results are provably equal in  *)
(* I.                                                                  *)
(* ------------------------------------------------------------------ *)

Definition prov_eq_transform_same : Prop :=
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
         (h1 h2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.base_transform.tf_src h1 = Spec.base_transform.tf_src h2 ->
    Spec.base_transform.tf_dst h1 = Spec.base_transform.tf_dst h2 ->
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src h1) = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h1) ->
    ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h1 ->
    ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h2 ->
    ptc_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec h1 h2 ->
    forall (t : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj) (s : Ty + En),
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h1))) [] t = Some s ->
      ptc_images Gen1_eq_dec Sk1_eq_dec
        (Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (Spec.base_transform.tf_dst h1))
        h1 h2 t t.
