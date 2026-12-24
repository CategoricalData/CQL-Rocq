(* Piece sigma-functor: Sigma respects identity and composition of
   transforms.
   For a mapping M from a schema S to a schema T, Sigma along M on
   transforms (sigma_trans of sigma_trans.v, CQL `sigma F t`) is a
   functor:
     - Sigma_M of the identity transform on I is the identity transform
       on Sigma_M(I);
     - Sigma_M of the composite [t; u] is the composite
       [Sigma_M t; Sigma_M u].
   "Is" means the same transform in the sense of tf_same of
   base_transform_id_comp.v: same source, same target, the same image
   for every generator and labelled null declared in the source.
   Because Sigma on transforms and composition are computed and can stop
   (a step limit runs out, an image is missing,...), each law comes in
   two parts:
     - sigma_functor_id, sigma_functor_comp: whenever every transform in
       the law was computed, the two sides are the same transform;
     - sigma_functor_id_defined, sigma_functor_comp_defined: the left
       side is computed whenever the pieces it is built from are, so
       the laws are not empty.
   The options, decider and step limit of every side of every Sigma are
   left free and independent (CQL: the two option blocks of each
   `sigma F t {..} {..}`).
   Not here: the definitions of Sigma on transforms (sigma-trans), of
   the identity and the composite (base-transform-id-comp); the
   adjunction with Delta and naturality (later rows); the instance
   expressions CQL types transforms with.
   Sources: paper Prop. `Sigmadef`; Lean
   `sigmaFun`, `Sigma`; CQL `TransExpSigma`, `SigmaTransform`,
   `IdentityTransform`, `ComposeTransform`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_diverge_guard
  Spec.base_transform Spec.base_transform_id_comp Spec.sigma_tables
  Spec.sigma_trans.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Identity.                                                           *)
(* ------------------------------------------------------------------ *)

(* Identity law. I is an instance presentation (over S); Gen, Sk its
   generators and labelled nulls. Whenever Sigma_M of the identity on I
   is computed (source side with o1, d1, fuel1; target side with o2, d2,
   fuel2), it is the same transform as the identity on the presentation
   of Sigma_M(I).
   CQL: `sigma F (identity I)` against `identity (sigma F I)`. *)
Definition sigma_functor_id : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sigma_trans.sigma_trans_out
                V Ty Sym En2 Fk2 Att2 Gen Sk Gen Sk Obj),
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M (Spec.base_transform_id_comp.tf_id I)
      = Spec.sigma_trans.str_ok o ->
    Spec.base_transform_id_comp.tf_same Gen_eq_dec Sk_eq_dec
      (Spec.sigma_trans.sto_trans o)
      (Spec.base_transform_id_comp.tf_id
         (Spec.sigma_tables.sgt_out_pres (Spec.sigma_trans.sto_src o))).

(* Sigma_M of the identity on I is computed whenever Sigma_M(I) is
   computed as tables with the source-side options (giving s1) and with
   the target-side options (giving s2); its two sides are then s1 and
   s2. *)
Definition sigma_functor_id_defined : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (s1 s2 : Spec.sigma_tables.sigma_tables_out
                    V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1 d1 fuel1 M I = Spec.sigma_tables.sgt_ok s1 ->
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o2 d2 fuel2 M I = Spec.sigma_tables.sgt_ok s2 ->
    exists o,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        o1 d1 fuel1 o2 d2 fuel2 M (Spec.base_transform_id_comp.tf_id I)
        = Spec.sigma_trans.str_ok o /\
      Spec.sigma_trans.sto_src o = s1 /\
      Spec.sigma_trans.sto_dst o = s2.

(* ------------------------------------------------------------------ *)
(* Composition.                                                        *)
(* ------------------------------------------------------------------ *)

(* Composition law. t: I -> J and u: J -> K are transforms of
   S-instances (GenI, SkI the generators and labelled nulls of I; GenJ,
   SkJ of J; GenK, SkK of K), and c is their composite [t; u]. Whenever
     Sigma_M t   (sides: oI, dI, fI and oJ, dJ, fJ),
     Sigma_M u   (sides: oJ', dJ', fJ' and oK, dK, fK),
     Sigma_M c   (sides: oI', dI', fI' and oK', dK', fK'), and
     the composite c' = [Sigma_M t; Sigma_M u]
   are all computed, Sigma_M c and c' are the same transform.
   PresJS_eq_dec, PresJT_eq_dec: the deciders tf_comp compares the
   middle presentations with (J over S; Sigma_M(J) over T).
   CQL: `sigma F [t; u]` against `[sigma F t; sigma F u]`. *)
Definition sigma_functor_comp : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          GenI SkI GenJ SkJ GenK SkK Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (GenI_eq_dec : forall x y : GenI, {x = y} + {x <> y})
         (SkI_eq_dec  : forall x y : SkI,  {x = y} + {x <> y})
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
         (SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (PresJS_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En1 Sym Fk1 Att1 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (PresJT_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (oI oJ oJ' oK oI' oK' : Spec.base_diverge_guard.diverge_opts)
         (dI dI' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenI SkI Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenI SkI Obj))
         (dJ dJ' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK dK' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
         (fI fJ fJ' fK fI' fK' : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenJ SkJ Obj)
         (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenJ SkJ GenK SkK Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenK SkK Obj)
         (ot : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenI SkI GenJ SkJ Obj)
         (ou : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenJ SkJ GenK SkK Obj)
         (oc : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenI SkI GenK SkK Obj)
         (c' : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 GenI SkI GenK SkK Obj),
    Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
      SkJ_eq_dec PresJS_eq_dec t u = inl c ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oI dI fI oJ dJ fJ M t = Spec.sigma_trans.str_ok ot ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oJ' dJ' fJ' oK dK fK M u = Spec.sigma_trans.str_ok ou ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oI' dI' fI' oK' dK' fK' M c = Spec.sigma_trans.str_ok oc ->
    Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
      SkJ_eq_dec PresJT_eq_dec
      (Spec.sigma_trans.sto_trans ot) (Spec.sigma_trans.sto_trans ou)
      = inl c' ->
    Spec.base_transform_id_comp.tf_same GenI_eq_dec SkI_eq_dec
      (Spec.sigma_trans.sto_trans oc) c'.

(* The composition law is not empty: when the composite c = [t; u] is
   computed, t's images use only generators and labelled nulls declared
   in J, and Sigma_M t and Sigma_M u are computed, then Sigma_M c is
   computed (with Sigma_M t's source-side options and Sigma_M u's
   target-side options), the composite [Sigma_M t; Sigma_M u] is
   computed, and the two are the same transform. *)
Definition sigma_functor_comp_defined : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          GenI SkI GenJ SkJ GenK SkK Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (GenI_eq_dec : forall x y : GenI, {x = y} + {x <> y})
         (SkI_eq_dec  : forall x y : SkI,  {x = y} + {x <> y})
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
         (SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (PresJS_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En1 Sym Fk1 Att1 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (PresJT_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (oI oJ oJ' oK : Spec.base_diverge_guard.diverge_opts)
         (dI : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenI SkI Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenI SkI Obj))
         (dJ dJ' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
         (fI fJ fJ' fK : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenJ SkJ Obj)
         (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenJ SkJ GenK SkK Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenK SkK Obj)
         (ot : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenI SkI GenJ SkJ Obj)
         (ou : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenJ SkJ GenK SkK Obj),
    Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
      SkJ_eq_dec PresJS_eq_dec t u = inl c ->
    Spec.base_transform_id_comp.tf_names_in_dst GenI_eq_dec SkI_eq_dec t ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oI dI fI oJ dJ fJ M t = Spec.sigma_trans.str_ok ot ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oJ' dJ' fJ' oK dK fK M u = Spec.sigma_trans.str_ok ou ->
    exists oc c',
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        GenI_eq_dec SkI_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
        oI dI fI oK dK fK M c = Spec.sigma_trans.str_ok oc /\
      Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
        SkJ_eq_dec PresJT_eq_dec
        (Spec.sigma_trans.sto_trans ot) (Spec.sigma_trans.sto_trans ou)
        = inl c' /\
      Spec.base_transform_id_comp.tf_same GenI_eq_dec SkI_eq_dec
        (Spec.sigma_trans.sto_trans oc) c'.
