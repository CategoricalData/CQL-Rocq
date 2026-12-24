(* Piece pi-inst-complete: Pi_M(I) has every row it should.
   For a mapping M: S -> T and an S-instance I, the rows of Pi_M(I) at
   an entity t of T are meant to be all transforms Delta_M(y(t)) -> I.
   pi_inst.v builds them by a bounded search: every assignment of I's
   rows to the generators of Delta_M(y(t)), every choice of listed
   values for its free labelled nulls, the other labelled nulls fixed
   by bounded term search, each candidate kept when the transform check
   passes.

   How a judgment about terms of I is read here:
     - the sort of a term u of I (pic_sort): its sort in the theory of
       I's collage with every accepted external value of u declared
       (pi_universal.v's pu_sort_with with no further values);
     - u and v are provably equal in I (pic_eq): they are provably
       equal, in the empty context, in the theory of I's collage with
       some finite list of accepted external values declared (and the
       accepted values of u and v themselves; pi_universal.v's
       pu_eq_with). Since a derivation is finite, this is provability
       in the theory where every external value the class test accepts
       at a declared type is a constant, whether or not I mentions it.

   The statement: whenever pi_inst.v finished (answer o) in the setting
   of pi-universal (pu_setting_pi: schemas, mapping and instance well
   formed, deciders answering rightly, the run ended with pi_ok o) and
   the class listing is complete (pu_enum_complete), then for every
   part P of o (the part of an entity t, with source presentation
   D = Delta_M(y(t)) as pi_inst.v computed it) and every transform
   h: D -> I that is valid (pi_universal.v's pu_tf_valid read with
   pic_sort and pic_eq: every generator and labelled null of D has an
   image of the right sort, and every equation of D carries over to an
   equation provable in I), some row a of P is the same transform as h
   (pu_tf_same read with pic_eq: every generator and labelled null of
   D has an image under both, and the images are provably equal in I).

   No hypothesis on the step limit or the size bound is added beyond
   pi_ok (inside pu_setting_pi).
*)

From Stdlib Require Import List.
From CqlCoq Require Import Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_collage Spec.base_sig Spec.base_mapping Spec.base_instance
  Spec.base_transform Spec.base_talg Spec.delta_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* The sort of u in the instance P, empty context: the theory of P's
   collage with the accepted external values of u declared, nothing
   else. A function; it computes. *)
Definition pic_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
    : option (Ty + En) :=
  Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En_eq_dec P nil u.

(* u and v are provably equal in the instance P, empty context: for
   some list js of external values, each accepted (by the class test,
   at a type of P's collage), u = v is provable in the theory of P's
   collage with js and the accepted values of u and v declared. *)
Definition pic_eq {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  exists js : list (Obj * Ty),
    (forall p, In p js ->
       Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts
            (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P)))
         p = true) /\
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js u v.

(* Every transform Delta_M(y(t)) -> I that is valid, judged in I with
   every accepted external value available, is (up to provable equality
   in I, read the same way) one of the rows pi_inst.v listed for t. *)
Definition pi_inst_complete : Prop :=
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
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      fk_var dI dY fuel size M IP o ->
    In P (Spec.pi_inst.po_parts o) ->
    Spec.pi_universal.pu_tf_valid
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) IP h ->
    exists a,
      In a (Spec.pi_inst.pp_elems P) /\
      Spec.pi_universal.pu_tf_same
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
           Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
        (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) h
        (Spec.pi_inst.pe_tf a).
