(* Piece sigma-pw-trans-prov: translating along the mapping M keeps
   provable equality of entity terms, from the presentation I to the
   presentation J of Sigma_M(I).
   If u1 is a term of a source entity s of I (pres_en_term,
   base_saturate_correct.v), u1 and u2 are provably equal from I's
   collage equations (pres_provable: typeside, schema and instance
   equations, empty context, generators as constants), and both
   translate along M (map_trans_term of base_translate.v answers tr_ok
   w1 and tr_ok w2), then w1 and w2 are provably equal from the
   collage equations of J = sgt_out_pres o (the presentation
   sigma_tables returns: sigma_pres of M and I, over M's target).
   The paper's reading: a schema mapping is a morphism of presentations
   (def:APr, "F(t) ~=_{E'} F(t') for each equation t = t' of E"), and
   Sigma_M(I) is presented by translating I's equations (Remark
   SigmaIpresent); Lean Provable.translateV carries provable equality
   along such a morphism.
   Stated in the setting of the piece sigma-pointwise
   (pw_setting, which includes sigma_tables... = sgt_ok o), in exactly
   the form that piece's proof file uses. Its equation condition on M is
   the one pw_setting holds (map_respects_eqs with lit_provable over the
   target schema's theory, accepted external values added).
   A property, not a computation. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_collage Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_saturate_correct Spec.base_translate
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.

Definition sigma_pw_trans_prov : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* the setting of sigma-pointwise, including
       sigma_tables... = sgt_ok o *)
    Spec.sigma_pointwise.pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dv d fuel
      M I TI o ->
    forall (s : En1)
           (u1 u2 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w1 w2 : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    (* u1 is a term of entity s of I *)
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I s u1 ->
    (* u1 and u2 are provably equal in I *)
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I u1 u2 ->
    (* both translate along M *)
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u1
      = Spec.base_translate.tr_ok w1 ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u2
      = Spec.base_translate.tr_ok w2 ->
    (* the translations are provably equal in J = sgt_out_pres o *)
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_tables.sgt_out_pres o) w1 w2.
