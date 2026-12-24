(* Piece sigma-pw-onto: for a mapping M that induces a discrete
   opfibration on collages, every term of an entity t of the Sigma
   presentation J = sgt_out_pres o is J-provably equal to the
   translation along M of a term of the source presentation I of some
   entity s in the fibre of t (paper Section 7.11: every element of
   Sigma_F(I)(t) comes from some (p, x), p in dF(t), x in I(t,p); Lean
   pw_iso / S7_11_pointwise_formula_paper).
   Stated under sigma-pointwise's setting pw_setting, which includes
   is_dopf and "sigma_tables... = sgt_ok o".
   Every name from another spec file is written in full.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_translate Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.

Set Warnings "-register-all".

Definition sigma_pw_onto : Prop :=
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
         (o : Spec.sigma_tables.sigma_tables_out
                V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    (* the setting of sigma-pointwise: S, T schemas over one typeside,
       M a schema mapping inducing a discrete opfibration, I an
       S-instance with tables TI, d answers rightly, sigma_tables
       finished with o *)
    Spec.sigma_pointwise.pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dv d fuel
      M I TI o ->
    (* w is a term of entity t of J = sgt_out_pres o *)
    forall (t : En2) (w : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_tables.sgt_out_pres o) t w ->
    (* then w is J-provably equal to the translation w' of a term u of
       I of an entity s in the fibre of t *)
    exists (s : En1) (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w' : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
      In s (Spec.sigma_pointwise.fibre En1_eq_dec En2_eq_dec M t) /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        I s u /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u
        = Spec.base_translate.tr_ok w' /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (Spec.sigma_tables.sgt_out_pres o) w w'.
