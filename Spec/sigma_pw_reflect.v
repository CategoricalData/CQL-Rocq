(* Piece sigma-pw-reflect: reflection of provable equality along a
   discrete opfibration (paper Section 7.11, `sec:pointwise_sigma`;
   Lean S7_11.lean, IsDiscreteOpfibration and the uniqueness of lifts).
   In the setting of the piece sigma-pointwise (pw_setting: M
   induces a discrete opfibration on collages, I is an M-source instance
   with tables TI, and sigma_tables finished with the answer o, whose
   presentation sgt_out_pres o is J = Sigma_M(I)): take two source
   entities s, s' in the fibre of one target entity t, a term u of
   entity s and a term u' of entity s' of I, and their translations w,
   w' along M. If w and w' are provably equal in J, then s = s' and u,
   u' are provably equal in I.
   A property, not a computation. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_collage Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_saturate_correct Spec.base_translate
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.

Definition sigma_pw_reflect : Prop :=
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
    (* the setting of sigma-pointwise, including is_dopf and
       sigma_tables... = sgt_ok o *)
    Spec.sigma_pointwise.pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dv d fuel
      M I TI o ->
    forall (t : En2) (s s' : En1)
           (u u' : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w w' : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj),
    (* s and s' are in the fibre of t *)
    In s (Spec.sigma_pointwise.fibre En1_eq_dec En2_eq_dec M t) ->
    In s' (Spec.sigma_pointwise.fibre En1_eq_dec En2_eq_dec M t) ->
    (* u is a term of entity s of I, u' one of entity s' *)
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I s u ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I s' u' ->
    (* w and w' are their translations along M *)
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u
      = Spec.base_translate.tr_ok w ->
    Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u'
      = Spec.base_translate.tr_ok w' ->
    (* w and w' are provably equal in J = sgt_out_pres o *)
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_tables.sgt_out_pres o) w w' ->
    (* then one entity, and u, u' provably equal in I *)
    s = s' /\
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I u u'.
