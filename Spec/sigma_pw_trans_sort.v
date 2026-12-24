(* Piece sigma-pw-trans-sort: translating a term of a source entity s of
   the presentation I along the mapping M gives a term of the entity
   M(s) of the presentation J of Sigma_M(I).
   Translation along M (map_trans_term, base_translate.v) is total on
   such a term (it answers tr_ok, never tr_err), and the sort read
   against J's collage theory (pres_en_term, base_saturate_correct.v)
   is the image of the sort read against I's (Lean Term.translate keeps
   sorts by construction; here terms carry no sort, so it is stated).
   Two propositions:
     - sigma_pw_trans_sort_pres: for any J that sigma_pres (sigma_pres.v)
       makes from M and I, under only the hypotheses that the claim
       uses: M has the right shape (map_wf) and I is over M's source.
     - sigma_pw_trans_sort: the same claim in the setting of the piece sigma-pointwise (pw_setting, J = sgt_out_pres o), in
       exactly the form that piece's proof file uses.
   A property, not a computation. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_collage Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_saturate_correct Spec.base_translate
  Spec.base_mapping_check Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.sigma_pointwise.

(* ------------------------------------------------------------------ *)
(* The claim for any presentation sigma_pres builds.                   *)
(* ------------------------------------------------------------------ *)

Definition sigma_pw_trans_sort_pres : Prop :=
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
         (fk_var : V)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    (* M has the right shape *)
    Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
    (* I is over M's source *)
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    (* J is the presentation of Sigma_M(I) *)
    Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      M I = Spec.sigma_pres.sp_ok J ->
    forall (s : En1) (t : En2)
           (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    (* t is the image of s *)
    Spec.base_mapping.map_en_img En1_eq_dec M s = Some t ->
    (* u is a term of entity s of I *)
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I s u ->
    (* its translation exists and is a term of entity t of J *)
    exists u',
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u
        = Spec.base_translate.tr_ok u' /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        J t u'.

(* ------------------------------------------------------------------ *)
(* The claim in the setting of sigma-pointwise.                        *)
(* ------------------------------------------------------------------ *)

Definition sigma_pw_trans_sort : Prop :=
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
    forall (s : En1) (t : En2)
           (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    (* t is the image of s *)
    Spec.base_mapping.map_en_img En1_eq_dec M s = Some t ->
    (* u is a term of entity s of I *)
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      I s u ->
    (* its translation exists and is a term of entity t of
       J = sgt_out_pres o *)
    exists u',
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u
        = Spec.base_translate.tr_ok u' /\
      Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (Spec.sigma_tables.sgt_out_pres o) t u'.
