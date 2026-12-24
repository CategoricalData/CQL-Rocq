(* Helper for piece sigma-pointwise: sigma_pointwise_types reduced to
   five named gaps (pw_ty_gap_land and four more), not proved here. Each gap is the
   setting and let-bindings of sigma_pointwise_types, copied
   word for word, followed by one conjunct of its conclusion (the
   second conjunct, an iff, is split into its two directions).
   sigma_pointwise_types_of_gaps assembles them. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_schema Spec.base_mapping
  Spec.base_instance
  Spec.base_collage Spec.base_translate Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* Translation sends a term of type tau of I (external values as constants) to a term of type tau of J. *)
Definition pw_ty_gap_land : Prop :=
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let ty2 := fun (w : term V Ty Sym Fk2 Att2 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) lok2 [] w (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let eq2 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
                 (col_theory (inst_collage J)) lok2 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall u, ty1 u -> exists u', tr u = tr_ok u' /\ ty2 u').

(* Translation keeps provable equality at type tau: I-provable implies J-provable (both with external values as constants). The type-sort analogue of sigma_pw_trans_prov. *)
Definition pw_ty_gap_pres : Prop :=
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let ty2 := fun (w : term V Ty Sym Fk2 Att2 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) lok2 [] w (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let eq2 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
                 (col_theory (inst_collage J)) lok2 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall u1 u2 u1' u2',
        ty1 u1 -> ty1 u2 -> tr u1 = tr_ok u1' -> tr u2 = tr_ok u2' ->
        (eq1 u1 u2 -> eq2 u1' u2')).

(* Translation reflects provable equality at type tau: J-provable implies I-provable. The type-sort analogue of sigma_pw_reflect (needs a model or normal form of J at type sorts). *)
Definition pw_ty_gap_reflect : Prop :=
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let ty2 := fun (w : term V Ty Sym Fk2 Att2 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) lok2 [] w (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let eq2 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
                 (col_theory (inst_collage J)) lok2 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall u1 u2 u1' u2',
        ty1 u1 -> ty1 u2 -> tr u1 = tr_ok u1' -> tr u2 = tr_ok u2' ->
        (eq2 u1' u2' -> eq1 u1 u2)).

(* Every term of type tau of J is J-provably equal to a translation of a term of type tau of I. The type-sort analogue of sigma_pw_onto (attributes of J-entity terms are lifted through is_dopf). *)
Definition pw_ty_gap_onto : Prop :=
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let ty2 := fun (w : term V Ty Sym Fk2 Att2 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) lok2 [] w (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let eq2 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
                 (col_theory (inst_collage J)) lok2 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall w, ty2 w ->
        exists u u', ty1 u /\ tr u = tr_ok u' /\ eq2 w u').

(* Attributes act through their lifts: schema provability of trans(g) = a(v) with external values, carried into J with external values under substitution of the Sigma row representative. The attribute analogue of the fks law (Proofs/sigma_pointwise_fks.v), needing type-sort versions of TRS and LIFT of Proofs/sigma_pw_trans_prov.v. *)
Definition pw_ty_gap_att : Prop :=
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (tau : Ty),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    let J := sgt_out_pres o in
    let lok1 := lit_ok java_tys obj_test (inst_sch I) in
    let lok2 := lit_ok java_tys obj_test (inst_sch J) in
    let ty1 := fun (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (col_theory (inst_collage I)) lok1 [] u (inl tau) in
    let ty2 := fun (w : term V Ty Sym Fk2 Att2 Gen Sk Obj) =>
      lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) lok2 [] w (inl tau) in
    let eq1 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
                 (col_theory (inst_collage I)) lok1 [] in
    let eq2 := lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
                 (col_theory (inst_collage J)) lok2 [] in
    let tr := map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    (forall (t : En2) (a : Att2) (s : En1) (v : V)
            (g : sch_term V Ty Sym Fk1 Att1 Obj) (x y : nat)
            (r : term V Ty Sym Fk1 Att1 Gen Sk Obj)
            (ry : term V Ty Sym Fk2 Att2 Gen Sk Obj),
        In (a, (t, tau)) (sch_atts (map_dst M)) ->
        In s (fibre En1_eq_dec En2_eq_dec M t) ->
        In x (sat_en En1_eq_dec TI s) ->
        is_lift V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
          java_tys obj_test M s t v (t_att a (t_var v)) (inl tau) (inl tau) g ->
        sat_repr TI x = Some r ->
        pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
          M TI (sgt_out_tables o) x = Some y ->
        sat_repr (sgt_out_tables o) y = Some ry ->
        exists w,
          tr (tm_subst (fun _ => r) (sch_term_lift g)) = tr_ok w /\
          eq2 (t_att a ry) w).

Lemma sigma_pointwise_types_of_gaps :
  pw_ty_gap_land ->
  pw_ty_gap_pres ->
  pw_ty_gap_reflect ->
  pw_ty_gap_onto ->
  pw_ty_gap_att ->
  sigma_pointwise_types.
Proof.
  intros G1 G2 G3 G4 G5 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS.
  pose proof (G1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as H1.
  pose proof (G2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as H2.
  pose proof (G3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as H3.
  pose proof (G4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as H4.
  pose proof (G5 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o tau HS) as H5.
  cbv zeta in H1, H2, H3, H4, H5 |- *.
  split; [exact H1|]. split.
  - intros u1 u2 u1' u2' A B C D. split; [apply H3 | apply H2]; assumption.
  - split; [exact H4 | exact H5].
Qed.
