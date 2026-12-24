(* Piece sigma-types-commute: at a represented instance, the canonical
   map on the type algebra sends the reading of an observable to the
   reading of its translation.

   At the instance y(c) = repr_inst S g c (one generator g of entity c,
   no labelled nulls, no equations), once saturation of y(c) (tables
   TI, type algebra AI) and Sigma along M of y(c) (answer o) have
   finished, in the setting of sigma-types-iff:
     an observable t on c of type tau (sort inl tau in the context
     (v: c) over M's source) whose translation along M is u, and whose
     reading in TI (g for v, then trans_x) is s, has these properties:
     the canonical map unit_t_term on s finishes with some w, and the
     reading of u in Sigma_M y(c)'s tables (g for v, then trans_x)
     finishes with the same w.
   This is the agreement of the unit's components on the type side,
   paper 7-migration.tex L423-425 (proof of Proposition
   prop:sigma_preserves_when), cf. Lean unit_app_eq (P7_12_aux.lean),
   written on the terms that the code computes.

   The readings, the translation, the sort and the canonical map are
   written here as the consumer (Proofs/sigma_types_iff.v, section
   ReprBridges) writes them, with the same bodies, so that this
   statement is the consumer's sigma_commute_gap after unfolding.

   Not here: c has an image (br_img), totality of the readings and of
   translation (br_tot_S, br_tot_T, br_tr_sorted), presentation facts
   (br_back_S, br_back_T, br_faith_S, br_faith_T), translation keeping
   provable equality
   (br_tr_eq), saturation correctness itself.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.base_mapping
  Spec.base_collage Spec.base_decide Spec.base_saturate Spec.base_talg
  Spec.base_translate Spec.base_diverge_guard Spec.sigma_tables
  Spec.base_schema_check Spec.base_mapping_check Spec.sigma_types_iff.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* As in the consumer: the eight type arguments of t_gen are left for
   Coq to fill in. *)
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ------------------------------------------------------------------ *)
(* Readings, translation, sort, canonical map, and the fact            *)
(* (as in the consumer's section ReprBridges).                         *)
(* ------------------------------------------------------------------ *)

Section CommuteBridge.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  (* Read the observable t on c in I's tables: g for v, then trans_x. *)
  Definition rdS (v : V) (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj) :=
    Spec.base_talg.trans_x Fk1_eq_dec Gen_eq_dec TI
      (Spec.base_talg.subst1 V_eq_dec v (Spec.base_term.t_gen g)
         (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) t)).

  (* Read the observable u (over M's target) in Sigma_M I's tables. *)
  Definition rdT (v : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :=
    Spec.base_talg.trans_x Fk2_eq_dec Gen_eq_dec (Spec.sigma_tables.sgt_out_tables o)
      (Spec.base_talg.subst1 V_eq_dec v (Spec.base_term.t_gen g)
         (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) u)).

  (* Translate a schema term (no generators, no labelled nulls) along M. *)
  Definition trS (t : Spec.base_schema.sch_term V Ty Sym Fk1 Att1 Obj) :=
    Spec.base_translate.map_trans_term (Gen := Empty_set) (Sk := Empty_set)
      V_eq_dec Fk1_eq_dec Att1_eq_dec M t.

  (* The sort of t in the context (v: c) over M's source. *)
  Definition sortS (v : V) t :=
    Spec.sigma_types_iff.obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec En1_eq_dec (Spec.base_mapping.map_src M) v c t.

  (* The canonical map, from I's type algebra terms to Sigma_M I's. *)
  Definition uterm s :=
    Spec.sigma_types_iff.unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Gen_eq_dec M TI (Spec.sigma_tables.sgt_out_tables o) s.

  (* The canonical map on a reading is the reading of the translation:
     for an observable t on c of type tau that translates to u and
     reads as s, the map on s finishes with some w, and u reads as the
     same w. *)
  Definition br_commute : Prop :=
    forall v tau t u s, sortS v t = Some (inl tau) ->
      trS t = Spec.base_translate.tr_ok u -> rdS v t = Spec.base_talg.ta_ok s ->
      exists w, uterm s = Spec.sigma_types_iff.ut_ok w
                /\ rdT v u = Spec.base_talg.ta_ok w.

End CommuteBridge.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_types_commute.v). Statement only.    *)
(* ------------------------------------------------------------------ *)

(* Under exactly the hypotheses of the consumer's sigma_repr_bridges:
   the setting of sigma-types-iff, c an entity of M's source, and the
   runs on y(c) finished (saturation to TI, talg_of to AI, sigma_tables
   to o): br_commute holds. *)
Definition sigma_types_commute : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI fuelJ : nat)
         (TI : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    Spec.sigma_types_iff.sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    In c (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    Spec.sigma_types_iff.runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv dI dJ fuelI fuelJ M
      (Spec.sigma_types_iff.repr_inst (Spec.base_mapping.map_src M) g c) TI AI o ->
    br_commute V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.
