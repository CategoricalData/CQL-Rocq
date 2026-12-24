(* Proofs for piece sd-natural. Statements: Spec/sd_natural.v.
   This file reduces both squares to gap Props:
   sd_unit_natural_from: G1..G5 of Proofs/sd_gaps.v -> sd_unit_natural.
   sd_counit_natural_from: G1, G6, G7, G8          -> sd_counit_natural.
   Both close under the global context (Print Assumptions); the gaps are
   arguments, not axioms. Proofs/sd_natural_counit.v proves the counit
   square from the proved gaps. The unit square, as stated in
   Spec/sd_natural.v, is refuted in Proofs/sd_nat_refute_unit.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_decide_sound
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_transform Spec.base_transform_id_comp Spec.base_transform_check
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.base_mapping_eqs Spec.delta_inst
  Spec.sigma_tables Spec.sigma_trans Spec.delta_trans Spec.sd_unit
  Spec.sd_counit Spec.sd_natural.
From CqlCoq Require Proofs.sd_unit Proofs.sd_counit Proofs.sigma_trans
  Proofs.delta_functor Proofs.sd_gaps Proofs.sigma_tables
  Proofs.sigma_sat_presents Proofs.sigma_pres Proofs.delta_inst_valid
  Proofs.sigma_pointwise Proofs.base_talg Proofs.base_transform_id_comp
  Proofs.sigma_types_if_eqs Proofs.base_saturate_correct.
From CqlCoq Require Import Proofs.sd_base.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. The parts of a finished unit run.                                *)
(* ------------------------------------------------------------------ *)

Section UnitParts.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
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

  (* A finished unit ran sigma_tables with its own block on I, then
     delta_inst on the tables and type algebra that sigma built. *)
  Lemma sdn_unit_parts dv d fuel M I u :
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u ->
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I
    = Spec.sigma_tables.sgt_ok (Spec.sd_unit.sdu_out_sigma u) /\
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M
      (Spec.sigma_tables.sgt_out_tables (Spec.sd_unit.sdu_out_sigma u))
      (Spec.sigma_tables.sgt_out_talg (Spec.sd_unit.sdu_out_sigma u))
    = Spec.delta_inst.dl_ok (Spec.sd_unit.sdu_out_delta u) /\
    Spec.base_transform.tf_src (Spec.sd_unit.sdu_out_trans u) = I /\
    Spec.base_transform.tf_dst (Spec.sd_unit.sdu_out_trans u)
    = Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u).
  Proof.
    unfold Spec.sd_unit.sd_unit.
    destruct (Spec.sigma_tables.sigma_tables _ _ _ _ _ _ _ _ _ _ _ _ dv d fuel M I)
      as [so|w] eqn:E1; [|discriminate].
    destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M _ _)
      as [K|w] eqn:E2; [|discriminate].
    destruct (Spec.sd_unit.sd_unit_map _ _) as [gs|w]; [|discriminate].
    destruct (Spec.sd_unit.sd_unit_map _ _) as [ss|w]; [|discriminate].
    intro H. injection H as <-. cbn. repeat split; assumption.
  Qed.
End UnitParts.

(* ------------------------------------------------------------------ *)
(* 2. Small list facts.                                                *)
(* ------------------------------------------------------------------ *)

(* sdn_first_keys_has is in Proofs/sd_base.v. *)

(* ------------------------------------------------------------------ *)
(* 3. The unit has an image for every declared name.                   *)
(* ------------------------------------------------------------------ *)

Section UnitTotal.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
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

  Lemma sdn_unit_total dv d fuel M I u :
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I = Spec.sd_unit.sdu_ok u ->
    Spec.base_transform_id_comp.tf_total Gen_eq_dec Sk_eq_dec
      (Spec.sd_unit.sdu_out_trans u).
  Proof.
    intro H.
    pose proof (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M I u) as HG.
    pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M I u) as HS.
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I u H)
      as [_ [_ [Hsrc _]]].
    split.
    - intros g Hg. rewrite Hsrc in Hg.
      destruct (sdn_first_keys_has Gen_eq_dec _ _ Hg) as [e He].
      destruct (HG g e H) as [_ [_ Hx]].
      destruct (Hx He) as [x [_ Hi]]. eexists. exact Hi.
    - intros s Hs. rewrite Hsrc in Hs.
      destruct (sdn_first_keys_has Sk_eq_dec _ _ Hs) as [ty Hty].
      eexists. exact (HS s ty H Hty).
  Qed.
End UnitTotal.

(* ------------------------------------------------------------------ *)
(* 4. Delta on a transform: when it finishes, and what it gives.       *)
(* ------------------------------------------------------------------ *)

Section DeltaTransRun.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}
  {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}
  {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}
  {En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}}
  {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}
  {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
  {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}
  {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}
  {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
  {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
  {Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}}
  {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
  {Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}}
  {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}.

Local Abbreviation DT := (delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
Local Abbreviation DTG := (delta_trans_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Gen1_eq_dec Gen2_eq_dec).
Local Abbreviation DTK := (delta_trans_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation DI1 := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec).
Local Abbreviation DI2 := (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).

(* Delta on h finishes once both Deltas finish and every generator and
   labelled null of delta_M(J1) has an image. *)
Lemma sdn_dt_ok M h J1 A1 J2 A2 o1 o2 :
  DI1 M J1 A1 = dl_ok o1 ->
  DI2 M J2 A2 = dl_ok o2 ->
  (forall p, In p (inst_gens (dlo_pres o1)) -> exists b, DTG h J1 J2 p = dtr_ok b) ->
  (forall p, In p (inst_sks (dlo_pres o1)) -> exists b, DTK h J1 J2 A2 p = dtr_ok b) ->
  exists dh, DT M h J1 A1 J2 A2 = dtr_ok dh /\
    dto_src dh = o1 /\ dto_dst dh = o2 /\
    tf_src (dto_trans dh) = dlo_pres o1 /\ tf_dst (dto_trans dh) = dlo_pres o2.
Proof.
  intros E1 E2 HG HK.
  destruct (Proofs.delta_functor.df_dt_map_total (DTG h J1 J2) _ HG) as [gs Hgs].
  destruct (Proofs.delta_functor.df_dt_map_total (DTK h J1 J2 A2) _ HK) as [ss Hss].
  eexists. split.
  - unfold delta_trans. rewrite E1. cbn [dt_bind dt_of_src]. rewrite E2.
    cbn [dt_bind dt_of_dst]. rewrite Hgs. cbn [dt_bind]. rewrite Hss.
    cbn [dt_bind]. reflexivity.
  - cbn. repeat split.
Qed.

(* A finished Delta on h has an image for every declared name of its
   source, and that image is the one delta_trans_gen / _sk gives. *)
Lemma sdn_dt_gen_img M h J1 A1 J2 A2 dh :
  DT M h J1 A1 J2 A2 = dtr_ok dh ->
  forall p, In p (inst_gens (tf_src (dto_trans dh))) ->
  exists b, DTG h J1 J2 p = dtr_ok b /\
    tf_gen_img (delta_row_eq_dec En1_eq_dec) (dto_trans dh) (fst p) = Some (snd b).
Proof.
  intros H p Hp.
  destruct (Proofs.delta_functor.df_dt_inv H) as [o1 [o2 [gs [ss [E1 [E2 [Hg [Hk ->]]]]]]]].
  cbn in Hp |- *.
  destruct (Proofs.delta_functor.df_dt_map_some _ _ _ Hg p Hp) as [b Hb].
  exists b. split; [exact Hb|].
  unfold tf_gen_img. cbn.
  exact (Proofs.delta_functor.df_dt_map_lookup (delta_row_eq_dec En1_eq_dec) _ _ _ Hg
           (Proofs.delta_functor.df_dtg_key h J1 J2)
           (Proofs.delta_functor.df_dtg_fst h J1 J2) p b Hp Hb).
Qed.

Lemma sdn_dt_sk_img M h J1 A1 J2 A2 dh :
  DT M h J1 A1 J2 A2 = dtr_ok dh ->
  forall p, In p (inst_sks (tf_src (dto_trans dh))) ->
  exists b, DTK h J1 J2 A2 p = dtr_ok b /\
    tf_sk_img (talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec) (dto_trans dh) (fst p)
    = Some (snd b).
Proof.
  intros H p Hp.
  destruct (Proofs.delta_functor.df_dt_inv H) as [o1 [o2 [gs [ss [E1 [E2 [Hg [Hk ->]]]]]]]].
  cbn in Hp |- *.
  destruct (Proofs.delta_functor.df_dt_map_some _ _ _ Hk p Hp) as [b Hb].
  exists b. split; [exact Hb|].
  unfold tf_sk_img. cbn.
  exact (Proofs.delta_functor.df_dt_map_lookup (talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
           _ _ _ Hk
           (Proofs.delta_functor.df_dtk_key h J1 J2 A2)
           (Proofs.delta_functor.df_dtk_fst h J1 J2 A2) p b Hp Hb).
Qed.

Lemma sdn_dt_total M h J1 A1 J2 A2 dh :
  DT M h J1 A1 J2 A2 = dtr_ok dh ->
  tf_total (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
    (dto_trans dh).
Proof.
  intro H. split.
  - intros g [e He]. destruct (sdn_dt_gen_img M h J1 A1 J2 A2 dh H (g, e) He)
      as [b [_ Hi]]. eexists. exact Hi.
  - intros s [ty Hs]. destruct (sdn_dt_sk_img M h J1 A1 J2 A2 dh H (s, ty) Hs)
      as [b [_ Hi]]. eexists. exact Hi.
Qed.

Lemma sdn_dt_ends M h J1 A1 J2 A2 dh :
  DT M h J1 A1 J2 A2 = dtr_ok dh ->
  DI1 M J1 A1 = dl_ok (dto_src dh) /\ DI2 M J2 A2 = dl_ok (dto_dst dh) /\
  tf_src (dto_trans dh) = dlo_pres (dto_src dh) /\
  tf_dst (dto_trans dh) = dlo_pres (dto_dst dh).
Proof.
  intro H.
  destruct (Proofs.delta_functor.df_dt_inv H) as [o1 [o2 [gs [ss [E1 [E2 [Hg [Hk ->]]]]]]]].
  cbn. repeat split; assumption.
Qed.

End DeltaTransRun.

(* ------------------------------------------------------------------ *)
(* 5. Unit square: the sigma outputs agree, so the middles agree.      *)
(* ------------------------------------------------------------------ *)

Section UnitMatch.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma sdn_unit_sigma_match o1 d1 fuel1 o2 d2 fuel2 M h u1 u2 s :
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Obj_eq_dec o1 d1 fuel1 M (tf_src h) = Spec.sd_unit.sdu_ok u1 ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec o2 d2 fuel2 M (tf_dst h) = Spec.sd_unit.sdu_ok u2 ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M h = Spec.sigma_trans.str_ok s ->
    Spec.sd_unit.sdu_out_sigma u1 = Spec.sigma_trans.sto_src s /\
    Spec.sd_unit.sdu_out_sigma u2 = Spec.sigma_trans.sto_dst s.
  Proof.
    intros H1 H2 Hs.
    pose proof Proofs.sigma_trans.sigma_trans_ok_iff_proof as P.
    unfold Spec.sigma_trans.sigma_trans_ok_iff in P.
    apply P in Hs. clear P.
    destruct Hs as [S1 [S2 _]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec _ _ _ _ _ _ H1) as [U1 _].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2) as [U2 _].
    rewrite U1 in S1. rewrite U2 in S2.
    injection S1 as S1. injection S2 as S2. split; assumption.
  Qed.

  (* With dh:= delta_M(sigma_M(h)), the target of dh is the source of
     the unit of I2, and the target of the unit of I1 is the source of dh:
     both composites of the square are composable on the nose. *)
  Lemma sdn_unit_middles o1 d1 fuel1 o2 d2 fuel2 M h u1 u2 s dh :
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Obj_eq_dec o1 d1 fuel1 M (tf_src h) = Spec.sd_unit.sdu_ok u1 ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec o2 d2 fuel2 M (tf_dst h) = Spec.sd_unit.sdu_ok u2 ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M h = Spec.sigma_trans.str_ok s ->
    Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s)
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src s))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src s))
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_dst s))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_dst s))
      = Spec.delta_trans.dtr_ok dh ->
    tf_dst (Spec.sd_unit.sdu_out_trans u1) = tf_src (Spec.delta_trans.dto_trans dh) /\
    tf_dst (Spec.delta_trans.dto_trans dh) = tf_dst (Spec.sd_unit.sdu_out_trans u2) /\
    tf_dst h = tf_src (Spec.sd_unit.sdu_out_trans u2).
  Proof.
    intros H1 H2 Hs Hd.
    destruct (sdn_unit_sigma_match _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs) as [M1 M2].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec _ _ _ _ _ _ H1)
      as [_ [D1 [_ T1]]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
      as [_ [D2 [S2 T2]]].
    destruct (sdn_dt_ends _ _ _ _ _ _ _ Hd) as [E1 [E2 [F1 F2]]].
    rewrite M1 in D1. rewrite M2 in D2.
    rewrite D1 in E1. rewrite D2 in E2.
    injection E1 as E1. injection E2 as E2.
    split; [|split].
    - rewrite T1, F1, E1. reflexivity.
    - rewrite F2, T2, E2. reflexivity.
    - rewrite S2. reflexivity.
  Qed.
End UnitMatch.

(* ------------------------------------------------------------------ *)
(* 6. Unit square: the composite h; u2 exists and is total.           *)
(* ------------------------------------------------------------------ *)

Section UnitC2.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable PresI2_eq_dec :
    forall P Q : inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj, {P = Q} + {P <> Q}.

  Lemma sdn_unit_c2 o2 d2 fuel2 M h u2 :
    sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En1_eq_dec h ->
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec o2 d2 fuel2 M (tf_dst h) = Spec.sd_unit.sdu_ok u2 ->
    exists c2,
      tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec PresI2_eq_dec
        h (Spec.sd_unit.sdu_out_trans u2) = inl c2 /\
      tf_total Gen1_eq_dec Sk1_eq_dec c2.
  Proof.
    intros [Ht [Hn _]] H2.
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
      as [_ [_ [S2 _]]].
    pose proof (sdn_unit_total _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2) as Tu.
    pose proof Proofs.base_transform_id_comp.tf_comp_defined_proof as P.
    unfold tf_comp_defined in P.
    destruct (P _ _ _ _ _ _ _ _ _ _ _ _ _ Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec PresI2_eq_dec h (Spec.sd_unit.sdu_out_trans u2)
      (eq_sym S2) Ht Hn Tu) as [c [Hc [Hct _]]].
    exists c. split; assumption.
  Qed.
End UnitC2.

(* ------------------------------------------------------------------ *)
(* 7. Small facts about composites and sorts (same proofs as the       *)
(*    sdt_ lemmas of Proofs/sd_triangles.v, restated here so that this *)
(*    file does not depend on another row's proofs file).              *)
(* ------------------------------------------------------------------ *)

Lemma sdn_tc_gens_ok
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (gs : list (Gen1 * En)) :
  (forall p, In p gs -> exists v w,
      Spec.base_transform.tf_gen_img G1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  exists l, Spec.base_transform_id_comp.tc_gens G1 G2 S2 t u gs = inl l.
Proof.
  induction gs as [|[g e] gs IH]; intro H.
  - exists []. reflexivity.
  - destruct (H (g, e) (or_introl eq_refl)) as [v [w [Hv Hw]]]. cbn [fst] in Hv.
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [l Hl].
    exists ((g, w) :: l). cbn [Spec.base_transform_id_comp.tc_gens].
    rewrite Hv, Hw, Hl. reflexivity.
Qed.

Lemma sdn_tc_sks_ok
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
    (ss : list (Sk1 * Ty)) :
  (forall p, In p ss -> exists v w,
      Spec.base_transform.tf_sk_img S1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  exists l, Spec.base_transform_id_comp.tc_sks S1 G2 S2 t u ss = inl l.
Proof.
  induction ss as [|[s e] ss IH]; intro H.
  - exists []. reflexivity.
  - destruct (H (s, e) (or_introl eq_refl)) as [v [w [Hv Hw]]]. cbn [fst] in Hv.
    destruct (IH (fun p Hp => H p (or_intror Hp))) as [l Hl].
    exists ((s, w) :: l). cbn [Spec.base_transform_id_comp.tc_sks].
    rewrite Hv, Hw, Hl. reflexivity.
Qed.

Lemma sdn_tf_comp_ok
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type}
    (G1 : forall x y : Gen1, {x = y} + {x <> y})
    (S1 : forall x y : Sk1, {x = y} + {x <> y})
    (G2 : forall x y : Gen2, {x = y} + {x <> y})
    (S2 : forall x y : Sk2, {x = y} + {x <> y})
    (P2d : forall I J : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
             {I = J} + {I <> J})
    (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (u : Spec.base_transform.transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj) :
  Spec.base_transform.tf_dst t = Spec.base_transform.tf_src u ->
  (forall p, In p (Spec.base_instance.inst_gens (Spec.base_transform.tf_src t)) ->
     exists v w,
      Spec.base_transform.tf_gen_img G1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  (forall p, In p (Spec.base_instance.inst_sks (Spec.base_transform.tf_src t)) ->
     exists v w,
      Spec.base_transform.tf_sk_img S1 t (fst p) = Some v /\
      Spec.base_transform.tf_apply G2 S2 u v = inl w) ->
  exists c, Spec.base_transform_id_comp.tf_comp G1 S1 G2 S2 P2d t u = inl c.
Proof.
  intros E HG HS. unfold Spec.base_transform_id_comp.tf_comp.
  destruct (P2d _ _) as [_|N]; [|contradiction].
  destruct (sdn_tc_gens_ok G1 G2 S2 t u _ HG) as [gs Hgs]. rewrite Hgs.
  destruct (sdn_tc_sks_ok S1 G2 S2 t u _ HS) as [ss Hss]. rewrite Hss.
  eexists. reflexivity.
Qed.

Lemma sdn_gen_sort {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) g en :
  Spec.base_term_type.assoc_lookup Gend g (Spec.base_instance.inst_gens P)
    = Some en ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd
    End P en (Spec.base_term.t_gen g).
Proof.
  intro H.
  unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of,
    Spec.base_saturate_correct.col_theory.
  cbn [Spec.base_decide_cong.kb_sort].
  rewrite (Proofs.sigma_types_if_eqs.ks_gen_some
             (Spec.base_collage.inst_collage P) g en H).
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* 8. The unit square, from the gaps of Proofs/sd_gaps.v.              *)
(* ------------------------------------------------------------------ *)

Section UnitSquare.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable PresD1_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk1 Att2) Obj,
      {P = Q} + {P <> Q}.
  Variable PresI2_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                   Gen2 Sk2 Obj,
      {P = Q} + {P <> Q}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable fk_var : V.
  Variable o1 : Spec.base_diverge_guard.diverge_opts.
  Variable d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Variable fuel1 : nat.
  Variable o2 : Spec.base_diverge_guard.diverge_opts.
  Variable d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Variable fuel2 : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1
                 Gen2 Sk2 Obj.
  Variable u1 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen1 Sk1 Obj.
  Variable u2 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen2 Sk2 Obj.
  Variable s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                 Gen1 Sk1 Gen2 Sk2 Obj.

  Variable Gdt : Proofs.sd_gaps.sdg_dt_finishes.
  Variable Gtn : Proofs.sd_gaps.sdg_trans_nf.
  Variable Gsv : Proofs.sd_gaps.sdg_sigma_valid.
  Variable Gue : Proofs.sd_gaps.sdg_unit_en.
  Variable Gut : Proofs.sd_gaps.sdg_unit_ty.

  Variable HM : sdn_mapping_ok java_tys obj_test fk_var M.
  Variable HR : sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Obj_eq_dec M.
  Variable HI1 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
                     (Spec.base_transform.tf_src h).
  Variable HI2 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
                     (Spec.base_transform.tf_dst h).
  Variable Hh : sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                    Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec En1_eq_dec h.
  Variable Hd1 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec d1.
  Variable Hd2 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec d2.
  Variable H1 : Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M
                    (Spec.base_transform.tf_src h) = Spec.sd_unit.sdu_ok u1.
  Variable H2 : Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M
                    (Spec.base_transform.tf_dst h) = Spec.sd_unit.sdu_ok u2.
  Variable Hs : Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
                  = Spec.sigma_trans.str_ok s.

  Local Abbreviation S1o := (Spec.sigma_trans.sto_src s).
  Local Abbreviation S2o := (Spec.sigma_trans.sto_dst s).
  Local Abbreviation J1 := (Spec.sigma_tables.sgt_out_tables S1o).
  Local Abbreviation J2 := (Spec.sigma_tables.sgt_out_tables S2o).
  Local Abbreviation A1 := (Spec.sigma_tables.sgt_out_talg S1o).
  Local Abbreviation A2 := (Spec.sigma_tables.sgt_out_talg S2o).

  (* What sigma_M(h) gives. *)
  Lemma sdn_us_sigma :
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
    = Spec.sigma_tables.sgt_ok S1o /\
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
    = Spec.sigma_tables.sgt_ok S2o /\
    Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres S1o /\
    Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres S2o.
  Proof.
    pose proof Hs as H. apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in H.
    destruct H as [S1 [S2 [E1 [E2 _]]]]. repeat split; assumption.
  Qed.

  (* delta_M(sigma_M(h)) finishes (gaps G1 and G3). *)
  Lemma sdn_us_dh :
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s) J1 A1 J2 A2
      = Spec.delta_trans.dtr_ok dh.
  Proof.
    destruct sdn_us_sigma as [S1 [S2 [Ets Etd]]].
    destruct (sdn_unit_sigma_match _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs) as [M1 M2].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec _ _ _ _ _ _ H1)
      as [_ [D1 _]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
      as [_ [D2 _]].
    rewrite M1 in D1. rewrite M2 in D2.
    pose proof S1 as T1. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in T1.
    destruct T1 as [_ [Hc1 [_ [_ Hta1]]]].
    pose proof S2 as T2. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in T2.
    destruct T2 as [_ [Hc2 [_ [_ Hta2]]]].
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ Hd1 S1) as SP1.
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ Hd2 S2) as SP2.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M _ _ S1) as P1.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M _ _ S2) as P2.
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P1.
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P2.
    destruct P1 as [Sc1 _]. destruct P2 as [Sc2 _].
    pose proof (Gsv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var o1 d1 fuel1 o2 d2 fuel2 M h s HM HR HI1 HI2 Hh Hd1 Hd2 Hs) as Hv.
    apply (Gdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var M (Spec.sigma_trans.sto_trans s) J1 A1 J2 A2
      (Spec.sigma_tables.sgt_out_col S1o) (Spec.sigma_tables.sgt_out_col S2o)
      (Spec.sd_unit.sdu_out_delta u1) (Spec.sd_unit.sdu_out_delta u2) HM).
    - rewrite Ets. exact Sc1.
    - rewrite Etd. exact Sc2.
    - rewrite Ets. exact SP1.
    - rewrite Etd. exact SP2.
    - exact Hv.
    - right. rewrite Ets. exact Hc1.
    - right. rewrite Etd. exact Hc2.
    - exact Hta1.
    - exact Hta2.
    - exact D1.
    - exact D2.
  Qed.
  Lemma sdn_us_main :
    exists dh c1 c2,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s) J1 A1 J2 A2
      = Spec.delta_trans.dtr_ok dh /\
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        PresD1_eq_dec
        (Spec.sd_unit.sdu_out_trans u1) (Spec.delta_trans.dto_trans dh)
      = inl c1 /\
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec PresI2_eq_dec
        h (Spec.sd_unit.sdu_out_trans u2)
      = inl c2 /\
      tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        Obj_eq_dec En1_eq_dec c1 c2.
  Proof.
    destruct sdn_us_dh as [dh Hd].
    destruct sdn_us_sigma as [S1 [S2 [Ets Etd]]].
    destruct (sdn_unit_sigma_match _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs) as [M1 M2].
    destruct (sdn_unit_middles _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 Hs Hd)
      as [Mid1 [Mid2 _]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec _ _ _ _ _ _ H1)
      as [_ [D1 [Esrc1 _]]].
    destruct (sdn_unit_parts _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec _ _ _ _ _ _ H2)
      as [_ [D2 [_ Edst2]]].
    rewrite M1 in D1. rewrite M2 in D2.
    destruct (sdn_dt_ends _ _ _ _ _ _ _ Hd) as [E1 [_ [F1 _]]].
    rewrite D1 in E1. injection E1 as E1d.
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ D1)
      as [EKg1 EKs1].
    pose proof S1 as T1. apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in T1.
    destruct T1 as [_ [Hc1 [_ [_ Hta1]]]].
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ Hd1 S1) as SP1.
    pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ Hd2 S2) as SP2.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M _ _ S1) as P1.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M _ _ S2) as P2.
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ P1) as [Hn1 Hk1].
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P1.
    apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in P2.
    destruct P1 as [Sc1 _]. destruct P2 as [Sc2 _].
    pose proof (Gsv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var o1 d1 fuel1 o2 d2 fuel2 M h s HM HR HI1 HI2 Hh Hd1 Hd2 Hs) as Hv.
    assert (Esch : Spec.base_instance.inst_sch
                     (Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s))
                   = Spec.base_instance.inst_sch
                     (Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans s)))
      by (rewrite Ets, Etd, Sc1, Sc2; reflexivity).
    rewrite <- Ets in SP1. rewrite <- Etd in SP2.
    pose proof Hh as [_ [_ [Hsg [Hss _]]]].
    pose proof HI1 as [Hsch [_ [_ [Hge _]]]].
    (* generators *)
    assert (HG : forall g,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h)) g ->
      exists v w,
        Spec.base_transform.tf_gen_img Gen1_eq_dec
          (Spec.sd_unit.sdu_out_trans u1) g = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_trans.dto_trans dh) v = inl w /\
        forall hv w2,
          Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some hv ->
          Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec
            (Spec.sd_unit.sdu_out_trans u2) hv = inl w2 ->
          Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec) Obj_eq_dec
            En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u2))
            w w2).
    { intros g [e Hg].
      destruct (sdb_first_keys_cover Gen1_eq_dec _ g e Hg) as [e0 Hfk].
      destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                  o1 d1 fuel1 M _ u1 g e0 H1) as [_ [_ Him]].
      destruct (Him Hfk) as [x [Hx Hux]]. rewrite M1 in Hx.
      destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                  o1 d1 fuel1 M _ _ g e0 S1 Hfk) as [e' [x' [tg [Hme [Hx' Hrow]]]]].
      rewrite Hx in Hx'. injection Hx' as <-.
      assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec J1 e')).
      { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
      assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
      { rewrite <- Hsch. exact (Hge g e0 (sdb_first_keys_in Gen1_eq_dec _ _ Hfk)). }
      assert (Hrow2 : In ((e0, x), e0)
                        (Spec.delta_inst.dlo_rows (Spec.sd_unit.sdu_out_delta u1))).
      { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                        _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                        Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                        M _ _ _ (e0, x) e0 D1)).
        split; [exact He0|]. exists e', x. split; [exact Hme|].
        split; [exact Hxe|reflexivity]. }
      assert (Hin1 : In ((e0, x), e0) (Spec.base_instance.inst_gens
                        (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)))).
      { rewrite F1, <- E1d, EKg1. exact Hrow2. }
      destruct (sdn_dt_gen_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
      destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
        as [r0 [bt [x2' [Hr0 [Ht0 [Hnf Eb]]]]]].
      subst b. cbn [fst snd] in Himg, Hr0.
      exists (Spec.base_term.t_gen (e0, x)), (Spec.base_term.t_gen (e0, x2')).
      split; [exact Hux|]. split.
      { cbn [Spec.base_transform.tf_apply]. rewrite Himg. reflexivity. }
      intros hv w2 Hhv Hw2.
      destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                  o1 d1 fuel1 o2 d2 fuel2 M h s g Hs)
        as [v1 [u' [Hv1 [Hmv Htv]]]].
      { apply in_map_iff. exists (g, e). split; [reflexivity|exact Hg]. }
      rewrite Hhv in Hv1. injection Hv1 as <-.
      pose proof (Hsg g e0 hv (sdb_first_keys_maps_to Gen1_eq_dec _ _ _ Hfk) Hhv)
        as Hen.
      destruct (Gue _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
                  fk_var o2 d2 fuel2 M _ u2 e0 hv HM HR HI2 Hd2 H2 Hen)
        as [w' [t' [x2 [Hw' [Hmt [Hnf2 Hpv]]]]]].
      rewrite Hw2 in Hw'. injection Hw' as <-.
      rewrite Hmv in Hmt. injection Hmt as <-.
      rewrite M2 in Hnf2.
      assert (HgI : In g (map fst (Spec.base_instance.inst_gens
                                     (Spec.sigma_tables.sgt_out_pres S1o)))).
      { rewrite Hn1. apply in_map_iff. exists (g, e). split; [reflexivity|exact Hg]. }
      apply in_map_iff in HgI. destruct HgI as [[g0 en] [Eg Hgen]].
      cbn [fst] in Eg. subst g0.
      destruct (sdb_assoc_some Gen1_eq_dec _ g en Hgen) as [en' Ea].
      assert (Hent : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                       Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                       Obj_eq_dec En2_eq_dec
                       (Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s))
                       en' (Spec.base_term.t_gen g)).
      { rewrite Ets. exact (sdn_gen_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                              En2_eq_dec _ g en' Ea). }
      assert (Ha1 : Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec
                      (Spec.sigma_trans.sto_trans s) (Spec.base_term.t_gen g)
                    = inl u').
      { cbn [Spec.base_transform.tf_apply]. rewrite Htv. reflexivity. }
      pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk1_eq_dec) _ _ _ Ht0) as Ha2.
      pose proof (Gtn _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
                    Sk2_eq_dec Obj_eq_dec En2_eq_dec (Spec.sigma_trans.sto_trans s)
                    J1 J2 en' x (Spec.base_term.t_gen g) r0 u' bt
                    Esch SP1 SP2 Hv Hent Hx Hr0 Ha1 Ha2) as Eq.
      rewrite Hnf2, Hnf in Eq. injection Eq as Eq. subst x2.
      unfold Spec.base_saturate_correct.pres_provable in *.
      apply Spec.base_decide_sound.pv_symm. exact Hpv. }
    (* labelled nulls *)
    assert (HS : forall s0,
      Spec.base_term_type.has_key
        (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h)) s0 ->
      exists v w,
        Spec.base_transform.tf_sk_img Sk1_eq_dec
          (Spec.sd_unit.sdu_out_trans u1) s0 = Some v /\
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_trans.dto_trans dh) v = inl w /\
        forall hv w2,
          Spec.base_transform.tf_sk_img Sk1_eq_dec h s0 = Some hv ->
          Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec
            (Spec.sd_unit.sdu_out_trans u2) hv = inl w2 ->
          Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec) Obj_eq_dec
            En1_eq_dec (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta u2))
            w w2).
    { intros s0 [ty Hs0].
      destruct (sdb_first_keys_cover Sk1_eq_dec _ s0 ty Hs0) as [ty0 Hfk].
      pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                    o1 d1 fuel1 M _ u1 s0 ty0 H1 Hfk) as Hu1.
      assert (Hin' : In (s0, ty0) (Spec.base_saturate.first_keys Sk1_eq_dec
                       (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col S1o)))).
      { rewrite Hc1. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
        rewrite Hk1. exact Hfk. }
      pose proof (Proofs.base_talg.talg_of_null_gens_proof
                    _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                    Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                    _ _ _ _ s0 ty0 Hta1 Hin') as Hm.
      assert (Hin1 : In (inl s0, ty0) (Spec.base_instance.inst_sks
                        (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)))).
      { rewrite F1, <- E1d, EKs1. exact Hm. }
      destruct (sdn_dt_sk_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
      destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
        as [a [bt [v [Ha [Hbt [Hvy Eb]]]]]].
      subst b. cbn [fst snd] in Himg, Ha. cbn in Ha. injection Ha as <-.
      exists (Spec.base_term.t_sk (inl s0)),
        (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk2 Obj v).
      split; [exact Hu1|]. split.
      { cbn [Spec.base_transform.tf_apply]. rewrite Himg. reflexivity. }
      intros hv w2 Hhv Hw2.
      destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                  o1 d1 fuel1 o2 d2 fuel2 M h s s0 Hs)
        as [v1 [u' [Hv1 [Hmv Htv]]]].
      { apply in_map_iff. exists (s0, ty). split; [reflexivity|exact Hs0]. }
      rewrite Hhv in Hv1. injection Hv1 as <-.
      cbn [Spec.base_transform.tf_apply] in Hbt. rewrite Htv in Hbt.
      injection Hbt as <-.
      pose proof (Hss s0 ty0 hv (sdb_first_keys_maps_to Sk1_eq_dec _ _ _ Hfk) Hhv)
        as Hty.
      destruct (Gut _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
                  fk_var o2 d2 fuel2 M _ u2 ty0 hv HM HR HI2 Hd2 H2 Hty)
        as [w' [t' [v' [Hw' [Hmt [Hy Hpv]]]]]].
      rewrite Hw2 in Hw'. injection Hw' as <-.
      rewrite Hmv in Hmt. injection Hmt as <-.
      rewrite M2 in Hy. rewrite Hvy in Hy. injection Hy as <-.
      unfold Spec.base_saturate_correct.pres_provable in *.
      apply Spec.base_decide_sound.pv_symm. exact Hpv. }
    (* the two composites *)
    destruct (sdn_tf_comp_ok Gen1_eq_dec Sk1_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                PresD1_eq_dec (Spec.sd_unit.sdu_out_trans u1)
                (Spec.delta_trans.dto_trans dh) Mid1) as [c1 Hc1c].
    { intros [g e] Hp. rewrite Esrc1 in Hp.
      destruct (HG g (ex_intro _ e Hp)) as [v [w [Q1 [Q2 _]]]].
      exists v, w. split; assumption. }
    { intros [s0 ty] Hp. rewrite Esrc1 in Hp.
      destruct (HS s0 (ex_intro _ ty Hp)) as [v [w [Q1 [Q2 _]]]].
      exists v, w. split; assumption. }
    destruct (sdn_unit_c2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec PresI2_eq_dec o2 d2 fuel2 M h u2 Hh H2)
      as [c2 [Hc2c _]].
    exists dh, c1, c2.
    split; [exact Hd|]. split; [exact Hc1c|]. split; [exact Hc2c|].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc1c)
      as [Ecs1 [Ecd1 [Hcg1 Hcs1]]].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc2c)
      as [Ecs2 [Ecd2 [Hcg2 Hcs2]]].
    rewrite Esrc1 in Hcg1, Hcs1.
    unfold tf_prov_same.
    rewrite Ecs1, Ecs2, Esrc1, Ecd1, Ecd2, Mid2, Edst2.
    refine (conj eq_refl (conj eq_refl (conj _ _))).
    - intros g Hg.
      destruct (Hcg1 g Hg) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcg2 g Hg) as [v' [w' [R1 [R2 R3]]]].
      destruct (HG g Hg) as [v0 [w0 [P1 [P2 P3]]]].
      rewrite Q1 in P1. injection P1 as <-.
      rewrite Q2 in P2. injection P2 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|].
      exact (P3 v' w' R1 R2).
    - intros s0 Hs0.
      destruct (Hcs1 s0 Hs0) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcs2 s0 Hs0) as [v' [w' [R1 [R2 R3]]]].
      destruct (HS s0 Hs0) as [v0 [w0 [P1 [P2 P3]]]].
      rewrite Q1 in P1. injection P1 as <-.
      rewrite Q2 in P2. injection P2 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|].
      exact (P3 v' w' R1 R2).
  Qed.
End UnitSquare.

(* The unit square, from the five gaps G1-G5. *)
Lemma sd_unit_natural_from :
  Proofs.sd_gaps.sdg_dt_finishes ->
  Proofs.sd_gaps.sdg_trans_nf ->
  Proofs.sd_gaps.sdg_sigma_valid ->
  Proofs.sd_gaps.sdg_unit_en ->
  Proofs.sd_gaps.sdg_unit_ty ->
  Spec.sd_natural.sd_unit_natural.
Proof.
  intros G1 G2 G3 G4 G5. unfold Spec.sd_natural.sd_unit_natural.
  intros. eapply sdn_us_main; eassumption.
Qed.
Print Assumptions sd_unit_natural_from.

(* ------------------------------------------------------------------ *)
(* 9. The counit square, from the gaps of Proofs/sd_gaps.v.            *)
(* ------------------------------------------------------------------ *)

Lemma sdn_presents_of_saturate {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (End : forall x y : En, {x = y} + {x <> y})
  (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
         (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  sdn_decider_right Vd Tyd Symd Fkd Attd Gend Skd Objd End d ->
  Spec.base_saturate.saturate_inst End Fkd Gend d fuel I
    = Spec.base_saturate.run_ok T ->
  Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd
    End I T.
Proof.
  intros Hd H. pose proof H as H0.
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in H.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch I)
              (Spec.base_collage.inst_collage I)) as [Z|w] eqn:EZ;
    [|discriminate].
  destruct (d fuel Z) as [q|why] eqn:Eq; [|discriminate].
  exact (Proofs.base_saturate_correct.saturate_correct_proof
           V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
           d fuel I Z q T EZ Eq (Hd fuel Z q Eq) H0).
Qed.

Section CounitSquare.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable PresS2_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk2 Att2) Obj,
      {P = Q} + {P <> Q}.
  Variable PresJ1_eq_dec :
    forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                   Gen1 Sk1 Obj,
      {P = Q} + {P <> Q}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable fk_var : V.
  Variable dJ1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                   (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Variable fuelJ1 : nat.
  Variable dJ2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                   (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Variable fuelJ2 : nat.
  Variable o1 : Spec.base_diverge_guard.diverge_opts.
  Variable d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk1 Att2) Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                     (Spec.delta_inst.delta_row En1)
                     (Spec.base_talg.talg_gen Sk1 Att2) Obj).
  Variable fuel1 : nat.
  Variable o2 : Spec.base_diverge_guard.diverge_opts.
  Variable d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen Sk2 Att2) Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                     (Spec.delta_inst.delta_row En1)
                     (Spec.base_talg.talg_gen Sk2 Att2) Obj).
  Variable fuel2 : nat.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1
                 Gen2 Sk2 Obj.
  Variable JT1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj.
  Variable JA1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj.
  Variable JT2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj.
  Variable JA2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj.
  Variable k1 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen1 Sk1 Obj.
  Variable k2 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  Gen2 Sk2 Obj.

  Variable Gdt : Proofs.sd_gaps.sdg_dt_finishes.
  Variable Gts : Proofs.sd_gaps.sdg_trans_sort.
  Variable Grs : Proofs.sd_gaps.sdg_reprT_sort.
  Variable Gct : Proofs.sd_gaps.sdg_counit_ty.

  Variable HM : sdn_mapping_ok java_tys obj_test fk_var M.
  Variable HI1 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
                     (Spec.base_transform.tf_src h).
  Variable HI2 : sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
                     (Spec.base_transform.tf_dst h).
  Variable Hh : sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                    Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                    Obj_eq_dec En2_eq_dec h.
  Variable HdJ1 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec dJ1.
  Variable HdJ2 : sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec dJ2.
  Variable HT1 : Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec
                     Gen1_eq_dec dJ1 fuelJ1 (Spec.base_transform.tf_src h)
                   = Spec.base_saturate.run_ok JT1.
  Variable HA1 : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                     Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                     (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                     (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h))
                     JT1 = Spec.base_talg.ta_ok JA1.
  Variable HT2 : Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec
                     Gen2_eq_dec dJ2 fuelJ2 (Spec.base_transform.tf_dst h)
                   = Spec.base_saturate.run_ok JT2.
  Variable HA2 : Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                     Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                     (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
                     (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst h))
                     JT2 = Spec.base_talg.ta_ok JA2.
  Variable Hk1 : Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
                     En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M
                     (Spec.base_transform.tf_src h) JT1 JA1
                   = Spec.sd_counit.sdr_ok k1.
  Variable Hk2 : Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec
                     En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M
                     (Spec.base_transform.tf_dst h) JT2 JA2
                   = Spec.sd_counit.sdr_ok k2.

  Local Abbreviation P1 := (Spec.base_transform.tf_src h).
  Local Abbreviation P2 := (Spec.base_transform.tf_dst h).
  Local Abbreviation D1 := (Spec.sd_counit.sdo_delta k1).
  Local Abbreviation D2 := (Spec.sd_counit.sdo_delta k2).
  Local Abbreviation K1 := (Spec.sd_counit.sdo_sigma k1).
  Local Abbreviation K2 := (Spec.sd_counit.sdo_sigma k2).

  Lemma sdn_cs_sp1 :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec P1 JT1.
  Proof. exact (sdn_presents_of_saturate _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ1 HT1). Qed.

  Lemma sdn_cs_sp2 :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec P2 JT2.
  Proof. exact (sdn_presents_of_saturate _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ2 HT2). Qed.

  (* delta_M(h) finishes (gap G1). *)
  Lemma sdn_cs_dh :
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh.
  Proof.
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 _].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [E2 _].
    pose proof HI1 as [Hs1 _]. pose proof HI2 as [Hs2 _].
    pose proof HA1 as A1'. rewrite Hs1 in A1'.
    pose proof HA2 as A2'. rewrite Hs2 in A2'.
    exact (Gdt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
      fk_var M h JT1 JA1 JT2 JA2
      (Spec.base_collage.inst_collage P1) (Spec.base_collage.inst_collage P2)
      D1 D2 HM Hs1 Hs2 sdn_cs_sp1 sdn_cs_sp2 Hh (or_introl eq_refl)
      (or_introl eq_refl) A1' A2' E1 E2).
  Qed.

  Section CounitDh.
  Variable dh : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj.
  Variable s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk1 Att2)
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk2 Att2) Obj.
  Variable Hd : Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh.
  Variable Hs : Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
          Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M
          (Spec.delta_trans.dto_trans dh)
        = Spec.sigma_trans.str_ok s.

  Lemma sdn_cs_ends :
    Spec.delta_trans.dto_src dh = D1 /\ Spec.delta_trans.dto_dst dh = D2 /\
    Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)
      = Spec.delta_inst.dlo_pres D1 /\
    Spec.base_transform.tf_dst (Spec.delta_trans.dto_trans dh)
      = Spec.delta_inst.dlo_pres D2 /\
    Spec.sigma_trans.sto_src s = K1 /\ Spec.sigma_trans.sto_dst s = K2 /\
    Spec.base_transform.tf_src (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres K1 /\
    Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans s)
      = Spec.sigma_tables.sgt_out_pres K2.
  Proof.
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 [Q1 _]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [E2 [Q2 _]].
    destruct (sdn_dt_ends _ _ _ _ _ _ _ Hd) as [F1 [F2 [G1 G2]]].
    rewrite E1 in F1. injection F1 as F1.
    rewrite E2 in F2. injection F2 as F2.
    pose proof Hs as H. apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in H.
    destruct H as [S1 [S2 [Ets [Etd _]]]].
    rewrite G1, <- F1, Q1 in S1. injection S1 as S1.
    rewrite G2, <- F2, Q2 in S2. injection S2 as S2.
    rewrite <- S1 in Ets. rewrite <- S2 in Etd. rewrite <- F1 in G1.
    rewrite <- F2 in G2.
    repeat split; auto.
  Qed.

  (* One generator of sigma_M(delta_M(J1)): both ways round the square. *)
  Lemma sdn_cs_gen g e :
    In (g, e) (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres K1)) ->
    exists v w v' w',
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sigma_trans.sto_trans s) g = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        (Spec.sd_counit.sdo_trans k2) v = inl w /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sd_counit.sdo_trans k1) g = Some v' /\
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h v' = inl w' /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
        P2 w w'.
  Proof.
    intro Hg.
    destruct sdn_cs_ends as [ED1 [ED2 [F1 [F2 [ES1 [ES2 [Ets Etd]]]]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 [Q1 _]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [E2 [Q2 _]].
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec) Obj_eq_dec
      o1 d1 fuel1 M _ _ Q1) as PP1.
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec) Obj_eq_dec
      o2 d2 fuel2 M _ _ Q2) as PP2.
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ PP1) as [Hn1 _].
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ PP2) as [Hn2 _].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ E1)
      as [EKg1 _].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M _ _ _ E2)
      as [EKg2 _].
    assert (Hg1 : In g (map fst (Spec.base_instance.inst_gens
                                   (Spec.sigma_tables.sgt_out_pres K1)))).
    { apply in_map_iff. exists (g, e). split; [reflexivity|exact Hg]. }
    rewrite Hn1, EKg1 in Hg1.
    apply in_map_iff in Hg1. destruct Hg1 as [[g' e1] [Eg Hrow]].
    cbn [fst] in Eg. subst g'.
    pose proof (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
                        _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                        Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                        M _ _ _ g e1 E1) Hrow) as [He1 [en2 [x [Hme [Hx Eg]]]]].
    subst g.
    assert (Hin1 : In ((e1, x), e1) (Spec.base_instance.inst_gens
                      (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh)))).
    { rewrite F1, EKg1. exact Hrow. }
    destruct (sdn_dt_gen_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
      as [r0 [bt [x' [Hr0 [Ht0 [Hnf Eb]]]]]].
    subst b. cbn [fst snd] in Himg, Hr0.
    destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
                Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M _ s (e1, x) Hs)
      as [v1 [u' [Hv1 [Hmv Htv]]]].
    { apply in_map_iff. exists ((e1, x), e1). split; [reflexivity|exact Hin1]. }
    rewrite Himg in Hv1. injection Hv1 as <-.
    cbn in Hmv. injection Hmv as <-.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 (e1, x) e Hk1 Hg) as [t1 [Ht1 Hk1img]].
    cbn [snd] in Ht1. rewrite Hr0 in Ht1. injection Ht1 as <-.
    pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk1_eq_dec) _ _ _ Ht0)
      as Ha.
    pose proof sdn_cs_sp1 as SP1. pose proof sdn_cs_sp2 as SP2.
    destruct SP1 as [ND1 [Hent1 _]]. destruct SP2 as [ND2 [_ [Hall2 _]]].
    apply Proofs.sigma_pointwise.pw_sat_en_in in Hx. destruct Hx as [r Hxr].
    rewrite (sdb_sat_repr_row _ _ _ _ ND1 Hxr) in Hr0. injection Hr0 as Er.
    subst r.
    pose proof (Hent1 _ _ _ Hxr) as Hen1.
    pose proof HI1 as [Hs1 _]. pose proof HI2 as [Hs2 _].
    assert (Esch : Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2)
      by (rewrite Hs1, Hs2; reflexivity).
    pose proof (Gts _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
                  Sk2_eq_dec Obj_eq_dec En2_eq_dec h r0 bt (inr en2)
                  Esch Hh Hen1 Ha) as Hen2.
    destruct (Hall2 en2 bt Hen2) as [x2 [r2 [Hnf2 [Hrow2 Hpv]]]].
    rewrite <- sdb_talg_nf_sat_nf, Hnf in Hnf2. injection Hnf2 as <-.
    assert (Hrow' : In ((e1, x'), e1) (Spec.delta_inst.dlo_rows D2)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
                      M _ _ _ (e1, x') e1 E2)).
      split; [exact He1|]. exists en2, x'. split; [exact Hme|].
      split; [|reflexivity].
      apply Proofs.sigma_pointwise.pw_sat_en_in. exists r2. exact Hrow2. }
    assert (Hg2 : In (e1, x') (map fst (Spec.base_instance.inst_gens
                                          (Spec.sigma_tables.sgt_out_pres K2)))).
    { rewrite Hn2, EKg2. apply in_map_iff. exists ((e1, x'), e1).
      split; [reflexivity|exact Hrow']. }
    apply in_map_iff in Hg2. destruct Hg2 as [[g2 e2] [Eg2 Hg2]].
    cbn [fst] in Eg2. subst g2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 (e1, x') e2 Hk2 Hg2) as [t2 [Ht2 Hk2img]].
    cbn [snd] in Ht2. rewrite (sdb_sat_repr_row _ _ _ _ ND2 Hrow2) in Ht2.
    injection Ht2 as <-.
    exists (Spec.base_term.t_gen (e1, x')), r2, r0, bt.
    split; [exact Htv|]. split.
    { cbn [Spec.base_transform.tf_apply]. rewrite Hk2img. reflexivity. }
    split; [exact Hk1img|]. split; [exact Ha|].
    unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact Hpv.
  Qed.

  (* One labelled null of sigma_M(delta_M(J1)): both ways round. *)
  Lemma sdn_cs_sk y ty :
    In (y, ty) (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres K1)) ->
    exists v w v' w',
      Spec.base_transform.tf_sk_img (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        (Spec.sigma_trans.sto_trans s) y = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        (Spec.sd_counit.sdo_trans k2) v = inl w /\
      Spec.base_transform.tf_sk_img (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        (Spec.sd_counit.sdo_trans k1) y = Some v' /\
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h v' = inl w' /\
      Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec
        P2 w w'.
  Proof.
    intro Hy.
    destruct sdn_cs_ends as [ED1 [ED2 [F1 [F2 [ES1 [ES2 [Ets Etd]]]]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [E1 [Q1 _]].
    pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec) Obj_eq_dec
      o1 d1 fuel1 M _ _ Q1) as PP1.
    destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec M _ _ PP1) as [_ Hk1'].
    destruct (Proofs.delta_functor.df_delta_inst_pres
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M _ _ _ E1)
      as [_ EKs1].
    assert (HyD : In (y, ty) (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres D1)))
      by (rewrite <- Hk1'; exact Hy).
    assert (Hin1 : In (y, ty) (Spec.base_instance.inst_sks
                      (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dh))))
      by (rewrite F1; exact HyD).
    destruct (sdn_dt_sk_img _ _ _ _ _ _ _ Hd _ Hin1) as [b [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
      as [a [bt [v [Ha [Hbt [Hv Eb]]]]]].
    subst b. cbn [fst snd] in Himg, Ha.
    destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
                Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M _ s y Hs)
      as [v1 [u' [Hv1 [Hmv Htv]]]].
    { apply in_map_iff. exists (y, ty). split; [reflexivity|exact Hin1]. }
    rewrite Himg in Hv1. injection Hv1 as <-.
    destruct (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 y ty Hk1 Hy) as [t1 [Ht1 Hk1img]].
    rewrite Ha in Ht1. injection Ht1 as <-.
    pose proof sdn_cs_sp1 as SP1.
    pose proof HI1 as [Hs1 _]. pose proof HI2 as [Hs2 _].
    assert (HI1s : sdn_inst_on java_tys obj_test (Spec.base_instance.inst_sch P1) P1).
    { pose proof HI1 as X. rewrite <- Hs1 in X. exact X. }
    assert (HyA : In (y, ty) (Spec.base_talg.talg_sks JA1))
      by (rewrite <- EKs1; exact HyD).
    pose proof (Grs _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                  En2_eq_dec java_tys obj_test P1 JT1 JA1 y ty a
                  HI1s SP1 HA1 HyA Ha) as Hsa.
    assert (Esch : Spec.base_instance.inst_sch P1 = Spec.base_instance.inst_sch P2)
      by (rewrite Hs1, Hs2; reflexivity).
    pose proof (Gts _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
                  Sk2_eq_dec Obj_eq_dec En2_eq_dec h a bt (inl ty)
                  Esch Hh Hsa Hbt) as Hsb.
    destruct (Gct _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test
                fk_var dJ2 fuelJ2 o2 d2 fuel2 M P2 JT2 JA2 k2 bt ty v
                HM HI2 HdJ2 HT2 HA2 Hk2 Hsb Hv) as [u [w [Hu [Hw Hpv]]]].
    rewrite Hmv in Hu. injection Hu as <-.
    exists u', w, a, bt.
    split; [exact Htv|]. split; [exact Hw|]. split; [exact Hk1img|].
    split; [exact Hbt|]. exact Hpv.
  Qed.

  Lemma sdn_cs_comps :
    exists c1 c2,
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        PresS2_eq_dec
        (Spec.sigma_trans.sto_trans s) (Spec.sd_counit.sdo_trans k2)
      = inl c1 /\
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
        (Spec.sd_counit.sdo_trans k1) h
      = inl c2 /\
      tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
  Proof.
    destruct sdn_cs_ends as [ED1 [ED2 [F1 [F2 [ES1 [ES2 [Ets Etd]]]]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      o1 d1 fuel1 M _ _ _ k1 Hk1) as [_ [_ [Ks1 [Kd1 _]]]].
    destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o2 d2 fuel2 M _ _ _ k2 Hk2) as [_ [_ [Ks2 [Kd2 _]]]].
    destruct (sdn_tf_comp_ok (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
                PresS2_eq_dec (Spec.sigma_trans.sto_trans s)
                (Spec.sd_counit.sdo_trans k2)) as [c1 Hc1].
    { rewrite Etd, Ks2. reflexivity. }
    { intros [g e] Hp. rewrite Ets in Hp.
      destruct (sdn_cs_gen g e Hp) as [v [w [v' [w' [Q1 [Q2 _]]]]]].
      exists v, w. split; assumption. }
    { intros [y ty] Hp. rewrite Ets in Hp.
      destruct (sdn_cs_sk y ty Hp) as [v [w [v' [w' [Q1 [Q2 _]]]]]].
      exists v, w. split; assumption. }
    destruct (sdn_tf_comp_ok (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
                Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
                (Spec.sd_counit.sdo_trans k1) h Kd1) as [c2 Hc2].
    { intros [g e] Hp. rewrite Ks1 in Hp.
      destruct (sdn_cs_gen g e Hp) as [v [w [v' [w' [_ [_ [Q3 [Q4 _]]]]]]]].
      exists v', w'. split; assumption. }
    { intros [y ty] Hp. rewrite Ks1 in Hp.
      destruct (sdn_cs_sk y ty Hp) as [v [w [v' [w' [_ [_ [Q3 [Q4 _]]]]]]]].
      exists v', w'. split; assumption. }
    exists c1, c2. split; [exact Hc1|]. split; [exact Hc2|].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc1)
      as [Ecs1 [Ecd1 [Hcg1 Hcs1]]].
    destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc2)
      as [Ecs2 [Ecd2 [Hcg2 Hcs2]]].
    rewrite Ets in Hcg1, Hcs1. rewrite Ks1 in Hcg2, Hcs2.
    unfold tf_prov_same.
    rewrite Ecs1, Ecs2, Ets, Ks1, Ecd1, Ecd2, Kd2.
    refine (conj eq_refl (conj eq_refl (conj _ _))).
    - intros g Hg.
      destruct (Hcg1 g Hg) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcg2 g Hg) as [v' [w' [R1 [R2 R3]]]].
      destruct Hg as [e He].
      destruct (sdn_cs_gen g e He) as [v0 [w0 [v0' [w0' [A1 [A2 [A3 [A4 A5]]]]]]]].
      rewrite Q1 in A1. injection A1 as <-. rewrite Q2 in A2. injection A2 as <-.
      rewrite R1 in A3. injection A3 as <-. rewrite R2 in A4. injection A4 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|]. exact A5.
    - intros y Hy.
      destruct (Hcs1 y Hy) as [v [w [Q1 [Q2 Q3]]]].
      destruct (Hcs2 y Hy) as [v' [w' [R1 [R2 R3]]]].
      destruct Hy as [ty Hty].
      destruct (sdn_cs_sk y ty Hty) as [v0 [w0 [v0' [w0' [A1 [A2 [A3 [A4 A5]]]]]]]].
      rewrite Q1 in A1. injection A1 as <-. rewrite Q2 in A2. injection A2 as <-.
      rewrite R1 in A3. injection A3 as <-. rewrite R2 in A4. injection A4 as <-.
      exists w, w'. split; [exact Q3|]. split; [exact R3|]. exact A5.
  Qed.
  End CounitDh.

  Lemma sdn_cs_main :
    exists dh,
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh /\
      forall s,
        Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
          Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M
          (Spec.delta_trans.dto_trans dh)
        = Spec.sigma_trans.str_ok s ->
        exists c1 c2,
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
            PresS2_eq_dec
            (Spec.sigma_trans.sto_trans s) (Spec.sd_counit.sdo_trans k2)
          = inl c1 /\
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
            (Spec.sd_counit.sdo_trans k1) h
          = inl c2 /\
          tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
  Proof.
    destruct sdn_cs_dh as [dh Hd]. exists dh. split; [exact Hd|].
    intros s Hs. exact (sdn_cs_comps dh s Hd Hs).
  Qed.
End CounitSquare.

(* The counit square, from the four gaps G1, G6, G7, G8. *)
Lemma sd_counit_natural_from :
  Proofs.sd_gaps.sdg_dt_finishes ->
  Proofs.sd_gaps.sdg_trans_sort ->
  Proofs.sd_gaps.sdg_reprT_sort ->
  Proofs.sd_gaps.sdg_counit_ty ->
  Spec.sd_natural.sd_counit_natural.
Proof.
  intros G1 G6 G7 G8. unfold Spec.sd_natural.sd_counit_natural.
  intros. eapply sdn_cs_main; eassumption.
Qed.
Print Assumptions sd_counit_natural_from.
