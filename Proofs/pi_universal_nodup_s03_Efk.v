(* Piece pi-universal-nodup: the fk case of part E
   of step pun_step_flat_valid (see Proofs/pi_universal_nodup_s03.v,
   s03_E, and Proofs/pi_universal_nodup_s03_cls.v, s03_resp_of_cases).
   Proved as s03_E_fk at the end of this file. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete
  Spec.base_transform Spec.base_transform_check Spec.delta_inst Spec.delta_inst_valid
  Spec.base_term Spec.base_saturate Spec.base_mapping Spec.base_schema
  Spec.base_instance Spec.base_talg Spec.base_term_type Spec.pi_fk_path_comp Spec.pi_repr
  Proofs.pi_universal Proofs.pi_apply_all_sorted Proofs.base_term_type
  Proofs.delta_inst_valid Proofs.delta_comp_nested_finishes Proofs.base_saturate
  Proofs.base_saturate_correct Proofs.base_saturate_roundtrip
  Proofs.pi_universal_nodup_s03_cls Proofs.pi_universal_nodup_s02_lemmas
  Spec.pi_fk_sound Spec.pi_rows_tf_valid Spec.pi_inst
  Proofs.pi_universal_nodup_s01 Proofs.pi_fk_path_comp_reduce
  Proofs.pi_universal_nodup_base Proofs.pi_rows_tf_valid Proofs.sd_nat_gap_unit_en
  Proofs.pi_inst Proofs.pi_fk_path_comp_long Proofs.pi_universal_nodup_s08
  Proofs.pi_universal_nodup_s09_lemmas Proofs.pi_universal_nodup_yon1
  Proofs.ytab_nf_compose_b Proofs.pi_universal_nodup_s07
  Proofs.pi_values_complete Proofs.pi_fk_target_sound.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden".

(* Helpers. *)

(* Delta's path_end and pfc_path_end are the same function. *)
Lemma s03fk_path_end_pfc {V Ty En Sym Fk Att Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (T : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (e : En) (p : list Fk) :
  Spec.delta_inst_valid.path_end End Fkd T e p
  = Spec.pi_fk_path_comp.pfc_path_end End Fkd T e p.
Proof.
  revert e. induction p as [|k p IH]; intro e; cbn; [reflexivity|].
  destruct (Spec.base_saturate.key_lookup Fkd k (Spec.base_schema.sch_fks T))
    as [[e0 e1]|]; [|reflexivity].
  destruct (End e0 e); [apply IH|reflexivity].
Qed.

(* The row of a path applied to a term is the tables' path from the
   term's row. *)
Lemma s03fk_nf_path {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (p : list Fk) : forall (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) x y,
  Spec.base_talg.talg_nf Fkd Gend T u = Some x ->
  Spec.delta_inst_valid.tables_path Fkd T p x = Some y ->
  Spec.base_talg.talg_nf Fkd Gend T (Spec.pi_repr.fk_path p u) = Some y.
Proof.
  induction p as [|k p IH]; intros u x y Hu Hp; cbn in Hp |- *.
  - injection Hp as <-. exact Hu.
  - destruct (Spec.base_saturate.sat_fk Fkd T k x) as [z|] eqn:Hz; [|discriminate].
    unfold Spec.pi_repr.fk_path in IH |- *. cbn.
    apply (IH (Spec.base_term.t_fk k u) z y); [|exact Hp].
    cbn. rewrite Hu. exact Hz.
Qed.

(* More helpers. *)

(* sat_nf version of s03fk_nf_path (a copy of s06_fkeqs' fk6_sat_nf_path). *)
Lemma s03fk_satnf_path {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (p : list Fk) : forall (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) x y,
  Spec.base_saturate_correct.sat_nf Fkd Gend T u = Some x ->
  Spec.delta_inst_valid.tables_path Fkd T p x = Some y ->
  Spec.base_saturate_correct.sat_nf Fkd Gend T (Spec.pi_repr.fk_path p u) = Some y.
Proof.
  induction p as [|k p IH]; intros u x y Hu Hp; cbn in Hp |- *.
  - injection Hp as <-. exact Hu.
  - destruct (Spec.base_saturate.sat_fk Fkd T k x) as [z|] eqn:Hz; [|discriminate].
    unfold Spec.pi_repr.fk_path in IH |- *. cbn.
    apply (IH (Spec.base_term.t_fk k u) z y); [|exact Hp].
    cbn. rewrite Hu. exact Hz.
Qed.

(* Shifting the generator along p is the path p from the generator. *)
Lemma s03fk_shift_gen {V Ty Sym Fk2 Att2 Obj : Type} (p : list Fk2) (g : unit) :
  fold_right (Spec.pi_inst.pi_shift V Ty Sym Fk2 Att2 Obj)
    (Spec.base_term.t_gen g) p
  = Spec.pi_repr.fk_path p
      (Spec.base_term.t_gen g : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj).
Proof.
  induction p as [|k p IH]; [reflexivity|].
  cbn [fold_right]. rewrite IH.
  rewrite Proofs.pi_universal_nodup_s07.pun_s07_shift_path. reflexivity.
Qed.

Section S03Efk.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable fk_var : V.
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
Variable dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Variable fuelJ : nat.
Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
Variable DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj.
Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ
               (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
               (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
               Gen Sk Obj.

Local Abbreviation SETTING := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o).
Local Abbreviation SETJ := (Spec.pi_universal.pu_setting_J
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ JP JT JA DJ).
Local Abbreviation HOMV := (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec
    IP o JP h).
Local Abbreviation FLAT := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ) h).
Local Abbreviation FGEN := (Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h JT).
Local Abbreviation eqP := (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En1_eq_dec IP).
Local Abbreviation BIE := (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1
    (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj).
Local Abbreviation DFK := (Spec.delta_inst.delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 GenJ SkJ Obj Fk1_eq_dec Fk2_eq_dec).
Local Abbreviation Rd := (Spec.pi_universal.pu_row_eq_dec En1_eq_dec).
Local Abbreviation Yd := (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec).

Hypothesis Henum : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum.
Hypothesis Hset : SETTING.
Hypothesis Hn1 : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
Hypothesis Hn2 : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
Hypothesis HJ : SETJ.
Hypothesis Hh : HOMV.
Hypothesis Hf : FLAT = Spec.pi_universal.pu_ok f.

(* The fk case, exactly as s03_resp_of_cases wants it. *)
Definition s03_fk_case : Prop :=
  forall r en k e2 r',
    In (r, en) (Spec.delta_inst.dlo_rows DJ) ->
    In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src M) en) ->
    DFK M JT k r = Spec.delta_inst.dl_ok r' ->
    exists l r0, Spec.base_transform_check.tfc_images Rd Yd f
                   (BIE (Spec.base_term.t_fk k (Spec.base_term.t_gen r))
                        (Spec.base_term.t_gen r')) l r0 /\ eqP l r0.

(* The core comparison: rows given explicitly, images u and u'. *)
Definition s03_fk_core : Prop :=
  forall en x k e2 q p y u u',
    In ((en, x), en) (Spec.delta_inst.dlo_rows DJ) ->
    In (k, e2) (Spec.base_saturate.fks_from En1_eq_dec Fk1_eq_dec
                  (Spec.base_mapping.map_src M) en) ->
    Spec.base_mapping.map_fk_img Fk1_eq_dec M k = Some (q, p) ->
    Spec.delta_inst_valid.tables_path Fk2_eq_dec JT p x = Some y ->
    In ((e2, y), e2) (Spec.delta_inst.dlo_rows DJ) ->
    FGEN (en, x) = Spec.pi_universal.pu_ok u ->
    FGEN (e2, y) = Spec.pi_universal.pu_ok u' ->
    eqP (Spec.base_term.t_fk k u) u'.

(* An entry of Delta_M(J)'s rows has its generator's image under f. *)
Lemma s03fk_img r en :
  In (r, en) (Spec.delta_inst.dlo_rows DJ) ->
  exists u, FGEN r = Spec.pi_universal.pu_ok u /\
    Spec.base_transform.tf_gen_img Rd f r = Some u.
Proof.
  intro Hin.
  assert (HD := HJ). destruct HD as (_&_&_&_&_&HD).
  assert (Hfst : forall r0 e0,
             In (r0, e0) (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) ->
             fst r0 = e0)
    by exact (Proofs.pi_apply_all_sorted.paas_delta_gens V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA DJ HD).
  assert (Hg : Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)
               = Spec.delta_inst.dlo_rows DJ).
  { unfold Spec.delta_inst.delta_inst in HD.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e1 [E1 H3]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E2 H4]].
    cbv beta zeta in H4. injection H4 as <-. reflexivity. }
  assert (Hm : Spec.base_term_type.maps_to
                 (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)) r en).
  { apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _ Rd _ _ _
                   (fun k0 v1 v2 H1 H2 => eq_trans (eq_sym (Hfst _ _ H1)) (Hfst _ _ H2)))).
    rewrite Hg. exact Hin. }
  exact (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
           Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f r en Hf Hm).
Qed.

(* The fk case from the core: r' is the generator (e2, y) of Delta_M(J),
   y the J row along M's path for k (delta_inst_fks_land / _fks). *)
Lemma s03fk_of_core : s03_fk_core -> s03_fk_case.
Proof.
  intros Hcore r en k e2 r' Hin Hfk HDF.
  assert (HD := HJ). destruct HD as (HschJ&_&_&HSJ&HJA&HD).
  assert (HS0 : Spec.base_saturate.saturate En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ
                  (Spec.base_mapping.map_dst M) (Spec.base_collage.inst_collage JP)
                = Spec.base_saturate.run_ok JT).
  { unfold Spec.base_saturate.saturate_inst in HSJ. rewrite HschJ in HSJ. exact HSJ. }
  assert (HM := Hset). destruct HM as (HSs & _ & _ & HW & _).
  pose proof HW as HW'.
  destruct HW' as (_ & _ & _ & _ & _ & _ & _ & _ & W9).
  destruct HSs as (_ & HKF & HKA & _ & D5 & _).
  assert (W2 : forall k0 e e',
            In (k0, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            In e' (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    exact (proj1 (D5 k0 e e' (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0))). }
  assert (F : forall k0 e e',
            In (k0, (e, e')) (Spec.base_saturate.first_keys Fk1_eq_dec
                       (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M))) ->
            exists f f' q p,
              Spec.base_mapping.map_en_img En1_eq_dec M e = Some f
              /\ Spec.base_mapping.map_en_img En1_eq_dec M e' = Some f'
              /\ Spec.base_mapping.map_fk_img Fk1_eq_dec M k0 = Some (q, p)
              /\ Spec.delta_inst_valid.path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) f p = Some f').
  { intros k0 e e' Hin0.
    pose proof (Proofs.base_saturate.first_keys_key _ _ _ _ _ _ Hin0) as Hk0.
    assert (Hhk : Spec.base_term_type.has_key
                   (Spec.base_schema.sch_fks (Spec.base_mapping.map_src M)) k0)
      by (exists (e, e'); exact (Proofs.delta_inst_valid.key_lookup_In _ _ _ _ Hk0)).
    destruct (Proofs.delta_comp_nested_finishes.dcn_has_key_assoc Fk1_eq_dec _ k0
                (W9 k0 Hhk)) as [[q p] Hq].
    destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M HW
      (Spec.base_mapping.map_dst M)
      (fun _ _ => iff_refl _) k0 e e' q p Hk0 Hq) as (Hq0 & (f' & Hf' & Hpe) & _).
    exists q, f', q, p. split; [exact Hq0|]. split; [exact Hf'|].
    split; [exact Hq|exact Hpe]. }
  destruct (Proofs.delta_inst_valid.delta_inst_fks_land_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ (Spec.base_collage.inst_collage JP) JT JA
    DJ r en e2 k HS0 HJA HD W2 F Hin Hfk)
    as (fl & r'' & Hfl & Hr'' & Hin'').
  destruct (Proofs.delta_inst_valid.delta_inst_fks_proof _ _ _ _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M JT JA DJ r en e2 k HD Hin Hfk)
    as (q & p & y & fl' & Hq & Hp & Hfl' & Hy).
  rewrite Hfl in Hfl'. injection Hfl' as <-.
  rewrite Hr'' in Hy. injection Hy as ->.
  destruct (Proofs.delta_inst_valid.delta_fk_spec _ _ _ _ _ _ _ _ _ _ _ _
    Fk1_eq_dec Fk2_eq_dec M JT k r r' HDF) as (q' & p' & y0 & e1 & Hq' & Hp' & Hk' & Hy0).
  rewrite Hq in Hq'. injection Hq' as E1 E2. subst q' p'.
  rewrite Hp in Hp'. injection Hp' as E3. subst y0.
  pose proof (Proofs.base_saturate_roundtrip.fks_from_sch _ _ En1_eq_dec Fk1_eq_dec
                _ _ _ _ Hfk) as Hk1.
  rewrite Hk1 in Hk'. injection Hk' as _ Ee.
  assert (Er : r' = (e2, y)).
  { destruct r' as [ra rb]. cbn in Ee, Hy0. rewrite <- Ee, Hy0. reflexivity. }
  subst r'.
  assert (Hen : fst r = en).
  { refine (Proofs.pi_apply_all_sorted.paas_delta_gens V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA DJ HD r en _).
    assert (Hg : Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ)
                 = Spec.delta_inst.dlo_rows DJ).
    { unfold Spec.delta_inst.delta_inst in HD.
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ HD) as [rows [Er H1]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [data [Ed H2]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H2) as [e7 [E7 H3]].
      destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H3) as [e9 [E9 H4]].
      cbv beta zeta in H4. injection H4 as <-. reflexivity. }
    rewrite Hg. exact Hin. }
  destruct r as [en0 x]. cbn [fst snd] in Hen, Hp. subst en0.
  destruct (s03fk_img _ _ Hin) as (u & Hu & Hiu).
  destruct (s03fk_img _ _ Hin'') as (u' & Hu' & Hiu').
  exists (Spec.base_term.t_fk k u), u'. split.
  - unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans.
    cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs Spec.base_transform.tf_apply].
    rewrite Hiu, Hiu'. split; reflexivity.
  - exact (Hcore en x k e2 q p y u u' Hin Hfk Hq Hp Hin'' Hu Hu').
Qed.

(* Reading h^b at a generator r: the row a of Pi_M(I) that h sends r's J
   row to, its part P and element alpha, y(t)'s generator row xg, and
   alpha's image of (fst r, xg). *)
Lemma s03fk_fgen_inv r u :
  FGEN r = Spec.pi_universal.pu_ok u ->
  exists a P alpha xg,
    Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec o h JT (snd r) = Spec.pi_universal.pu_ok a
    /\ Spec.pi_universal.pu_part En2_eq_dec o (fst a) = Some P
    /\ nth_error (Spec.pi_inst.pp_elems P) (snd a) = Some alpha
    /\ Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
         (Spec.pi_inst.pp_ytab P) tt = Some xg
    /\ Spec.base_transform.tf_gen_img Rd (Spec.pi_inst.pe_tf alpha) (fst r, xg)
       = Some u.
Proof.
  unfold Spec.pi_universal.pu_flat_gen, Spec.pi_universal.pu_bind.
  destruct (Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec o h JT (snd r)) as [a|w] eqn:E1; [|discriminate].
  destruct (Spec.pi_universal.pu_part En2_eq_dec o (fst a)) as [P|] eqn:E2; [|discriminate].
  destruct (nth_error (Spec.pi_inst.pp_elems P) (snd a)) as [alpha|] eqn:E3; [|discriminate].
  destruct (Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
              (Spec.pi_inst.pp_ytab P) tt) as [xg|] eqn:E4; [|discriminate].
  destruct (Spec.base_transform.tf_gen_img Rd (Spec.pi_inst.pe_tf alpha) (fst r, xg))
    as [u0|] eqn:E; [|discriminate].
  intro H. injection H as <-.
  exists a, P, alpha, xg. repeat split; first [reflexivity | assumption].
Qed.

(* Step (A): a row (en,x) of Delta_M(J) has x a row of J at M(en), and
   h sends x to a row of Pi_M(I) of entity M(en). *)
Lemma s03fk_rowA en x :
  In ((en, x), en) (Spec.delta_inst.dlo_rows DJ) ->
  exists t, Spec.base_mapping.map_en_img En1_eq_dec M en = Some t
    /\ In x (Spec.base_saturate.sat_en En2_eq_dec JT t)
    /\ exists a al,
      Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec o h JT x = Spec.pi_universal.pu_ok a
      /\ fst a = t /\ Spec.pi_universal.pu_row En2_eq_dec o a = Some al.
Proof.
  intro Hin. pose proof HJ as (HJs & HwfJ & _ & _ & _ & HD).
  apply (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)) in Hin.
  destruct Hin as (Hen & en2 & x' & Himg & Hx & E).
  injection E as <-.
  exists en2. split; [exact Himg|]. split; [exact Hx|].
  eapply Proofs.pi_universal_nodup_s02_lemmas.s02_eval_row_x; eassumption.
Qed.


Local Abbreviation PFS r u :=
  (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o fk_var r u).
Local Abbreviation PUE u :=
  (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
     SkJ_eq_dec o h u).

(* Copy of s05_bridge_fk. *)
Lemma s03fk_bridge_fk r (k : Fk2)
    (a : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
    (b : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) :
  (forall r', PFS r a = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r') ->
              PUE b = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r')) ->
  forall r', PFS r (Spec.base_term.t_fk k a)
               = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r') ->
             PUE (Spec.base_term.t_fk k b)
               = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r').
Proof.
  intros IH r' E. simpl in E |- *.
  destruct (PFS r a) as [[r0|v]|w] eqn:Ea; try discriminate.
  rewrite (IH r0 eq_refl).
  destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0
              (Spec.pi_inst.po_fks o)) as [l|]; [|discriminate].
  destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k l) as [r1|]; [|discriminate].
  injection E as ->. reflexivity.
Qed.

(* s05_bridge_path for any J term b in place of a generator. *)
Lemma s03fk_bridge (b : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) r :
  PUE b = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r) ->
  forall (p : list Fk2) r',
    PFS r (Spec.pi_repr.fk_path p (Spec.base_term.t_var fk_var))
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r') ->
    PUE (Spec.pi_repr.fk_path p b)
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r').
Proof.
  intros Hb p. induction p as [|k p IH] using rev_ind; intros r' E.
  - simpl in E |- *.
    destruct (V_eq_dec fk_var fk_var) as [_|n]; [|exfalso; exact (n eq_refl)].
    injection E as E. subst r'. exact Hb.
  - unfold Spec.pi_repr.fk_path in E |- *. rewrite fold_left_app in E |- *.
    simpl in E |- *.
    exact (s03fk_bridge_fk r k _ _ IH r' E).
Qed.

(* Copy of s05_path_fks. *)
Lemma s03fk_path_fks (p : list Fk2) :
  Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec fk_var
    (Spec.pi_repr.fk_path p
       (Spec.base_term.t_var fk_var : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj))
  = Some p.
Proof.
  induction p as [|k p IH] using rev_ind.
  - simpl. destruct (V_eq_dec fk_var fk_var) as [_|n]; [reflexivity|exfalso; exact (n eq_refl)].
  - unfold Spec.pi_repr.fk_path in *. rewrite fold_left_app. simpl.
    rewrite IH. reflexivity.
Qed.

Lemma s03_fk_core_proof : s03_fk_core.
Proof.
  intros en x k e2 q p y u u' Hin Hfk Hq Hp Hin2 Hu Hu'.
  destruct (s03fk_fgen_inv _ _ Hu) as (a & P & alpha & xg & Ea & HPa & Hal & Hxg & Hug).
  destruct (s03fk_fgen_inv _ _ Hu') as (a' & P' & beta & xg' & Ea' & HPa' & Hbe & Hxg' & Hug').
  cbn [fst snd] in Ea, Ea', Hug, Hug'.
  destruct (s03fk_rowA _ _ Hin) as (t & Hmt & Hx & a0 & al0 & Ea0 & Ht & _).
  rewrite Ea in Ea0. injection Ea0 as <-.
  destruct a as [t0 j]. cbn [fst snd] in Ht, HPa, Hal. subst t0.
  pose proof HJ as (HJsch & HJwf & HdR & HSat & HJA & HD).
  pose proof Hset as (HSs & HSd & Hts & HW & Hre & Hsch & Hiw & HdI & HdY & Hpi).
  (* mapping facts *)
  pose proof (Proofs.base_saturate_roundtrip.fks_from_sch _ _ En1_eq_dec Fk1_eq_dec
                _ _ _ _ Hfk) as Hk1.
  destruct (Proofs.delta_comp_nested_finishes.dcn_land En1_eq_dec Fk1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec java_tys obj_test fk_var M HW
      (Spec.base_mapping.map_dst M)
      (fun _ _ => iff_refl _) k en e2 q p Hk1 Hq) as (Hq0 & (t2 & Hmt2 & Hpe) & _).
  rewrite Hmt in Hq0. injection Hq0 as <-.
  assert (Hpe' : Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t p = Some t2).
  { rewrite <- s03fk_path_end_pfc. exact Hpe. }
  assert (Hfe : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t p = Some t2).
  { rewrite <- Proofs.ytab_nf_compose_b.yb_pend. exact Hpe'. }
  (* (B) the J side *)
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_sat_presents java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdR HSat) as Hpr.
  destruct (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_row_path V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec M JP JT x t
              HJsch Hpr Hx) as (rx & Hrx & Hpath).
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_path_fk_path V Ty Sym En1 Fk1 Att1 En2
                Fk2 Att2 GenJ SkJ Obj En2_eq_dec Fk2_eq_dec M JP p rx t t2 Hpath Hfe)
    as Hpath2.
  destruct Hpr as (HN & HR & HC & HU & _).
  destruct (HC t rx (Proofs.pi_universal_nodup_yon1.pyo_path_en V Ty Sym En1 Fk1 Att1 En2
              Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JP HJsch rx t Hpath))
    as (x1 & r1 & N1 & In1 & P1).
  destruct (Proofs.pi_universal_nodup_s07.pun_s07_sat_repr_in JT x rx Hrx) as (ex & Inx).
  pose proof (HU x x1 ex t rx r1 Inx In1 P1) as E1. subst x1.
  pose proof (s03fk_satnf_path Fk2_eq_dec GenJ_eq_dec JT p rx x y N1 Hp) as N2.
  destruct (HC t2 _ (Proofs.pi_universal_nodup_yon1.pyo_path_en V Ty Sym En1 Fk1 Att1 En2
              Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JP HJsch _ t2 Hpath2))
    as (y1 & ry & N3 & In3 & P3).
  rewrite N2 in N3. injection N3 as <-.
  assert (Hry : Spec.base_saturate.sat_repr JT y = Some ry).
  { unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN In3). reflexivity. }
  pose proof (Proofs.pi_universal_nodup_yon1.pyo_provable_eq_with V Ty Sym En2 Fk2 Att2
                GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP java_tys obj_test
                _ _ P3) as Heq.
  (* evaluation *)
  assert (Erx : PUE rx = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t, j))).
  { unfold Spec.pi_universal.pu_eval_row in Ea. rewrite Hrx in Ea.
    destruct (PUE rx) as [[r0|v]|w]; try discriminate Ea.
    injection Ea as ->. reflexivity. }
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_reach_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o fk_var
              (Spec.pi_repr.fk_path p (Spec.base_term.t_var fk_var)) Hpi HdY Hn1
              p t j P alpha t2 HPa Hal (s03fk_path_fks p) Hpe')
    as (j2 & P2 & beta2 & Hev & HP2 & Hb2 & HF).
  pose proof (s03fk_bridge rx (t, j) Erx p (t2, j2) Hev) as Hue.
  destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step V Ty Sym En1 Fk1 Att1
              En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY
              fuel size M IP o dJ fuelJ JP JT JA DJ h _ _ Henum Hset Hn1 Hn2 HJ Hh Heq)
    as (va & vb & Hva & Hvb & Hab).
  rewrite Hue in Hva. injection Hva as <-.
  destruct vb as [rb|ub]; cbn in Hab; [|destruct Hab]. subst rb.
  assert (Ea2 : a' = (t2, j2)).
  { unfold Spec.pi_universal.pu_eval_row in Ea'. rewrite Hry, Hvb in Ea'.
    injection Ea' as <-. reflexivity. }
  subst a'. cbn [fst snd] in HPa', Hbe.
  pose proof (eq_trans (eq_sym HPa') HP2) as EP. injection EP as <-.
  rewrite Hbe in Hb2. injection Hb2 as <-.
  (* (C) parts, y-tables and Delta_M(y t) *)
  assert (HIT : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
  { pose proof Hpi as Hpi'. unfold Spec.pi_inst.pi_inst in Hpi'.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                Gen_eq_dec dI fuel IP) as [IT|w] eqn:Hs;
      [exists IT; reflexivity | discriminate Hpi']. }
  destruct HIT as [IT HIT].
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HPa)
    as (_ & HPin & HRT & YA & HDP).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t2 P' Hpi HP2)
    as (_ & HPin' & HRT' & YA' & HDP').
  destruct (Proofs.pi_universal_nodup_s08.repr_first En2_eq_dec Fk2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec (Spec.base_mapping.map_dst M) tt t dY fuel
              (Spec.pi_inst.pp_ytab P) HRT) as (G0 & R0 & I0).
  destruct (Proofs.pi_universal_nodup_s08.repr_first En2_eq_dec Fk2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec (Spec.base_mapping.map_dst M) tt t2 dY fuel
              (Spec.pi_inst.pp_ytab P') HRT') as (G0' & R0' & I0').
  rewrite G0 in Hxg. injection Hxg as <-.
  rewrite G0' in Hxg'. injection Hxg' as <-.
  assert (He2 : In e2 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { exact (proj1 (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) Hin2)). }
  assert (Hen : In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
  { exact (proj1 (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) Hin)). }
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_delta_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ HDP) as (_ & HgrP & HddP).
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_delta_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ HDP') as (_ & HgrP' & _).
  assert (HrowP : In ((en, 0), en) (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P))).
  { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDP)).
    split; [exact Hen|]. exists t, 0. split; [exact Hmt|]. split; [|reflexivity].
    exact (Proofs.pi_universal_nodup_s02_lemmas.s02_rows_en En2_eq_dec _ _ _ _ I0). }
  assert (HgP' : In ((e2, 0), e2) (Spec.base_instance.inst_gens
                    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P')))).
  { rewrite HgrP'.
    apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDP')).
    split; [exact He2|]. exists t2, 0. split; [exact Hmt2|]. split; [|reflexivity].
    exact (Proofs.pi_universal_nodup_s02_lemmas.s02_rows_en En2_eq_dec _ _ _ _ I0'). }
  pose proof (nth_error_In _ _ Hal) as Hain.
  pose proof (nth_error_In _ _ Hbe) as Hbin.
  (* (D) beta at (e2, 0) is alpha at (e2, z) *)
  destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P' beta
              (e2, 0) e2 HIT Hpi HPin' Hbin HgP')
    as (ib & ub & Kb & _ & Rb & Gb).
  destruct (Proofs.pi_fk_path_comp_long.pfl_forall2_key _
              (Proofs.pi_fk_path_comp_reduce.pfc_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj En1_eq_dec Fk2_eq_dec P P' p alpha)
              (fun gp ri H => proj1 H) _ _ _ _ HF Kb)
    as (gp & _ & Egp & _ & z & Hz & Ka).
  rewrite Egp in Hz, Ka. cbn [fst snd] in Hz, Ka.
  pose proof (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ Ka) as Ka_in.
  assert (Hzk : In (e2, z) (map fst (Spec.base_instance.inst_gens
                   (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))))).
  { rewrite <- (Proofs.pi_fk_path_comp_reduce.pfc_elem_keys V Ty Sym En1 Fk1 Att1 En2 Fk2
                  Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
                  alpha Hpi HPin Hain).
    exact (in_map fst _ _ Ka_in). }
  apply in_map_iff in Hzk. destruct Hzk as ([rz ez] & Erz & Hzg). cbn [fst] in Erz. subst rz.
  destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P alpha
              (e2, z) ez HIT Hpi HPin Hain Hzg)
    as (ia & ua & Ka2 & _ & Ra & Ga).
  rewrite Ka in Ka2. injection Ka2 as <-.
  rewrite Rb in Ra. injection Ra as <-.
  assert (Eu' : u' = ub).
  { assert (Hug2 : Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                     (Spec.pi_inst.pe_tf beta) (e2, 0) = Some u') by exact Hug'.
    rewrite Gb in Hug2. injection Hug2 as <-. reflexivity. }
  subst u'.
  (* (E) the equation fk(en, 0) = (e2, z) of Delta_M(y t) *)
  destruct (HddP _ _ HrowP) as (dd & Hdd1 & Hdd2).
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_row_fk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              Hdd1 Hfk) as (y0 & Hy0 & Heqin).
  destruct (Proofs.delta_inst_valid.delta_fk_spec _ _ _ _ _ _ _ _ _ _ _ _
              Fk1_eq_dec Fk2_eq_dec M _ k (en, 0) y0 Hy0)
    as (q'' & p'' & z0 & e1 & Hq'' & Hp'' & Hk'' & Hz0).
  rewrite Hq in Hq''. injection Hq'' as <- <-.
  rewrite Hk1 in Hk''. injection Hk'' as _ Ee.
  destruct y0 as [ya yb]. cbn [fst snd] in Ee, Hz0, Hp''. subst ya yb.
  assert (Ez : z = z0).
  { unfold Spec.pi_fk_path_comp.pfc_path_row in Hz. rewrite R0' in Hz.
    unfold Spec.pi_fk_path_comp.pfc_shift in Hz. rewrite s03fk_shift_gen in Hz.
    rewrite (s03fk_nf_path Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec _ p
               (Spec.base_term.t_gen tt) 0 z0 G0 Hp'') in Hz.
    injection Hz as <-. reflexivity. }
  subst z0.
  destruct (Proofs.pi_rows_tf_valid.pi_rows_tf_valid_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
              Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o P alpha
              Hset HPin Hain) as (Hsrc & _ & _ & _ & Hresp).
  destruct (Hresp _ ltac:(rewrite Hsrc; exact (Hdd2 _ Heqin))) as (l & r0 & (Hl & Hr) & HeqI).
  assert (Hug2 : Spec.base_transform.tf_gen_img (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                   (Spec.pi_inst.pe_tf alpha) (en, 0) = Some u) by exact Hug.
  unfold Spec.base_transform_check.tfc_trans in Hl, Hr.
  cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs
       Spec.base_transform.tf_apply] in Hl, Hr.
  rewrite Hug2 in Hl. rewrite Ga in Hr.
  injection Hl as <-. injection Hr as <-.
  exact (Proofs.pi_universal_nodup_base.pun_eqI_pic V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o _ _ Hset HeqI).
Qed.

End S03Efk.

(* The fk case of part E, at top level: binders and hypotheses copied
   word for word from s03_E (Proofs/pi_universal_nodup_s03.v). *)
Lemma s03_E_fk :
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat)
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (h : Spec.pi_universal.pu_hom En2 GenJ SkJ
             (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
      (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
             Gen Sk Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP) h ->
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ)) h = Spec.pi_universal.pu_ok f ->
    s03_fk_case V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec M IP JT DJ f.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf.
  exact (s03fk_of_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
           java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
           Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
           dJ fuelJ JP JT JA DJ h f Hset HJ Hf
           (s03_fk_core_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
              Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP
              o dJ fuelJ JP JT JA DJ h Henum Hset Hn1 Hn2 HJ Hh)).
Qed.


Print Assumptions s03fk_img.
Print Assumptions s03fk_of_core.
Print Assumptions s03fk_fgen_inv.
Print Assumptions s03fk_path_end_pfc.
Print Assumptions s03fk_nf_path.
Print Assumptions s03fk_rowA.
Print Assumptions s03fk_satnf_path.
Print Assumptions s03fk_shift_gen.
Print Assumptions s03_fk_core_proof.
Print Assumptions s03_E_fk.
