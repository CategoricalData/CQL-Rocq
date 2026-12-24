(* sd-natural, step g6p.
   Target: sdnl_gap_trans_sort_w, the G6L gap with its conclusion read as
   Spec.pi_universal.pu_sort_with... (tf_dst t) [] b = Some srt (the lits
   reading, as in the other lits gaps).  Statement copied from
   Proofs/sd_nat_lits_gaps.v (sdnl_gap_trans_sort) with only that conclusion
   changed.

   Proved: sdnl_gap_trans_sort_w_proof at the end.
   Route: g6p_transport, a port of Proofs.prov_eq_transform_cong.transport to
   the declared theory (pi_declare Ci L, L the accepted values of b), with
   the external-value case carried by g6p_src_rej (a source value CQL would
   not declare is a value of a target equation, from tf_respects_eqs).
   It covers both inl and inr sorts, so sdulft_B_sort is not needed. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_transform Spec.base_instance Spec.base_collage Spec.base_schema
  Spec.base_typeside Spec.base_sig Spec.sd_natural_lits Spec.pi_universal
  Spec.base_transform_check Spec.sigma_types_iff Spec.base_decide_free
  Spec.pi_inst Spec.declare_monotone.
From CqlCoq Require Import Proofs.prov_eq_transform_cong
  Proofs.map_trans_respects_tables.
From CqlCoq Require Proofs.declare_monotone Proofs.sd_univ_lits_fs_tail.

Set Warnings "-register-all".

Section G6P.

Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
Context {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
        {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
        {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
        {Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}}
        {Att_eq_dec : forall x y : Att, {x = y} + {x <> y}}
        {Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}}
        {Sk1_eq_dec : forall x y : Sk1, {x = y} + {x <> y}}
        {Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}}
        {Sk2_eq_dec : forall x y : Sk2, {x = y} + {x <> y}}
        {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
        {En_eq_dec : forall x y : En, {x = y} + {x <> y}}.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
Variable hsch : inst_sch (tf_src T) = inst_sch (tf_dst T).
Variable Hgs : forall g en v,
  Spec.base_term_type.maps_to (inst_gens (tf_src T)) g en ->
  tf_gen_img Gen1_eq_dec T g = Some v ->
  pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (tf_dst T) [] v
  = Some (inr en).
Variable Hss : forall s ty v,
  Spec.base_term_type.maps_to (inst_sks (tf_src T)) s ty ->
  tf_sk_img Sk1_eq_dec T s = Some v ->
  pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (tf_dst T) [] v
  = Some (inl ty).
Variable Hrs : tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
  (pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
     Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (tf_dst T) []) T.

Local Abbreviation ks2 :=
  (@ks V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
     Att_eq_dec Obj_eq_dec En_eq_dec Gen2 Sk2 Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation lk2 :=
  (@lk Ty En Sym Fk Att Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
     Obj_eq_dec Gen2 Sk2 Gen2_eq_dec Sk2_eq_dec).
Local Abbreviation ks1 :=
  (@ks V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
     Att_eq_dec Obj_eq_dec En_eq_dec Gen1 Sk1 Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation Cd := (inst_collage (tf_src T)).
Local Abbreviation Ci := (inst_collage (tf_dst T)).
Local Abbreviation acc :=
  (pu_obj_accepted java_tys obj_test Ty_eq_dec (sig_sorts (col_sig Ci))).

(* the theory of Ci with L declared *)
Local Notation SL L := (kb_syms (col_theory (pi_declare Ci L))).

(* membership in the list of accepted values of ts *)
Lemma g6p_decl_in : forall (ts : list (term V Ty Sym Fk Att Gen2 Sk2 Obj)) p,
  In p (dm_declared java_tys obj_test Ty_eq_dec (tf_dst T) [] ts) ->
  acc p = true.
Proof.
  intros ts p H. unfold dm_declared, pu_term_values in H. simpl in H.
  apply filter_In in H. exact (proj2 H).
Qed.

(* a sort found in a theory declared from ts: the rejected values of w are
   values of Ci's own equations *)
Lemma g6p_rej_aux : forall ts w c s,
  ks2
    (kb_syms (pu_th_with java_tys obj_test Ty_eq_dec (tf_dst T) [] ts)) c w
    = Some s ->
  forall p, In p (term_objs w) -> acc p = false -> In p (objs_of Ci).
Proof.
  intros ts w c s H [o ty] Hin Hrej.
  destruct (ks_objs_in _ _ _ w c s H o ty Hin) as [e He].
  rewrite Proofs.declare_monotone.dm_pu_th in He.
  change (lk2 (h_obj Ty Sym Fk Att Gen2 Sk2 Obj o ty)
    (kb_syms (col_to_kb (pi_declare Ci
       (dm_declared java_tys obj_test Ty_eq_dec (tf_dst T) [] ts)))) = Some e) in He.
  apply lk_obj_out in He. destruct He as [_ He].
  apply colobjs_wv in He. destruct He as [He|He]; [exact He|].
  pose proof (g6p_decl_in ts _ He) as Ha. rewrite Ha in Hrej. discriminate.
Qed.

Lemma g6p_sortw_rej : forall u s,
  pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (tf_dst T) [] u
  = Some s ->
  forall p, In p (term_objs u) -> acc p = false -> In p (objs_of Ci).
Proof.
  intros u s H p Hin Hrej. exact (g6p_rej_aux [u] u [] s H p Hin Hrej).
Qed.

Lemma g6p_sortw_L : forall u s L,
  pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (tf_dst T) [] u
  = Some s ->
  (forall p, In p (term_objs u) -> In p (objs_of Ci) \/ In p L) ->
  ks2 (SL L) [] u = Some s.
Proof.
  intros u s L H Ho. unfold pu_sort_with in H.
  rewrite Proofs.declare_monotone.dm_pu_th in H.
  exact (ks_wv_restrict Ci _ L [] u s H Ho).
Qed.

(* every value of Cd's equations that CQL would not declare is a value
   of Ci's equations *)
Lemma g6p_src_rej : forall p, In p (objs_of Cd) -> acc p = false ->
  In p (objs_of Ci).
Proof.
  intros [o ty] Hin Hrej. unfold objs_of in Hin.
  apply in_flat_map in Hin as [e [He Hy]].
  subst. unfold inst_collage in He. simpl in He.
  apply in_app_iff in He as [He|He].
  - apply in_app_iff in He as [He|He]; apply in_map_iff in He as [se [<- Hse]].
    + unfold objs_of. apply in_flat_map. exists (sch_eq_to_col se). split.
      * unfold inst_collage. simpl. rewrite <- hsch. apply in_app_iff. left.
        apply in_app_iff. left.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *. rewrite !objs_sch_lift in Hy |- *. exact Hy.
    + unfold objs_of. apply in_flat_map. exists (ts_eq_to_col se). split.
      * unfold inst_collage. simpl. rewrite <- hsch. apply in_app_iff. left.
        apply in_app_iff. right.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *. rewrite !objs_ts_lift in Hy |- *. exact Hy.
  - apply in_map_iff in He as [ie [<- Hie]].
    destruct (Hrs ie Hie) as [l [r [[Hl Hr] Hp]]].
    unfold pu_eq_with in Hp.
    destruct (prov_ws Gen2_eq_dec Sk2_eq_dec _ _ _ _ Hp) as [s [Hsl Hsr]].
    simpl in Hy. apply in_app_iff in Hy as [Hy|Hy].
    + exact (g6p_rej_aux [l; r] l [] s Hsl (o, ty)
               (tf_objs T _ l Hl o ty Hy) Hrej).
    + exact (g6p_rej_aux [l; r] r [] s Hsr (o, ty)
               (tf_objs T _ r Hr o ty Hy) Hrej).
Qed.


Local Abbreviation lk1 :=
  (@lk Ty En Sym Fk Att Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
     Obj_eq_dec Gen1 Sk1 Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation tfa :=
  (@tf_args V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation kba1 :=
  (@kb_args V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
     Att_eq_dec Obj_eq_dec En_eq_dec Gen1 Sk1 Gen1_eq_dec Sk1_eq_dec).
Local Abbreviation kba2 :=
  (@kb_args V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
     Att_eq_dec Obj_eq_dec En_eq_dec Gen2 Sk2 Gen2_eq_dec Sk2_eq_dec).

Lemma g6p_sig : col_sig Cd = col_sig Ci.
Proof. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.
Lemma g6p_fks : col_fks Cd = col_fks Ci.
Proof. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.
Lemma g6p_atts : col_atts Cd = col_atts Ci.
Proof. unfold inst_collage. simpl. rewrite hsch. reflexivity. Qed.

Lemma g6p_Lsym : forall L f,
  lk1 (h_sym Ty Sym Fk Att Gen1 Sk1 Obj f) (kb_syms_of Cd)
  = lk2 (h_sym Ty Sym Fk Att Gen2 Sk2 Obj f) (kb_syms_of (pi_declare Ci L)).
Proof.
  intros L f.
  rewrite (lk_syms_sym Gen1_eq_dec Sk1_eq_dec Cd f),
    (lk_syms_sym Gen2_eq_dec Sk2_eq_dec (pi_declare Ci L) f).
  unfold pi_declare. cbn [col_sig]. rewrite g6p_sig. reflexivity.
Qed.

Lemma g6p_Lfk : forall L k,
  lk1 (h_fk Ty Sym Fk Att Gen1 Sk1 Obj k) (kb_syms_of Cd)
  = lk2 (h_fk Ty Sym Fk Att Gen2 Sk2 Obj k) (kb_syms_of (pi_declare Ci L)).
Proof.
  intros L k.
  rewrite (lk_syms_fk Gen1_eq_dec Sk1_eq_dec Cd k),
    (lk_syms_fk Gen2_eq_dec Sk2_eq_dec (pi_declare Ci L) k).
  unfold pi_declare. cbn [col_fks]. rewrite g6p_fks. reflexivity.
Qed.

Lemma g6p_Latt : forall L a,
  lk1 (h_att Ty Sym Fk Att Gen1 Sk1 Obj a) (kb_syms_of Cd)
  = lk2 (h_att Ty Sym Fk Att Gen2 Sk2 Obj a) (kb_syms_of (pi_declare Ci L)).
Proof.
  intros L a.
  rewrite (lk_syms_att Gen1_eq_dec Sk1_eq_dec Cd a),
    (lk_syms_att Gen2_eq_dec Sk2_eq_dec (pi_declare Ci L) a).
  unfold pi_declare. cbn [col_atts]. rewrite g6p_atts. reflexivity.
Qed.

Lemma g6p_transport : forall L t c s u,
  ks1 (kb_syms_of Cd) c t = Some s ->
  tf_apply Gen1_eq_dec Sk1_eq_dec T t = inl u ->
  (forall p, In p (term_objs u) -> acc p = false -> In p (objs_of Ci)) /\
  ((forall p, In p (term_objs u) -> In p (objs_of Ci) \/ In p L) ->
   ks2 (kb_syms_of (pi_declare Ci L)) c u = Some s).
Proof.
  intros L t.
  induction t as [x|f args IH|a u0 IH|k u0 IH|g|s0|o ty] using term_ind';
    intros c s u Hs Hu.
  - simpl in Hu. injection Hu as <-.
    split; [intros p Hp; destruct Hp | intros _; exact Hs].
  - rewrite tf_apply_sym in Hu.
    destruct (tfa T args) as [ys|e] eqn:Hys; [|discriminate].
    injection Hu as <-.
    rewrite ks_sym in Hs.
    destruct (lk1 (h_sym Ty Sym Fk Att Gen1 Sk1 Obj f) (kb_syms_of Cd))
      as [[ss r]|] eqn:El; [|discriminate].
    destruct (kba1 (kb_syms_of Cd) c args ss) eqn:E; [|discriminate].
    injection Hs as <-.
    assert (Ha : forall args, Forall (fun t0 => forall c s u,
        ks1 (kb_syms_of Cd) c t0 = Some s ->
        tf_apply Gen1_eq_dec Sk1_eq_dec T t0 = inl u ->
        (forall p, In p (term_objs u) -> acc p = false -> In p (objs_of Ci)) /\
        ((forall p, In p (term_objs u) -> In p (objs_of Ci) \/ In p L) ->
         ks2 (kb_syms_of (pi_declare Ci L)) c u = Some s)) args ->
      forall ss ys, kba1 (kb_syms_of Cd) c args ss = true ->
      tfa T args = inl ys ->
      (forall p, In p (flat_map term_objs ys) -> acc p = false -> In p (objs_of Ci)) /\
      ((forall p, In p (flat_map term_objs ys) -> In p (objs_of Ci) \/ In p L) ->
       kba2 (kb_syms_of (pi_declare Ci L)) c ys ss = true)).
    { clear. intros args0. induction args0 as [|a rest IHa]; intros IH0 ss0 ys0 E0 Hy.
      - rewrite tf_args_nil in Hy. injection Hy as <-.
        split; [intros p Hp; destruct Hp | intros _].
        destruct ss0 as [|s1 ss1]; [reflexivity|].
        rewrite kb_args_nil_cons in E0. discriminate.
      - inversion IH0 as [|? ? IHa1 IHr]; subst.
        destruct ss0 as [|s1 ss1]; [rewrite kb_args_cons_nil in E0; discriminate|].
        rewrite kb_args_cons in E0.
        revert E0; case_eq (ks1 (kb_syms_of Cd) c a);
          [intros s' Ea E0|intros _ E0; discriminate].
        apply andb_true_iff in E0 as [E1 E2].
        rewrite tf_args_cons in Hy.
        destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T a) as [w|e] eqn:Hw; [|discriminate].
        destruct (tfa T rest) as [ys1|e] eqn:Hys1; [|discriminate].
        injection Hy as <-.
        destruct (IHa1 c s' w Ea ltac:(first [exact Hw | reflexivity])) as [Qw Kw].
        destruct (IHa IHr ss1 ys1 E2 ltac:(first [exact Hys1 | reflexivity])) as [Qr Kr].
        split.
        + intros p Hp. cbn [flat_map] in Hp. apply in_app_iff in Hp as [Hp|Hp];
            [apply Qw|apply Qr]; assumption.
        + intros Ho.
          rewrite kb_args_cons.
          rewrite (Kw (fun p Hp => Ho p (in_or_app _ _ _ (or_introl Hp)))).
          rewrite E1.
          rewrite (Kr (fun p Hp => Ho p (in_or_app _ _ _ (or_intror Hp)))).
          reflexivity. }
    destruct (Ha args IH ss ys E Hys) as [Hq Hk].
    split.
    + exact Hq.
    + intros Ho. rewrite ks_sym. rewrite <- g6p_Lsym. rewrite El.
      rewrite (Hk Ho). reflexivity.
  - rewrite tf_apply_att in Hu.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u0) as [w|e] eqn:Hw; [|discriminate].
    injection Hu as <-.
    rewrite ks_att in Hs.
    destruct (lk1 (h_att Ty Sym Fk Att Gen1 Sk1 Obj a) (kb_syms_of Cd))
      as [[[|s1 [|s2 l]] r]|] eqn:El; try discriminate.
    revert Hs; case_eq (ks1 (kb_syms_of Cd) c u0);
      [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH c s' w Eu ltac:(first [exact Hw | reflexivity])) as [Qw Kw].
    split; [exact Qw|].
    intros Ho. rewrite ks_att. rewrite <- g6p_Latt, El. rewrite (Kw Ho). exact Hs.
  - rewrite tf_apply_fk in Hu.
    destruct (tf_apply Gen1_eq_dec Sk1_eq_dec T u0) as [w|e] eqn:Hw; [|discriminate].
    injection Hu as <-.
    rewrite ks_fk in Hs.
    destruct (lk1 (h_fk Ty Sym Fk Att Gen1 Sk1 Obj k) (kb_syms_of Cd))
      as [[[|s1 [|s2 l]] r]|] eqn:El; try discriminate.
    revert Hs; case_eq (ks1 (kb_syms_of Cd) c u0);
      [intros s' Eu Hs|intros _ Hs; discriminate].
    destruct (IH c s' w Eu ltac:(first [exact Hw | reflexivity])) as [Qw Kw].
    split; [exact Qw|].
    intros Ho. rewrite ks_fk. rewrite <- g6p_Lfk, El. rewrite (Kw Ho). exact Hs.
  - simpl in Hu.
    destruct (tf_gen_img Gen1_eq_dec T g) as [u0|] eqn:Eg; [|discriminate].
    injection Hu as <-.
    rewrite ks_gen in Hs.
    destruct (lk1 (h_gen Ty Sym Fk Att Gen1 Sk1 Obj g) (kb_syms_of Cd))
      as [[ss r]|] eqn:El; [|discriminate].
    destruct ss as [|x xs]; [|discriminate].
    injection Hs as <-.
    rewrite (lk_syms_gen Gen1_eq_dec Sk1_eq_dec Cd g) in El.
    destruct (assoc_lookup Gen1_eq_dec g (col_gens Cd)) as [en|] eqn:E;
      [|discriminate].
    simpl in El. injection El as El1. subst r.
    change (assoc_lookup Gen1_eq_dec g (inst_gens (tf_src T)) = Some en) in E.
    pose proof (Hgs g en u0 (assoc_maps_to _ _ _ _ E) Eg) as H1.
    split.
    + intros p Hp Hrej. exact (g6p_sortw_rej u0 _ H1 p Hp Hrej).
    + intros Ho. apply ks_ground.
      exact (g6p_sortw_L u0 _ L H1 Ho).
  - simpl in Hu.
    destruct (tf_sk_img Sk1_eq_dec T s0) as [u0|] eqn:Eg; [|discriminate].
    injection Hu as <-.
    rewrite ks_sk in Hs.
    destruct (lk1 (h_sk Ty Sym Fk Att Gen1 Sk1 Obj s0) (kb_syms_of Cd))
      as [[ss r]|] eqn:El; [|discriminate].
    destruct ss as [|x xs]; [|discriminate].
    injection Hs as <-.
    rewrite (lk_syms_sk Gen1_eq_dec Sk1_eq_dec Cd s0) in El.
    destruct (assoc_lookup Sk1_eq_dec s0 (col_sks Cd)) as [en|] eqn:E;
      [|discriminate].
    simpl in El. injection El as El1. subst r.
    change (assoc_lookup Sk1_eq_dec s0 (inst_sks (tf_src T)) = Some en) in E.
    pose proof (Hss s0 en u0 (assoc_maps_to _ _ _ _ E) Eg) as H1.
    split.
    + intros p Hp Hrej. exact (g6p_sortw_rej u0 _ H1 p Hp Hrej).
    + intros Ho. apply ks_ground.
      exact (g6p_sortw_L u0 _ L H1 Ho).
  - simpl in Hu. injection Hu as <-.
    rewrite ks_obj in Hs.
    destruct (lk1 (h_obj Ty Sym Fk Att Gen1 Sk1 Obj o ty) (kb_syms_of Cd))
      as [[ss r]|] eqn:El; [|discriminate].
    destruct ss as [|x xs]; [|discriminate].
    injection Hs as <-.
    rewrite (lk_syms_obj Gen1_eq_dec Sk1_eq_dec Cd o ty) in El.
    destruct (lk_map_obj _ _ _ _ _ _ El) as [Hin Hr].
    injection Hr as Hr1. subst r.
    split.
    + intros p Hp Hrej. destruct Hp as [<-|[]]. exact (g6p_src_rej _ Hin Hrej).
    + intros Ho.
      assert (Hin2 : In (o, ty) (objs_of (pi_declare Ci L))).
      { destruct (Ho (o, ty) (or_introl eq_refl)) as [H|H].
        - exact (proj2 (colobjs_wv Ci L (o, ty)) (or_introl H)).
        - exact (proj2 (colobjs_wv Ci L (o, ty)) (or_intror H)). }
      rewrite ks_obj.
      rewrite (lk_syms_obj Gen2_eq_dec Sk2_eq_dec (pi_declare Ci L) o ty).
      rewrite (lk_map_obj_in _ _ _ _ _ Hin2). reflexivity.
Qed.


End G6P.


(* ------------------------------------------------------------------ *)
(* The statement: G6L with the lits reading of the conclusion.         *)
(* ------------------------------------------------------------------ *)

Definition sdnl_gap_trans_sort_w : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (t : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1
                Gen2 Sk2 Obj)
         (a : Spec.base_term.term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (b : Spec.base_term.term V Ty Sym Fk Att Gen2 Sk2 Obj)
         (srt : (Ty + En)%type),
    Spec.base_instance.inst_sch (Spec.base_transform.tf_src t)
      = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst t) ->
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec t ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage (Spec.base_transform.tf_src t))) [] a
    = Some srt ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t a = inl b ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      En_eq_dec (Spec.base_transform.tf_dst t) [] b = Some srt.

(* ------------------------------------------------------------------ *)
(* Check: the counterexample of Proofs/sd_nat_lits_g6.v (same types,   *)
(* same cx_dst, same obj test) does not refute the lits conclusion:    *)
(* in cx_dst, b = t_obj tt tt has pu_sort_with = Some (inl tt), since  *)
(* cx_test accepts tt at class tt, so the literal is declared.         *)
(* ------------------------------------------------------------------ *)

Definition cx_dec (x y : unit) : {x = y} + {x <> y}.
Proof. left. destruct x, y. reflexivity. Defined.
Definition cx_edec (x y : Empty_set) : {x = y} + {x <> y}.
Proof. destruct x. Defined.

Definition cx_ts : typeside unit unit Empty_set unit :=
  Build_typeside (Build_base_sig [tt] []) [].
Definition cx_sch : schema unit unit Empty_set Empty_set Empty_set Empty_set unit :=
  Build_schema cx_ts [] [] [] [].
Definition cx_dst : inst_pres unit unit Empty_set Empty_set Empty_set Empty_set
    Empty_set unit unit :=
  Build_inst_pres cx_sch [] [] [].
Definition cx_tys : list (unit * unit) := [(tt, tt)].
Definition cx_test : unit -> unit -> obj_verdict := fun _ _ => obj_ok.

Lemma sdnl_gap_trans_sort_w_cx_not_refuted :
  pu_sort_with cx_tys cx_test cx_dec cx_dec cx_edec cx_edec cx_edec cx_edec
    cx_dec cx_dec cx_edec cx_dst []
    (@Spec.base_term.t_obj unit unit Empty_set Empty_set Empty_set Empty_set
       unit unit tt tt) = Some (inl tt).
Proof.
  vm_compute. reflexivity.
Qed.

Print Assumptions sdnl_gap_trans_sort_w_cx_not_refuted.

Lemma sdnl_gap_trans_sort_w_proof : sdnl_gap_trans_sort_w.
Proof.
  unfold sdnl_gap_trans_sort_w.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec java_tys obj_test En_eq_dec
    t a b srt hsch hval Hs Hb.
  destruct hval as [_ [_ [Hgs [Hss Hrs]]]].
  pose (L := dm_declared java_tys obj_test Ty_eq_dec (tf_dst t) []
               [b]).
  destruct (g6p_transport java_tys obj_test t hsch Hgs Hss Hrs L a []
              srt b Hs Hb) as [Q K].
  unfold pu_sort_with. rewrite Proofs.declare_monotone.dm_pu_th.
  apply K. intros p Hp.
  destruct (pu_obj_accepted java_tys obj_test Ty_eq_dec
              (sig_sorts (col_sig (inst_collage (tf_dst t)))) p) eqn:Hacc.
  - right. unfold L, dm_declared, pu_term_values. simpl.
    apply filter_In. split; [|exact Hacc].
    simpl. rewrite app_nil_r. exact Hp.
  - left. exact (Q p Hp Hacc).
Qed.

Print Assumptions sdnl_gap_trans_sort_w_proof.
