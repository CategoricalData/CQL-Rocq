(* Piece pi-universal-nodup: the att case of part E
   of step pun_step_flat_valid (second hypothesis of
   Proofs.pi_universal_nodup_s03_cls.s03_resp_of_cases), proved as
   s03_E_att at the end of this file. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal Spec.pi_inst_complete
  Spec.base_transform Spec.base_transform_check Spec.delta_inst
  Spec.base_saturate Spec.base_mapping Spec.base_schema Spec.base_schema_check
  Spec.base_instance Spec.base_talg Spec.base_term_type Spec.base_collage
  Spec.base_saturate_correct Spec.base_decide_sound Spec.pi_inst
  Spec.pi_types Spec.base_decide_cong Spec.base_decide Spec.delta_trans
  Proofs.pi_universal Proofs.delta_functor Proofs.base_decide_sound
  Proofs.sd_valid_cresp_talg Proofs.sd_nat_lits_bridge
  Proofs.pi_universal_nodup_s04 Proofs.pi_universal_nodup_wide_bridge
  Proofs.pi_universal_nodup_s03_E1 Proofs.pi_universal_nodup_s03_Enull
  Proofs.pi_universal_nodup_s15 Proofs.pi_universal_nodup_s14
  Proofs.pi_universal_nodup_s01 Proofs.sd_tri_gap_dt_gens Proofs.sigma_pointwise
  Proofs.base_talg Proofs.pi_universal_nodup_natural Proofs.sd_valid_uresp_tmembed
  Proofs.pi_universal_nodup_s07 Proofs.pi_universal_nodup_s03_Eatt_R2.
Set Warnings "-register-all,-notation-for-abbreviation,-notation-overridden".

(* s03a_ok: every attribute is applied to an entity term (what the att
   case of the core uses; weaker than pns_att_ok, which also asks it of
   the argument). *)
Fixpoint s03a_ok {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  match t with
  | t_att _ u =>
      exists en, Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd
                   Gend Skd Objd End P en u
  | t_sym _ args =>
      (fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : Prop :=
         match l with
         | [] => True
         | u :: l' => s03a_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P u /\ go l'
         end) args
  | _ => True
  end.

(* s03a_core: Proofs.pi_universal_nodup_s15.pns_core without the K data
   (its proof never used them). *)
Definition s03a_core : Prop :=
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
    forall t w0 v,
      s03a_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP t ->
      Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h t = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w0) ->
      Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT t = Spec.delta_inst.dl_ok v ->
      Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v) = inl w0.

Lemma s03a_core_proof : s03a_core.
Proof.
  unfold s03a_core.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h f
    Henum Hset Hsrc Hdst HsJ Hh Hf t.
  assert (HsJ0 := HsJ).
  destruct HsJ as (JSch & _ & JDr & JSat & _ & JDl).
  destruct (Proofs.pi_universal_nodup_s14.s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              dJ fuelJ JP JT JDr JSat) as (JNd & JRow & JNf & _).
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ JDl)
    as [_ EJs].
  induction t as [x|g args IH|att arg IH|fk0 arg IH|g|s|c ty]
    using Proofs.pi_universal.pu_term_ind;
    intros w0 v Hok He Hv;
    cbn [Spec.delta_inst.delta_intoY] in Hv;
    cbn [Spec.pi_universal.pu_eval] in He.
  - discriminate He.
  - (* typeside symbol *)
    unfold Spec.delta_inst.dl_bind in Hv.
    match type of Hv with
    | match ?G with _ => _ end = _ => destruct G as [vs|e] eqn:EV; [|discriminate Hv]
    end.
    injection Hv as <-.
    match type of He with
    | match ?G with _ => _ end = _ => destruct G as [ws|e] eqn:EY; [|discriminate He]
    end.
    injection He as <-.
    cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
    match goal with
    | |- match ?G with _ => _ end = _ =>
        enough (EK : G = inl ws) by (rewrite EK; reflexivity)
    end.
    cbn [s03a_ok] in Hok.
    induction IH as [|u l Hu Hl IHl] in vs, ws, EV, EY, Hok |- *.
    + cbn in EV. injection EV as <-. cbn in EY. injection EY as <-. reflexivity.
    + destruct Hok as [Hok0 Hok1].
      cbn in EV. unfold Spec.delta_inst.dl_bind in EV.
      destruct (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  GenJ SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT u)
        as [u'|e] eqn:Eu; [|discriminate EV].
      match type of EV with
      | match ?G with _ => _ end = _ => destruct G as [vs'|e] eqn:EV'; [|discriminate EV]
      end.
      injection EV as <-. cbn in EY.
      destruct (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec o h u) as [[r|w]|w] eqn:Ev; try discriminate EY.
      match type of EY with
      | match ?G with _ => _ end = _ => destruct G as [ws'|w'] eqn:EY'; [|discriminate EY]
      end.
      injection EY as <-. cbn.
      rewrite (Hu w u' Hok0 ltac:(first [exact Ev|reflexivity]) ltac:(first [exact Eu|reflexivity])).
      erewrite IHl; [reflexivity|try reflexivity; eassumption ..].
  - (* attribute *)
    destruct Hok as (en & Hen).
    unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Hv.
    destruct (Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT arg) as [x'|] eqn:Hx';
      [|discriminate Hv].
    destruct (Spec.base_talg.talg_att_value Att2_eq_dec SkJ_eq_dec JA x' att) as [v'|] eqn:Hav;
      [|discriminate Hv].
    injection Hv as Ev. subst v'.
    apply Proofs.base_talg.talg_att_value_spec_proof in Hav.
    destruct Hav as (Ev & tyJ & HinA). subst v.
    cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
    assert (HinD : In (inr (x', att), tyJ)
                     (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ))).
    { rewrite EJs. exact HinA. }
    destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
                (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) _ _ _ HinD)
      as (tyJ' & HmJ).
    destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f _ _ Hf HmJ)
      as (u2 & Hu2 & Hf2).
    rewrite Hf2. f_equal.
    destruct (JNf en arg Hen) as (x'' & rJ & Hnf & HrowJ & Hprov).
    rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hnf in Hx'.
    injection Hx' as Hx'. subst x''.
    pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd HrowJ) as HreJ.
    destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ
                h arg rJ Henum Hset Hsrc Hdst HsJ0 Hh
                (Proofs.pi_universal_nodup_s14.s14_prov_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                   En2_eq_dec JP arg rJ Hprov))
      as (a & a' & Ea & Ea' & Hsame).
    rewrite Ea in He.
    cbn [Spec.pi_universal.pu_flat_sk] in Hu2.
    unfold Spec.pi_universal.pu_eval_row in Hu2.
    rewrite HreJ, Ea' in Hu2.
    cbn [Spec.pi_universal.pu_bind] in Hu2.
    destruct a' as [ra'|ta'].
    2: { exfalso. discriminate Hu2. }
    destruct a as [ra|ta];
      unfold Spec.pi_universal_nodup.pun_val_same in Hsame; [|contradiction Hsame].
    subst ra'.
    revert He Hu2. cbn [Spec.pi_universal.pu_bind].
    repeat (match goal with |- context [match ?X with _ => _ end] => destruct X end);
      intros H1 H2; try discriminate H1; try discriminate H2.
    injection H1 as <-. injection H2 as <-. reflexivity.
  - discriminate Hv.
  - discriminate Hv.
  - (* labelled null *)
    destruct (Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h))
      as [u|] eqn:Hl; [|discriminate He].
    injection He as Eu. subst u.
    unfold Spec.delta_inst.dl_of_option, Spec.base_talg.talg_sk_value in Hv.
    destruct (Spec.base_talg.talg_gen_mem Att2_eq_dec SkJ_eq_dec (inl s)
                (Spec.base_talg.talg_sks JA)) eqn:Hm; [|discriminate Hv].
    injection Hv as <-.
    destruct (proj1 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec SkJ_eq_dec _ _) Hm)
      as (tyJ & HinA).
    assert (HinD : In (inl s, tyJ)
                     (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ))).
    { rewrite EJs. exact HinA. }
    destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
                (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) _ _ _ HinD)
      as (tyJ' & HmJ).
    destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f _ _ Hf HmJ)
      as (u2 & Hu2 & Hf2).
    cbn [Spec.delta_trans.dt_convert Spec.base_transform.tf_apply].
    rewrite Hf2. f_equal.
    cbn [Spec.pi_universal.pu_flat_sk] in Hu2. rewrite Hl in Hu2.
    injection Hu2 as E. exact (eq_sym E).
  - injection He as <-. injection Hv as <-. reflexivity.
Qed.

Print Assumptions s03a_core_proof.


(* The representative read-back of a type-algebra term applies every
   attribute to a representative, an entity term of J. *)
Lemma s03a_ok_reprT {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk2, {x = y} + {x <> y})
    (Attd : forall x y : Att2, {x = y} + {x <> y})
    (Gend : forall x y : GenJ, {x = y} + {x <> y})
    (Skd : forall x y : SkJ, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En2, {x = y} + {x <> y})
    (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj) :
  (forall x en r, In (x, (en, r)) (Spec.base_saturate.sat_rows JT) ->
     Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End JP en r) ->
  forall (y : Spec.base_talg.talg_term V Ty Sym SkJ Att2 Obj) t1,
    Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT y
      = Spec.delta_inst.dl_ok t1 ->
    s03a_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End JP t1.
Proof.
  intros HR y.
  induction y as [x|g args IH|a arg IH|k arg IH|g|s|c ty]
    using Proofs.pi_universal.pu_term_ind; intros t1 Ht;
    cbn [Spec.delta_inst.delta_reprT] in Ht.
  - discriminate Ht.
  - unfold Spec.delta_inst.dl_bind in Ht.
    match type of Ht with
    | match ?G with _ => _ end = _ => destruct G as [ts|e] eqn:EG; [|discriminate Ht]
    end.
    injection Ht as <-. cbn [s03a_ok].
    induction IH as [|u l Hu Hl IHl] in ts, EG |- *.
    + cbn in EG. injection EG as <-. exact I.
    + cbn in EG. unfold Spec.delta_inst.dl_bind in EG.
      destruct (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                  GenJ SkJ Obj JT u) as [u'|e] eqn:Eu; [|discriminate EG].
      match type of EG with
      | match ?G with _ => _ end = _ => destruct G as [ts'|e] eqn:EG'; [|discriminate EG]
      end.
      injection EG as <-.
      split; [exact (Hu u' ltac:(first [exact Eu|reflexivity]))
             |exact (IHl ts' ltac:(first [exact EG'|reflexivity]))].
  - destruct a.
  - destruct k.
  - destruct g.
  - destruct s as [s|[x a]].
    + injection Ht as <-. exact I.
    + unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Ht.
      destruct (Spec.base_saturate.sat_repr JT x) as [r|] eqn:Er; [|discriminate Ht].
      injection Ht as <-. cbn [s03a_ok].
      destruct (Proofs.pi_universal_nodup_s07.pun_s07_sat_repr_in JT x r Er) as (e & Hin).
      exists e. exact (HR _ _ _ Hin).
  - injection Ht as <-. exact I.
Qed.

(* s03_att_RL: what is left once the right side is reduced by
   s03a_core (Lemma R, Proofs/pi_universal_nodup_s03_Eatt_R.v, plus
   the left side of the argument). *)
Definition s03_att_RL : Prop :=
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
    forall r en att ty img ret t1,
      In (r, en) (Spec.delta_inst.dlo_rows DJ) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      Spec.base_mapping.map_att_img Att1_eq_dec M att = Some img ->
      Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
        Fk2_eq_dec Att2_eq_dec SkJ_eq_dec JA JT (Spec.base_mapping.ai_term img) (snd r)
        = Spec.delta_inst.dl_ok ret ->
      Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT ret
        = Spec.delta_inst.dl_ok t1 ->
      exists w0 l,
        Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h t1
          = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w0)
        /\ Spec.base_transform.tf_apply (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
             (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f
             (Spec.base_term.t_att att (Spec.base_term.t_gen r))
           = inl l
        /\ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP l w0.

Lemma s03_E_att_of_RL : s03_att_RL ->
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
    forall r en att ty v em,
      In (r, en) (Spec.delta_inst.dlo_rows DJ) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
        Att1_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec M JT JA att r
        = Spec.delta_inst.dl_ok v ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj v
        = Spec.delta_inst.dl_ok em ->
      exists l r0,
        Spec.base_transform_check.tfc_images
          (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
          (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f
          (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
             (Spec.base_term.t_att att (Spec.base_term.t_gen r))
             em) l r0
        /\ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP l r0.
Proof.
  intros HRL.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
    JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf r en att ty v em Hr Hatt Hv Hem.
  pose proof HJ as HJ0.
  destruct HJ as (_ & _ & HdR & HSat & _ & _).
  destruct (Proofs.pi_universal_nodup_s14.s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              dJ fuelJ JP JT HdR HSat) as (_ & JRow & _).
  pose proof (Proofs.sd_valid_uresp_tmembed.sdvurte_embed_conv V Ty Sym En1 Fk1 Att1 En2
                Fk2 Att2 GenJ SkJ Obj v em Hem) as Cem.
  unfold Spec.delta_inst.delta_att, Spec.delta_inst.dl_bind,
    Spec.delta_inst.dl_of_option in Hv.
  destruct (Spec.base_mapping.map_att_img Att1_eq_dec M att) as [img|] eqn:Himg;
    [|discriminate Hv].
  match type of Hv with
  | match ?G with _ => _ end = _ => destruct G as [ret|e] eqn:Hret; [|discriminate Hv]
  end.
  match type of Hv with
  | match ?G with _ => _ end = _ => destruct G as [t1|e] eqn:Ht1; [|discriminate Hv]
  end.
  destruct (HRL V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys
              obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ
              JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ0 Hh Hf r en att ty img ret t1
              Hr Hatt Himg Hret Ht1) as (w0 & l & Ew0 & El & Hpic).
  pose proof (s03a_ok_reprT (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP JT JRow ret t1 Ht1) as Hok.
  pose proof (s03a_core_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
                dJ fuelJ JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ0 Hh Hf t1 w0 v Hok Ew0 Hv)
    as Hcore.
  exists l, w0. split; [|exact Hpic].
  unfold Spec.base_transform_check.tfc_images, Spec.base_transform_check.tfc_trans.
  cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
  split; [exact El|]. rewrite Cem. exact Hcore.
Qed.

Print Assumptions s03a_ok_reprT.
Print Assumptions s03_E_att_of_RL.

(* s03_att_RL, from Proofs/pi_universal_nodup_s03_Eatt_R2.v. *)
Lemma s03_att_RL_proof : s03_att_RL.
Proof.
  unfold s03_att_RL.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ h f Henum Hset Hn1 Hn2 HJ Hh Hf
    r en att ty img ret t1 Hin Hat Himg Hret Ht1.
  eapply Proofs.pi_universal_nodup_s03_Eatt_R2.r2_main; eassumption.
Qed.

Lemma s03_E_att :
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
    forall r en att ty v em,
      In (r, en) (Spec.delta_inst.dlo_rows DJ) ->
      In (att, ty) (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec
                      (Spec.base_mapping.map_src M) en) ->
      Spec.delta_inst.delta_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
        Att1_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec M JT JA att r
        = Spec.delta_inst.dl_ok v ->
      Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj v
        = Spec.delta_inst.dl_ok em ->
      exists l r0,
        Spec.base_transform_check.tfc_images
          (Spec.pi_universal.pu_row_eq_dec En1_eq_dec)
          (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f
          (@Spec.base_instance.Build_inst_eq V Ty Sym Fk1 Att1
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
             (Spec.base_term.t_att att (Spec.base_term.t_gen r))
             em) l r0
        /\ Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP l r0.
Proof. exact (s03_E_att_of_RL s03_att_RL_proof). Qed.

Print Assumptions s03_att_RL_proof.
Print Assumptions s03_E_att.
