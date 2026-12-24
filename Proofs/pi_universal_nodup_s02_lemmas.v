(* Helpers for pun_step_flat_ok. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.pi_universal_nodup Spec.pi_inst
  Spec.base_collage Spec.base_decide_cong Spec.base_saturate
  Proofs.pi_universal_nodup_evalsound Proofs.pi_universal_nodup_base
  Proofs.pi_universal_nodup_onto Proofs.base_saturate_correct Proofs.declare_monotone
  Proofs.base_saturate Proofs.pi_values_complete Proofs.delta_inst_valid
  Proofs.delta_functor Proofs.delta_null_types Proofs.pi_parts_by_prep Proofs.pi_repr
  Proofs.pi_inst Proofs.base_term_type.
Set Warnings "-register-all".

Lemma s02_bind_total {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A B : Type}
  (r : Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A)
  (f : A -> Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj B)
  a b :
  r = Spec.pi_universal.pu_ok a -> f a = Spec.pi_universal.pu_ok b ->
  Spec.pi_universal.pu_bind r f = Spec.pi_universal.pu_ok b.
Proof. intros H1 H2. subst r. exact H2. Qed.

Lemma s02_map_total {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A B : Type}
  (f : A -> Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj B)
  (l : list A) :
  (forall a, In a l -> exists b, f a = Spec.pi_universal.pu_ok b) ->
  exists bs, Spec.pi_universal.pu_map f l = Spec.pi_universal.pu_ok bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as (b & Hb).
    destruct IH as (bs & Hbs); [intros a' Ha'; exact (H a' (or_intror Ha'))|].
    exists (b :: bs). cbn [Spec.pi_universal.pu_map].
    eapply s02_bind_total; [exact Hb|].
    eapply s02_bind_total; [exact Hbs|reflexivity].
Qed.

(* A pair of first_keys L is the first entry of its key in L. *)
Lemma s02_first_keys_lookup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (L : list (K * X)) k v :
  In (k, v) (Spec.base_saturate.first_keys dec L) ->
  Spec.base_saturate.key_lookup dec k L = Some v.
Proof.
  induction L as [|[k0 v0] L IH]; cbn; [intros []|].
  intros [E|H].
  - injection E as -> ->. destruct (dec k k) as [_|n]; [reflexivity|contradiction].
  - apply filter_In in H. destruct H as [H Hf]. cbn in Hf.
    destruct (dec k k0) as [->|n]; [discriminate Hf|exact (IH H)].
Qed.

Lemma s02_part_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) t P :
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P -> Spec.pi_inst.pp_en P = t.
Proof.
  unfold Spec.pi_universal.pu_part. intro H.
  apply Proofs.base_saturate.key_lookup_in in H.
  apply in_map_iff in H. destruct H as (q & E & _). injection E as <- <-. reflexivity.
Qed.

Lemma s02_en_rows {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en :
  In x (Spec.base_saturate.sat_en En_eq_dec T en) ->
  exists r, In (x, (en, r)) (Spec.base_saturate.sat_rows T).
Proof.
  intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in H.
  rewrite map_map in H. apply in_map_iff in H.
  destruct H as ([y [en' r]] & E & Hin). apply filter_In in Hin.
  destruct Hin as [Hin Hf]. cbn [fst snd] in E, Hf.
  destruct (En_eq_dec en' en) as [<-|_]; [|discriminate Hf].
  subst y. exists r. exact Hin.
Qed.

Lemma s02_rows_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en r :
  In (x, (en, r)) (Spec.base_saturate.sat_rows T) ->
  In x (Spec.base_saturate.sat_en En_eq_dec T en).
Proof.
  intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  rewrite map_map. apply in_map_iff. exists (x, (en, r)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn [fst snd].
  destruct (En_eq_dec en en) as [_|n]; [reflexivity|contradiction].
Qed.

(* The representative of a row x of en is a closed term of sort en. *)
Lemma s02_repr {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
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
    (fuel : nat) (JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (JT : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.pi_universal.pu_decider_right java_tys obj_test Vd Tyd Symd Fkd Attd
    Gend Skd Objd End d ->
  Spec.base_saturate.saturate_inst End Fkd Gend d fuel JP
    = Spec.base_saturate.run_ok JT ->
  forall x en, In x (Spec.base_saturate.sat_en End JT en) ->
  exists u, Spec.base_saturate.sat_repr JT x = Some u /\
    Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage JP)) [] u
    = Some (inr en).
Proof.
  intros Hdr Hs x en Hx.
  assert (Hs0 := Hs).
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in Hs.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch JP)
              (Spec.base_collage.inst_collage JP)) as [Z|w'] eqn:HZ;
    [|discriminate Hs].
  destruct (d fuel Z) as [q|why] eqn:Hd; [|discriminate Hs].
  assert (Hright := Hdr fuel Z q [] Hd (fun p (H : In p []) => match H with end)).
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof in Hright.
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
    Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End d fuel JP Z q JT
    HZ Hd Hright Hs0) as (Hnd & Hrep & _).
  destruct (s02_en_rows End JT x en Hx) as (r & Hin).
  exists r. split.
  - unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ Hnd Hin). reflexivity.
  - exact (Hrep _ _ _ Hin).
Qed.

Section S02.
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
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ (term V Ty Sym Fk1 Att1 Gen Sk Obj).

  Hypothesis Hset : Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      fk_var dI dY fuel size M IP o.
  Hypothesis Hdst : List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
  Hypothesis HJ : Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M.
  Hypothesis HwfJ : Spec.base_instance_check.inst_wf java_tys obj_test JP.
  Hypothesis Hhom : Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h.

  (* L1: a closed J-term of entity sort en evaluates under h to a row
     of Pi_M(I) of entity en. *)
  Lemma s02_eval_row (t : term V Ty Sym Fk2 Att2 GenJ SkJ Obj) en :
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage JP)) [] t
      = Some (inr en) ->
    exists r al,
      Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h t
        = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r)
      /\ fst r = en /\ Spec.pi_universal.pu_row En2_eq_dec o r = Some al.
  Proof.
    intros Hk.
    pose (rho := fun x : V => Spec.pi_universal.pv_tm (En2 := En2)
                   (t_var x : term V Ty Sym Fk1 Att1 Gen Sk Obj)).
    pose proof (Proofs.pi_universal_nodup_evalsound.gens_of_hom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h [] Hhom) as G.
    pose proof (Proofs.pi_universal_nodup_evalsound.sks_of_hom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h [] Hhom) as K.
    pose proof (Proofs.pi_universal_nodup_evalsound.objs_of_setting V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP [] cls_enum fk_var dI dY fuel size M Hset HJ HwfJ [] eq_refl) as O.
    pose proof (Proofs.pi_universal_nodup_evalsound.syms_of_setting V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP [] cls_enum fk_var dI dY fuel size M Hset HJ) as Y.
    pose proof (Proofs.pi_universal_nodup_evalsound.fks_of_setting V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP [] cls_enum fk_var dI dY fuel size M Hset HJ) as F.
    pose proof (Proofs.pi_universal_nodup_evalsound.atts_of_setting V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP [] cls_enum fk_var dI dY fuel size M Hset Hdst HJ) as A.
    assert (Hs : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage JP [])) [] t
      = Some (inr en)).
    { exact Hk. }
    destruct (Proofs.pi_universal_nodup_evalsound.part1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP h [] G K O Y F A [] t (inr en) rho rho
                (fun x s0 Hx => match Hx with end) Hs
                (fun x s0 Hx => ltac:(discriminate Hx)))
      as (a & b & Ea & _ & S).
    destruct a as [r|w]; destruct b as [r'|w']; cbn in S; try contradiction.
    destruct S as (_ & Hf & al & Hal).
    exists r, al. split; [|split; assumption].
    exact (Proofs.pi_universal_nodup_evalsound.ev_closed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec o JP h [] t ltac:(rewrite Hs; discriminate) rho _ Ea).
  Qed.


  (* The part P of Pi_M(I) has y(pp_en P)'s generator row xg, and
     (s, xg) is a generator of Delta_M(y(pp_en P)) for each s over it. *)
  Lemma s02_part_gen P :
    In P (Spec.pi_inst.po_parts o) ->
    exists xg,
      Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        (Spec.pi_inst.pp_ytab P) tt = Some xg
      /\ forall en, In en (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
           Spec.base_mapping.map_en_img En1_eq_dec M en = Some (Spec.pi_inst.pp_en P) ->
           In ((en, xg), en) (Spec.base_instance.inst_gens
                                (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).
  Proof.
    intros HinP.
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
    destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o Hpi) as [Hfix _].
    destruct (Proofs.pi_parts_by_prep.forall2_in_r _ _ _ Hfix P HinP) as (t0 & _ & Ht0 & H).
    unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
    destruct (Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
                (Spec.base_mapping.map_dst M) tt t0) as [YT0|w] eqn:HR; [|discriminate H].
    destruct (Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
                (Spec.base_mapping.map_dst M)
                (Spec.base_collage.inst_collage (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t0)) YT0)
      as [YA|w] eqn:HA; [|discriminate H].
    destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec Obj_eq_dec
                M YT0 YA) as [DO0|w] eqn:HD; [|discriminate H].
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & _ & Hf).
    cbv beta in Hf. injection Hf as E1 E2 E3.
    destruct (Proofs.pi_repr.repr_gen_has_row_proof _ _ _ _ _ _ _ _ _
                En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
                (Spec.base_mapping.map_dst M) tt t0 YT0 HR) as (xg & tg & Hg & Hrow).
    exists xg. split; [rewrite <- E1; exact Hg|].
    intros en Hen Himg. rewrite <- E2.
    rewrite (proj1 (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)).
    apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)).
    split; [exact Hen|]. exists t0, xg. split; [rewrite Himg, Ht0; reflexivity|].
    split; [exact (s02_rows_en _ _ _ _ _ Hrow)|reflexivity].
  Qed.

  Variable dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Variable fuelJ : nat.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj.
  Variable DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj.
  Hypothesis HSJ : Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ.

  (* Row x of entity en of J: h sends its representative to a row a of
     Pi_M(I) of entity en. *)
  Lemma s02_eval_row_x x en :
    In x (Spec.base_saturate.sat_en En2_eq_dec JT en) ->
    exists a al,
      Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h JT x
        = Spec.pi_universal.pu_ok a
      /\ fst a = en /\ Spec.pi_universal.pu_row En2_eq_dec o a = Some al.
  Proof.
    intros Hx.
    pose proof HSJ as (_ & _ & HdJ & HsatJ & _).
    destruct (s02_repr java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ JP JT HdJ HsatJ x en Hx)
      as (u & Hu & Hs).
    destruct (s02_eval_row u en Hs) as (a & al & Ha & Hf & Hal).
    exists a, al. split; [|split; assumption].
    unfold Spec.pi_universal.pu_eval_row. rewrite Hu, Ha. reflexivity.
  Qed.

  Lemma s02_flat_ok :
    exists f, Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec IP o JT (Spec.delta_inst.dlo_pres DJ) h = Spec.pi_universal.pu_ok f.
  Proof.
    pose proof HSJ as (_ & _ & HdJ & HsatJ & HtaJ & HdlJ).
    pose proof Hset as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hpi).
    destruct (Proofs.delta_functor.df_delta_inst_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA DJ HdlJ)
      as [HDg HDs].
    unfold Spec.pi_universal.pu_flat.
    match goal with |- exists f, Spec.pi_universal.pu_bind (Spec.pi_universal.pu_map ?F ?L) _ = _ =>
      destruct (s02_map_total F L) as [gens Hgens]; [|rewrite Hgens] end.
    { (* (G) generators *)
      intros [r en] Hp. cbn [fst].
      rewrite HDg in Hp.
      apply (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HdlJ)) in Hp.
      destruct Hp as (Hen & en2 & x & Himg & Hx & ->).
      destruct (s02_eval_row_x x en2 Hx) as (a & al & Ha & Hfa & Hal).
      unfold Spec.pi_universal.pu_row in Hal.
      destruct (Spec.pi_universal.pu_part En2_eq_dec o (fst a)) as [P|] eqn:HP; [|discriminate Hal].
      pose proof (Proofs.pi_universal_nodup_base.pun_part_in _ _ _ _ _ _ _ _ _ _ _ _ En2_eq_dec o _ _ HP) as HinP.
      pose proof (s02_part_en En2_eq_dec o _ _ HP) as HPen.
      destruct (s02_part_gen P HinP) as (xg & Hxg & Hrows).
      assert (Hin : In ((en, xg), en) (Spec.base_instance.inst_gens
                         (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)))).
      { apply Hrows; [exact Hen|]. rewrite HPen, Hfa. exact Himg. }
      pose proof (Proofs.pi_universal_nodup_base.pun_tf_keys V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P al Hpi HinP (nth_error_In _ _ Hal)) as Hkeys.
      assert (Hk : In (en, xg) (map fst (Spec.base_transform.tf_gens (Spec.pi_inst.pe_tf al)))).
      { rewrite Hkeys. apply in_map_iff. exists ((en, xg), en). split; [reflexivity|exact Hin]. }
      apply in_map_iff in Hk. destruct Hk as ([k0 v0] & Ek & Hk). cbn [fst] in Ek. subst k0.
      unfold Spec.pi_universal.pu_flat_gen. cbn [fst snd].
      rewrite Ha. cbn [Spec.pi_universal.pu_bind]. rewrite HP, Hal, Hxg.
      unfold Spec.base_transform.tf_gen_img.
      match goal with |- context [Spec.base_term_type.assoc_lookup ?d (en, xg) ?l] =>
        destruct (Proofs.base_term_type.has_key_lookup d l (en, xg) (ex_intro _ v0 Hk)) as (v & Hv);
        rewrite Hv end.
      eexists. reflexivity.
    }
    cbn [Spec.pi_universal.pu_bind].
    match goal with |- exists f, Spec.pi_universal.pu_bind (Spec.pi_universal.pu_map ?F ?L) _ = _ =>
      destruct (s02_map_total F L) as [sks Hsks]; [|rewrite Hsks] end.
    { (* (S) labelled nulls *)
      intros [y ty] Hp. cbn [fst].
      destruct y as [sk|[x att]].
      - pose proof (Proofs.pi_universal_nodup_base.pun_D_inl_key V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ sk ty HSJ Hp) as Hin.
        destruct (Proofs.base_term_type.has_key_lookup SkJ_eq_dec _ sk (ex_intro _ ty Hin)) as (ty' & Hty').
        destruct Hhom as (_ & H2 & _).
        destruct (H2 sk ty' (Proofs.base_term_type.lk_some _ _ _ _ Hty')) as (u & Hu & _).
        unfold Spec.pi_universal.pu_flat_sk. cbn beta iota. rewrite Hu.
        eexists. reflexivity.
      - pose proof (Proofs.delta_null_types.delta_null_types_gen_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M (Spec.base_mapping.map_dst M) (Spec.base_collage.inst_collage JP) JT JA DJ HtaJ HdlJ) as (_ & _ & _ & H4 & _).
        destruct (H4 _ _ Hp) as [(s0 & E & _)|(en & x0 & att0 & E & Hen & Hx & Hatt)];
          [discriminate E|].
        injection E as <- <-.
        destruct (s02_eval_row_x x en Hx) as (a & al & Ha & Hfa & Hal).
        unfold Spec.base_talg.atts_from in Hatt. apply in_map_iff in Hatt.
        destruct Hatt as ([a0 [e0 t0]] & Ea & Hf). cbn [fst snd] in Ea.
        injection Ea as -> ->. apply filter_In in Hf. destruct Hf as [Hf He]. cbn [fst snd] in He.
        destruct (En2_eq_dec e0 en) as [->|_]; [|discriminate He].
        pose proof (s02_first_keys_lookup _ _ _ _ Hf) as Hlk.
        destruct (Proofs.pi_universal_nodup_evalsound.atts_of_setting V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o JP [] cls_enum fk_var dI dY fuel size M Hset Hdst HJ att en ty a al
                    ltac:(cbn; rewrite HJ; exact Hlk) Hfa Hal) as (l & w & D0 & Hl & Hw & _).
        unfold Spec.pi_universal.pu_flat_sk. cbn beta iota. rewrite Ha.
        cbn [Spec.pi_universal.pu_bind]. rewrite Hl, Hw.
        eexists. reflexivity.
    }
    cbn [Spec.pi_universal.pu_bind]. eexists. reflexivity.
  Qed.

End S02.

Print Assumptions s02_flat_ok.
