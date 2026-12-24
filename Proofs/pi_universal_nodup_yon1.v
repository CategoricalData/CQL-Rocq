(* Proofs for pi-universal-nodup, step Y1 (pun_yon_row) of
   Proofs/pi_universal_nodup_yon_iface.v.
   Route: a row of y(t)'s tables is fk_path p tt (repr_rows_are_paths);
   grafting it onto u gives fk_path p u, a pun_path of J ending at the
   row's entity (fks_from and fk_path_end read the same first entry);
   a pun_path is an entity term of J's collage, so J's saturation
   (sat_presents) gives it a row whose representative is provably equal. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_yon_iface
  Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Proofs.pi_universal_nodup_natural
  Proofs.pi_fk_path_comp_reduce Proofs.pi_repr Proofs.base_saturate
  Proofs.base_inst_model_sound_lookup Proofs.base_saturate_correct
  Proofs.declare_monotone Proofs.pi_values_complete Proofs.base_term_type
  Spec.pi_universal Spec.pi_inst Spec.pi_repr Spec.base_saturate
  Spec.base_saturate_correct Spec.declare_monotone.
Set Warnings "-register-all,-notation-for-abbreviation".

(* ------------------------------------------------------------------ *)
(* Grafting a path of y(t) onto u.                                      *)
(* ------------------------------------------------------------------ *)

Lemma pyo_graft_fk_path {V Ty Sym Fk2 Att2 GenJ SkJ Obj : Type}
  (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) (p : list Fk2) :
  forall (w0 : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj) u',
    Proofs.pi_universal_nodup_iface.pun_graft u w0 = Some u' ->
    Proofs.pi_universal_nodup_iface.pun_graft u (Spec.pi_repr.fk_path p w0)
      = Some (Spec.pi_repr.fk_path p u').
Proof.
  induction p as [|k p IH]; intros w0 u' H; [exact H|].
  cbn [Spec.pi_repr.fk_path fold_left].
  apply IH. cbn [Proofs.pi_universal_nodup_iface.pun_graft]. rewrite H. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Paths of J.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma pyo_fks_from_in {V Ty En Sym Fk Att Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) fk t t' :
  Spec.base_saturate.key_lookup Fk_eq_dec fk (Spec.base_schema.sch_fks S) = Some (t, t') ->
  In (fk, t') (Spec.base_saturate.fks_from En_eq_dec Fk_eq_dec S t).
Proof.
  intro H. unfold Spec.base_saturate.fks_from.
  assert (Hi : In (fk, (t, t')) (Spec.base_saturate.first_keys Fk_eq_dec (Spec.base_schema.sch_fks S))).
  { remember (Spec.base_schema.sch_fks S) as l eqn:El. clear El.
    induction l as [|[k0 [a b]] l IH]; [discriminate H|].
    cbn [Spec.base_saturate.key_lookup] in H.
    cbn [Spec.base_saturate.first_keys].
    destruct (Fk_eq_dec fk k0) as [E|Hne].
    - left. injection H as <- <-. rewrite E. reflexivity.
    - right. apply filter_In. split; [exact (IH H)|].
      cbn [fst]. destruct (Fk_eq_dec fk k0) as [E|_]; [contradiction|reflexivity]. }
  apply in_map_iff. exists (fk, (t, t')). split; [reflexivity|].
  apply filter_In. split; [exact Hi|].
  cbn [fst snd]. destruct (En_eq_dec t t) as [_|N]; [reflexivity|contradiction].
Qed.

Section YonPath.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type.
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.

(* A pun_path extended along a path of the schema ending at e. *)
Lemma pyo_path_fk_path (p : list Fk2) :
  forall u t e,
    Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
    Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p = Some e ->
    Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP
      (Spec.pi_repr.fk_path p u) e.
Proof.
  induction p as [|k p IH]; intros u t e Hu Hend.
  - cbn in Hend. injection Hend as <-. exact Hu.
  - cbn [Spec.pi_repr.fk_path_end] in Hend.
    destruct (Spec.base_saturate.key_lookup Fk2_eq_dec k
                (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)))
      as [[src tgt]|] eqn:Hk; [|discriminate Hend].
    destruct (En2_eq_dec src t) as [->|_]; [|discriminate Hend].
    cbn [Spec.pi_repr.fk_path fold_left].
    refine (IH _ tgt e _ Hend).
    eapply Proofs.pi_universal_nodup_onto.pun_path_fk; [exact Hu|].
    exact (pyo_fks_from_in En2_eq_dec Fk2_eq_dec _ k t tgt Hk).
Qed.

(* A pun_path is an entity term of J's collage. *)
Lemma pyo_path_en :
  Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
  forall u t,
    Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
    Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP t u.
Proof.
  intros Hsch u t H. induction H as [g t Hg|fk u t t' Hu IH Hfk].
  - unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of.
    pose proof (Proofs.base_inst_model_sound_lookup.gen_lk V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_collage.inst_collage JP) g) as E.
    cbn [Spec.base_collage.inst_collage Spec.base_collage.col_gens
         Spec.base_collage.sch_collage app] in E.
    rewrite Proofs.pi_universal_nodup_natural.pnn_kl_assoc in E.
    rewrite (Proofs.base_term_type.maps_to_lookup GenJ_eq_dec _ _ _ Hg) in E.
    cbn [option_map] in E.
    exact (proj2 (Proofs.base_inst_model_sound_lookup.ks_gen_iff V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec _ [] g (inr t)) E).
  - unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in IH |- *.
    apply in_map_iff in Hfk. destruct Hfk as ([k0 [a b]] & E & Hin).
    cbn [fst snd] in E. injection E as E1 E2. subst fk t'.
    apply filter_In in Hin. destruct Hin as [Hin Hf]. cbn [fst snd] in Hf.
    destruct (En2_eq_dec a t) as [<-|_]; [|discriminate Hf].
    apply Proofs.base_saturate.first_keys_key in Hin.
    pose proof (Proofs.base_inst_model_sound_lookup.fk_lk V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_collage.inst_collage JP) k0) as E'.
    cbn [Spec.base_collage.inst_collage Spec.base_collage.col_fks
         Spec.base_collage.sch_collage] in E'.
    rewrite Hsch, Hin in E'. cbn [option_map fst snd] in E'.
    exact (Proofs.base_inst_model_sound_lookup.ks_fk_intro V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec _ [] k0 u (inr a) (inr b) E' IH).
Qed.

(* provable in J's presentation, between entity terms: pu_eq_with with no
   declared values. *)
Lemma pyo_provable_eq_with {Cls : Type} (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict) (u v : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) :
  Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP u v ->
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u v.
Proof.
  intro H. unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
             _ _ _ _ _ _ _ _ _ JP).
  refine (Proofs.declare_monotone.declare_monotone_provable_proof V Ty En2 Sym Fk2 Att2
    GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
    SkJ_eq_dec Obj_eq_dec En2_eq_dec (Spec.base_collage.inst_collage JP) [] _ [] u v
    (incl_nil_l _) _).
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof. exact H.
Qed.

(* A path of J has a row of J, with a representative provably equal to it. *)
Lemma pyo_path_row {Cls : Type} (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj) :
  Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
  Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP JT ->
  forall u e,
    Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u e ->
    exists x rx,
      In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u rx.
Proof.
  intros Hsch Hpr u e Hp.
  destruct Hpr as (HN & _ & HC & _).
  destruct (HC e u (pyo_path_en Hsch u e Hp)) as (x & rx & _ & Hin & Hprov).
  exists x, rx. split; [exact Hin|]. split.
  - unfold Spec.base_saturate.sat_repr.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hin). reflexivity.
  - exact (pyo_provable_eq_with java_tys obj_test u rx Hprov).
Qed.

End YonPath.

(* Saturation tables of a right decider present the instance (also in
   Proofs.pi_universal_nodup_s04.pun_sat_presents; copied so that this
   file does not depend on that step). *)
Lemma pyo_sat_presents {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
  Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End JP JT.
Proof.
  intros HdR HSat.
  pose proof HSat as HS'.
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch JP)
              (Spec.base_collage.inst_collage JP)) as [Zs|w] eqn:HZ;
    [|cbn in HS'; discriminate HS'].
  destruct (d fuel Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
  pose proof (HdR fuel Zs q [] Hq (fun p Hp => False_ind _ Hp)) as HA.
  rewrite Proofs.pi_values_complete.pvc_declare_nil in HA.
  exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk Att Gen Sk
    Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End d fuel JP Zs q JT HZ Hq HA HSat).
Qed.

(* Rows of y(t)'s tables are paths from tt ending at the row's entity. *)
Lemma pyo_yrow_paths {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
  En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
  (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
  (t : En2) (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
  x' e w :
  @Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
  Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
  In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P)) ->
  exists p : list Fk2,
    w = Spec.pi_repr.fk_path p
          (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt)
    /\ Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
       = Some e.
Proof.
  intros Hpi HP Hin.
  unfold Spec.pi_universal.pu_part in HP.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP)
    as (_ & _ & HYT & _).
  exact (Proofs.pi_repr.repr_rows_are_paths_proof V Ty En2 Sym Fk2 Att2 unit
           Empty_set Obj En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
           (Spec.base_mapping.map_dst M) tt t (Spec.pi_inst.pp_ytab P) x' e w HYT Hin).
Qed.

Lemma pun_yon_row_proof : Proofs.pi_universal_nodup_yon_iface.pun_yon_row.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ u t P x' e w Hset HsJ Hu HP Hin.
  destruct Hset as (_&_&_&_&_&_&_&_&_&Hpi).
  destruct HsJ as (Hsch & _ & HdJ & HSat & _).
  destruct (pyo_yrow_paths java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P x' e w
              Hpi HP Hin) as (p & -> & Hend).
  assert (Hg : Proofs.pi_universal_nodup_iface.pun_graft u
                 (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt) = Some u)
    by reflexivity.
  pose proof (pyo_graft_fk_path u p _ _ Hg) as Hgr.
  pose proof (pyo_path_fk_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
                En2_eq_dec Fk2_eq_dec M JP p u t e Hu Hend) as Hpe.
  pose proof (pyo_sat_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ JP JT
                HdJ HSat) as Hpr.
  destruct (pyo_path_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec Obj_eq_dec M JP java_tys obj_test JT Hsch Hpr _ e Hpe)
    as (x & rx & Hrow & Hrep & Heq).
  exists (Spec.pi_repr.fk_path p u), x, rx.
  repeat split; assumption.
Qed.

Print Assumptions pun_yon_row_proof.
