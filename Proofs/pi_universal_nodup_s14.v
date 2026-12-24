(* Step pun_step_nat_gens of pi-universal-nodup.
   Route, for a generator r = (s, x) of Delta_M(J'):
   - Delta_M(k)(s, x) = (s, x'), x' the J row of b = k(repr_K x)
     (df_dt_inv, df_dtg_inv, df_dt_map_lookup);
   - x' is a row of J of the same entity, with b provably equal to its
     representative rJ (sdg2_chain, sat_presents of J's tables);
   - eval_{h o k}(repr_K x) = eval_h(b) (pnn_transport), and eval_h(b),
     eval_h(rJ) are the same row (pun_eval_sound_wide);
   - so (h o k)^b and h^b compute the same image (s14_flat_gen_same),
     which is pic_eq to itself (pun_flat_gen_sorted, pun_refl_of_sort,
     pun_eqI_pic). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_wide_bridge
  Proofs.pi_universal_nodup_natural Proofs.pi_universal_nodup_base
  Proofs.pi_universal Proofs.delta_functor Proofs.sd_tri_gap_dt_gens
  Proofs.delta_inst_valid Proofs.sigma_pointwise Proofs.sd_univ_lits_entity
  Proofs.declare_monotone Proofs.base_saturate_correct Proofs.base_term_type
  Proofs.pi_universal_nodup_s01
  Spec.pi_universal Spec.pi_inst_complete Spec.base_saturate_correct
  Spec.delta_trans Spec.delta_inst_valid Spec.declare_monotone.
Set Warnings "-register-all,-notation-for-abbreviation".


(* Saturation tables of a right decider present the instance. *)
Lemma s14_presents {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
  intros Hdr Hs.
  assert (Hs0 := Hs).
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in Hs.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch JP)
              (Spec.base_collage.inst_collage JP)) as [Z|w'] eqn:HZ;
    [|discriminate Hs].
  destruct (d fuel Z) as [q|why] eqn:Hd; [|discriminate Hs].
  assert (Hright := Hdr fuel Z q [] Hd (fun p (H : In p []) => match H with end)).
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof in Hright.
  exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk
    Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End d fuel JP Z q JT
    HZ Hd Hright Hs0).
Qed.

(* An equation of an instance is one with nothing declared. *)
Lemma s14_prov_eq {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_saturate_correct.pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End P u v ->
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] u v.
Proof.
  intro H. unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
  rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
             _ _ _ _ _ _ _ _ _ P).
  eapply Proofs.declare_monotone.declare_monotone_provable_proof; [apply incl_nil_l|].
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
  exact H.
Qed.

(* An entity sort with nothing declared is an entity sort of the instance. *)
Lemma s14_sort_en {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (en : En) :
  Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] u = Some (inr en) ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P en u.
Proof.
  intro H. unfold Spec.pi_universal.pu_sort_with in H.
  exact (Proofs.sd_univ_lits_entity.sdule_pu_ent Vd Tyd Symd Fkd Attd Gend Skd
           Objd End Cls java_tys obj_test P [] [u] [] u en H).
Qed.

(* pu_tm_on is monotone in its two predicates. *)
Lemma s14_tm_on_mono {V Ty Sym Fk Att G S Obj : Type}
    (PG PG' : G -> Prop) (PS PS' : S -> Prop) :
  (forall g, PG g -> PG' g) -> (forall s, PS s -> PS' s) ->
  forall t : Spec.base_term.term V Ty Sym Fk Att G S Obj,
    Proofs.pi_universal.pu_tm_on PG PS t -> Proofs.pi_universal.pu_tm_on PG' PS' t.
Proof.
  intros HG HS t.
  induction t as [x|f args IH|a u IH|k u IH|g|s|c ty]
    using Proofs.pi_universal.pu_term_ind;
    intro H; cbn [Proofs.pi_universal.pu_tm_on] in H |- *.
  - exact H.
  - induction IH as [|u l Hu Hl IHl] in H |- *; [exact I|].
    destruct H as [H0 H1]. split; [exact (Hu H0)|exact (IHl H1)].
  - exact (IH H).
  - exact (IH H).
  - exact (HG g H).
  - exact (HS s H).
  - exact H.
Qed.

Section S14.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj : Type}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y}.
  Variable SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y}.

  Local Abbreviation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* h o k, as found by pu_precomp, is described by pnn_gen_rel and
     pnn_sk_rel. *)
  Lemma s14_precomp_rels (o : out) KP h k hk :
    Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP h k = Spec.pi_universal.pu_ok hk ->
    Forall2 (Proofs.pi_universal_nodup_natural.pnn_gen_rel En2_eq_dec Fk2_eq_dec
               Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec o h k)
      (Spec.base_instance.inst_gens KP) (Spec.pi_universal.ph_gens hk) /\
    Forall2 (Proofs.pi_universal_nodup_natural.pnn_sk_rel En2_eq_dec Fk2_eq_dec
               Att2_eq_dec GenJ_eq_dec SkJ_eq_dec SkK_eq_dec o h k)
      (Spec.base_instance.inst_sks KP) (Spec.pi_universal.ph_sks hk).
  Proof.
    intro H. unfold Spec.pi_universal.pu_precomp in H.
    apply Proofs.pi_universal.pu_bind_ok_inv in H. destruct H as (gens & Eg & H).
    apply Proofs.pi_universal.pu_bind_ok_inv in H. destruct H as (sks & Es & H).
    injection H as E. subst hk.
    cbn [Spec.pi_universal.ph_gens Spec.pi_universal.ph_sks].
    split.
    - apply Proofs.pi_universal.pu_map_ok_forall2 in Eg.
      refine (Forall2_impl _ _ Eg). intros [g e] [g' r] H. cbn [fst snd] in H |- *.
      unfold Proofs.pi_universal_nodup_natural.pnn_gen_rel. cbn [fst snd].
      destruct (Spec.base_transform.tf_gen_img GenK_eq_dec k g) as [u|]; [|discriminate H].
      destruct (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec o h u) as [[r0|t0]|w] eqn:E; try discriminate H.
      injection H as <- <-. split; [reflexivity|]. exists u. split; [reflexivity|exact E].
    - apply Proofs.pi_universal.pu_map_ok_forall2 in Es.
      refine (Forall2_impl _ _ Es). intros [s ty] [s' v] H. cbn [fst snd] in H |- *.
      unfold Proofs.pi_universal_nodup_natural.pnn_sk_rel. cbn [fst snd].
      destruct (Spec.base_transform.tf_sk_img SkK_eq_dec k s) as [u|]; [|discriminate H].
      destruct (Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  GenJ_eq_dec SkJ_eq_dec o h u) as [[r0|t0]|w] eqn:E; try discriminate H.
      injection H as <- <-. split; [reflexivity|]. exists u. split; [reflexivity|exact E].
  Qed.

  (* Two flattenings that read the same row a of Pi_M(I) at the same
     source entity give the same image. *)
  Lemma s14_flat_gen_same (o : out)
      (h1 : Spec.pi_universal.pu_hom En2 GenJ SkJ tmI)
      (T1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (r1 : Spec.delta_inst.delta_row En1) t1
      (h2 : Spec.pi_universal.pu_hom En2 GenK SkK tmI)
      (T2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
      (r2 : Spec.delta_inst.delta_row En1) t2 a u1 u2 :
    Spec.base_saturate.sat_repr T1 (snd r1) = Some t1 ->
    Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      o h1 t1 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a) ->
    Spec.base_saturate.sat_repr T2 (snd r2) = Some t2 ->
    Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec
      o h2 t2 = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a) ->
    fst r1 = fst r2 ->
    Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec o h1 T1 r1 = Spec.pi_universal.pu_ok u1 ->
    Spec.pi_universal.pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenK_eq_dec SkK_eq_dec o h2 T2 r2 = Spec.pi_universal.pu_ok u2 ->
    u1 = u2.
  Proof.
    intros R1 E1 R2 E2 Ef H1 H2.
    unfold Spec.pi_universal.pu_flat_gen, Spec.pi_universal.pu_eval_row in H1, H2.
    rewrite R1, E1 in H1. rewrite R2, E2 in H2.
    cbn [Spec.pi_universal.pu_bind] in H1, H2.
    rewrite <- Ef in H2. revert H1 H2.
    repeat (match goal with |- context [match ?X with _ => _ end] => destruct X end);
      intros H1 H2; try discriminate H1; try discriminate H2.
    injection H1 as <-. injection H2 as <-. reflexivity.
  Qed.
End S14.

Lemma pun_step_nat_gens_proof : Proofs.pi_universal_nodup_iface.pun_step_nat_gens.
Proof.
  unfold Proofs.pi_universal_nodup_iface.pun_step_nat_gens.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ dK fuelK KP KT KA DK k h f dk
    hk fk Henum Hset Hsrc Hdst HsJ HsK Hk Hh Hf Hdk Hpre Hhk Hfk [s x] en Hr.
  assert (HsJ0 := HsJ).
  destruct HsJ as (JSch & _ & JDr & JSat & _ & JDl).
  destruct HsK as (KSch & _ & KDr & KSat & _ & KDl).
  destruct (s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              dJ fuelJ JP JT JDr JSat) as (JNd & JRow & JNf & _).
  destruct (s14_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec En2_eq_dec
              dK fuelK KP KT KDr KSat) as (KNd & KRow & _).
  (* Delta_M(k) at (s, x). *)
  destruct (Proofs.delta_functor.df_dt_inv Hdk)
    as (o1 & o2 & gs & ss & E1 & E2 & Egs & Ess & Edk).
  rewrite KDl in E1. injection E1 as E1. subst o1.
  rewrite JDl in E2. injection E2 as E2. subst o2.
  subst dk.
  assert (HrIn : In ((s, x), en)
                   (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DK))).
  { destruct Hr as (l1 & l2 & El & _). rewrite El.
    apply in_or_app. right. left. reflexivity. }
  destruct (Proofs.delta_functor.df_dt_map_some _ _ _ Egs ((s, x), en) HrIn)
    as (b & Hb).
  pose proof (Proofs.delta_functor.df_dt_map_lookup
                (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) _ _ _ Egs
                (Proofs.delta_functor.df_dtg_key _ _ _)
                (Proofs.delta_functor.df_dtg_fst _ _ _) ((s, x), en) b HrIn Hb)
    as Hlk.
  destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
    as (rk & bt & x' & Hrk & Hbt & Hx' & Eb).
  subst b. cbn [fst snd] in Hrk, Hlk.
  (* (s, x) is a row of Delta_M(K): x is a row of KT of entity M(s). *)
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec M _ _ _ KDl)
    as [EKg _].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ JDl)
    as [EJg _].
  assert (HrIn' := HrIn). rewrite EKg in HrIn'.
  destruct (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec M _ _ _ (s, x) en KDl)
              HrIn')
    as [Hsrc_en [en2 [x0 [Hen2 [Hx Er]]]]].
  injection Er as Es Ex. subst en x0.
  apply (proj1 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)) in Hx.
  destruct Hx as [rk' Hrow].
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ KNd Hrow) as Hrk'.
  rewrite Hrk in Hrk'. injection Hrk' as Hrk'. subst rk'.
  (* b = k(rk) is a term of entity en2 in JP. *)
  assert (Hfks : Spec.base_collage.col_fks (Spec.base_collage.inst_collage KP)
                 = Spec.base_collage.col_fks (Spec.base_collage.inst_collage JP)).
  { cbn [Spec.base_collage.inst_collage Spec.base_collage.col_fks
         Spec.base_collage.sch_collage].
    rewrite KSch, JSch. reflexivity. }
  destruct Hk as (_ & _ & Hkg & _).
  assert (Hgen : forall g e,
      Spec.base_term_type.assoc_lookup GenK_eq_dec g
        (Spec.base_collage.col_gens (Spec.base_collage.inst_collage KP)) = Some e ->
      exists u, Spec.base_transform.tf_gen_img GenK_eq_dec k g = Some u /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
          Obj_eq_dec En2_eq_dec JP e u).
  { intros g e Hge.
    cbn [Spec.base_collage.inst_collage Spec.base_collage.col_gens
         Spec.base_collage.sch_collage app] in Hge.
    pose proof (proj1 (Proofs.base_term_type.assoc_lookup_correct_proof
                         _ _ GenK_eq_dec _ _ _) Hge) as Hm.
    destruct (Hkg g e Hm) as (u & Hu & Hsu).
    exists u. split; [exact Hu|].
    exact (s14_sort_en java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
             JP u e Hsu). }
  destruct (Proofs.sd_tri_gap_dt_gens.sdg2_chain En1 Fk1 Att1 V_eq_dec
              Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
              SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
              KP JP k Hfks Hgen rk en2 (KRow _ _ _ Hrow))
    as (b' & Hb' & Hpb).
  rewrite Hbt in Hb'. injection Hb' as Hb'. subst b'.
  (* x' is the J row of bt, with representative rJ. *)
  destruct (JNf en2 bt Hpb) as (x'' & rJ & Hnf & HrowJ & Hprov).
  rewrite Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf, Hnf in Hx'.
  injection Hx' as Hx'. subst x''.
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ JNd HrowJ) as HreJ.
  assert (HinJ : In ((s, x'), s)
                   (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DJ))).
  { rewrite EJg.
    apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ _ (s, x') s JDl)).
    split; [exact Hsrc_en|].
    exists en2, x'. split; [exact Hen2|]. split; [|reflexivity].
    apply (proj2 (Proofs.sigma_pointwise.pw_sat_en_in _ _ _ _)).
    exists rJ. exact HrowJ. }
  destruct (Proofs.pi_universal_nodup_natural.pnn_in_maps
              (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) _ _ _ HinJ)
    as (eJ & HmJ).
  (* h sends bt and rJ to the same value. *)
  destruct (Proofs.pi_universal_nodup_s01.pun_eval_sound_wide_step
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
              Obj_eq_dec fk_var dI dY fuel size M IP o dJ fuelJ JP JT JA DJ
              h bt rJ Henum Hset Hsrc Hdst HsJ0 Hh
              (s14_prov_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                 En2_eq_dec JP bt rJ Hprov))
    as (a & a' & Ea & Ea' & Hsame).
  (* The images under fk and f. *)
  destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenK_eq_dec SkK_eq_dec IP o KT _ hk fk (s, x) s Hfk Hr)
    as (u1 & Hu1 & Hfk1).
  destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT _ h f (s, x') eJ Hf HmJ)
    as (u2 & Hu2 & Hf2).
  (* h o k sends rk where h sends bt. *)
  destruct (s14_precomp_rels En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
              SkJ_eq_dec GenK_eq_dec SkK_eq_dec o KP h k hk Hpre) as [HG HS].
  assert (Hon : Proofs.pi_universal.pu_tm_on
      (fun g => exists en0,
         Spec.base_term_type.maps_to (Spec.base_instance.inst_gens KP) g en0)
      (fun s0 => exists ty,
         Spec.base_term_type.maps_to (Spec.base_instance.inst_sks KP) s0 ty) rk).
  { refine (s14_tm_on_mono _ _ _ _ _ _ rk
              (Proofs.pi_universal_nodup_base.pun_repr_on java_tys obj_test
                 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                 GenK_eq_dec SkK_eq_dec Obj_eq_dec En2_eq_dec dK fuelK KP KT
                 KDr KSat x rk Hrk)).
    - intros g (e0 & He0).
      exact (Proofs.pi_universal_nodup_natural.pnn_in_maps GenK_eq_dec _ g e0 He0).
    - intros s0 [].
  }
  pose proof (Proofs.pi_universal_nodup_natural.pnn_transport En2_eq_dec
                Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec
                SkK_eq_dec o KP h k hk HG HS rk Hon bt a
                (Proofs.delta_functor.df_t0_apply _ _ _ Hbt) Ea) as Ea1.
  destruct a' as [ra'|ta'].
  2: { exfalso.
       unfold Spec.pi_universal.pu_flat_gen, Spec.pi_universal.pu_eval_row in Hu2.
       cbn [snd] in Hu2. rewrite HreJ, Ea' in Hu2.
       cbn [Spec.pi_universal.pu_bind] in Hu2. discriminate Hu2. }
  destruct a as [ra|ta];
    unfold Spec.pi_universal_nodup.pun_val_same in Hsame; [|contradiction Hsame].
  subst ra'.
  assert (E12 : u2 = u1).
  { exact (s14_flat_gen_same En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
             GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec o h JT (s, x') rJ
             hk KT (s, x) rk ra u2 u1 HreJ Ea' Hrk Ea1 eq_refl Hu2 Hu1). }
  subst u2.
  refine (ex_intro _ _ (ex_intro _ u1 (ex_intro _ u1 _))).
  split.
  { unfold Spec.base_transform.tf_gen_img.
    cbn [Spec.delta_trans.dto_trans Spec.base_transform.tf_gens].
    exact Hlk. }
  split; [exact Hfk1|].
  split.
  { cbn [fst snd Spec.base_transform.tf_apply]. rewrite Hf2. reflexivity. }
  destruct (Proofs.pi_universal_nodup_base.pun_flat_gen_sorted V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk GenK SkK Obj Cls java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenK_eq_dec
              SkK_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o hk KT (s, x) u1
              Hset Hu1) as (e1 & He1).
  apply (Proofs.pi_universal_nodup_base.pun_eqI_pic V Ty Sym En1 Fk1 Att1 En2
           Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
           Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M
           IP o u1 u1 Hset).
  unfold Spec.pi_universal.pu_eqI. unfold Spec.pi_universal.pu_sortI in He1.
  eapply Proofs.pi_universal_nodup_base.pun_refl_of_sort. exact He1.
Qed.

Print Assumptions pun_step_nat_gens_proof.
