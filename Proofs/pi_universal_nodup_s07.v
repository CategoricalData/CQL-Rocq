(* Proof of pun_step_onto_HS (the repaired HS of pi_universal_nodup_iface.v).
   Route: the entity of a is t (s08_path_end_unique); the fk step exists
   (pnr_step); a' = (t', j1) is related to alpha by pfc_reach_rel with
   ks = [fk]; generators go through pfc_rel and pi_rows_gens_are_rows,
   nulls through pflw_agree_path (wide); the J side through pun_yon_nf
   and pu_eq_with transitivity. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.pi_inst Proofs.pi_universal_nodup_iface.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst
  Spec.base_talg Spec.pi_repr Spec.base_instance Spec.base_collage Spec.base_transform
  Spec.base_term_type Spec.pi_universal Spec.pi_fk_sound Spec.pi_fk_path_comp
  Spec.declare_monotone Spec.pu_eq_with_trans.
From CqlCoq Require Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_s08
  Proofs.pi_universal_nodup_s11 Proofs.pi_universal_nodup_s02_lemmas
  Proofs.pi_universal_nodup_s09_lemmas Proofs.pi_universal_nodup_base
  Proofs.pi_universal_nodup_yon1 Proofs.pi_universal_nodup_yon2
  Proofs.pi_universal_nodup_claims Proofs.pi_universal_nodup_wide_bridge
  Proofs.pi_fk_path_comp_reduce Proofs.pi_fk_path_comp_long Proofs.pi_fk_path_comp_want
  Proofs.pi_fk_path_comp_wide_long Proofs.pi_fk_path_comp_wide_shift
  Proofs.pi_fk_path_comp_wide_kept Proofs.pi_fk_path_comp Proofs.pi_inst Proofs.pi_repr
  Proofs.pu_eq_with_trans Proofs.base_term_type Proofs.pi_fk_target_sound.
Set Warnings "-register-all,-notation-for-abbreviation".

Lemma pun_s07_graft_shift {V Ty Sym Fk2 Att2 GenJ SkJ Obj : Type} (fk : Fk2)
    (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
    (w : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj) :
  Proofs.pi_universal_nodup_iface.pun_graft (Spec.base_term.t_fk fk u) w
  = Proofs.pi_universal_nodup_iface.pun_graft u (Spec.pi_inst.pi_shift _ _ _ _ _ _ fk w).
Proof. induction w; cbn; try reflexivity. - rewrite IHw. reflexivity. Qed.
Print Assumptions pun_s07_graft_shift.

(* pi_shift commutes with a path. *)
Lemma pun_s07_shift_path {V Ty Sym Fk2 Att2 Obj : Type} (fk : Fk2) (p : list Fk2) :
  forall (a : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj),
  Spec.pi_inst.pi_shift _ _ _ _ _ _ fk (Spec.pi_repr.fk_path p a)
  = Spec.pi_repr.fk_path p (Spec.pi_inst.pi_shift _ _ _ _ _ _ fk a).
Proof.
  induction p as [|k p IH]; intro a; [reflexivity|].
  unfold Spec.pi_repr.fk_path in *. cbn [fold_left]. rewrite IH. reflexivity.
Qed.

Lemma pun_s07_objs_path {V Ty Sym Fk Att Gen Sk Obj : Type} (p : list Fk) :
  forall (a : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
  Spec.base_collage.term_objs (Spec.pi_repr.fk_path p a) = Spec.base_collage.term_objs a.
Proof.
  induction p as [|k p IH]; intro a; [reflexivity|].
  unfold Spec.pi_repr.fk_path in *. cbn [fold_left]. rewrite IH. reflexivity.
Qed.

(* Decidable equalities give the same lookups. *)
Lemma pun_s07_assoc_dec {K X : Type} (d1 d2 : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_term_type.assoc_lookup d1 k l = Spec.base_term_type.assoc_lookup d2 k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (d1 k k'), (d2 k k'); try contradiction; [reflexivity|exact IH].
Qed.

Lemma pun_s07_in_assoc {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  In k (map fst l) -> exists v, Spec.base_term_type.maps_to l k v.
Proof.
  intro H.
  assert (E : exists v, Spec.base_term_type.assoc_lookup d k l = Some v).
  { induction l as [|[k' v] l IH]; cbn in *; [contradiction|].
    destruct (d k k') as [->|n]; [exists v; reflexivity|].
    destruct H as [H|H]; [contradiction (n (eq_sym H))|exact (IH H)]. }
  destruct E as (v & E). exists v. exact (Proofs.base_term_type.lk_some d l k v E).
Qed.

Lemma pun_s07_fks_lookup {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) fk t t' :
  In (fk, t') (Spec.base_saturate.fks_from En_eq_dec Fk_eq_dec S t) ->
  Spec.base_saturate.key_lookup Fk_eq_dec fk (Spec.base_schema.sch_fks S) = Some (t, t').
Proof.
  unfold Spec.base_saturate.fks_from. intro H. apply in_map_iff in H.
  destruct H as ([k [s0 t1]] & E & I). cbn [fst snd] in E. injection E as -> ->.
  apply filter_In in I. destruct I as [I1 I2]. cbn [fst snd] in I2.
  destruct (En_eq_dec s0 t) as [->|_]; [|discriminate I2].
  exact (Proofs.pi_universal_nodup_s02_lemmas.s02_first_keys_lookup Fk_eq_dec _ _ _ I1).
Qed.

Lemma pun_s07_sat_repr_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) x w :
  Spec.base_saturate.sat_repr T x = Some w ->
  exists e, In (x, (e, w)) (Spec.base_saturate.sat_rows T).
Proof.
  unfold Spec.base_saturate.sat_repr.
  destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec x (Spec.base_saturate.sat_rows T))
    as [[e w']|] eqn:E; intro H; [|discriminate H].
  injection H as <-. exists e.
  exact (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ E).
Qed.

Lemma pun_s07_path_objs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type}
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
  (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) t :
  Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t ->
  Spec.base_collage.term_objs u = [].
Proof. induction 1; cbn; [reflexivity|assumption]. Qed.

(* Transitivity of pu_eq_with JP [] through a middle term with no values. *)
Lemma pun_s07_eqJ_trans {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (u v w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_collage.term_objs v = [] ->
  @Spec.pi_universal.pu_eq_with V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P [] u v ->
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P [] v w ->
  Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec P [] u w.
Proof.
  intros Hv H1 H2. unfold Spec.pi_universal.pu_eq_with.
  refine (Proofs.pu_eq_with_trans.pu_eq_with_trans_in_proof _ _ _ _ _ _ _ _ _ _
            java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En_eq_dec P [] [] [u; w] u v w _ H1 H2).
  unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values.
  cbn [flat_map]. rewrite Hv. cbn [app]. intros q Hq. exact Hq.
Qed.

Lemma pun_step_onto_HS_proof : Proofs.pi_universal_nodup_iface.pun_step_onto_HS.
Proof.
  unfold Proofs.pi_universal_nodup_iface.pun_step_onto_HS.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
    M IP o dJ fuelJ JP JT JA DJ f fk u t t' a
    Hen Hset HS HT HJ Hflat Hpath Hin Hinv.
  destruct Hinv as [Hpa (P & alpha & HP & Ha & Hgen & Hnull)].
  pose proof (Proofs.pi_universal_nodup_s08.s08_path_end_unique En2_eq_dec Fk2_eq_dec M JP
                u t Hpath (fst a) Hpa) as Et.
  destruct a as [t0 j]. cbn [fst snd] in Et, HP, Ha, Hgen, Hnull. subst t0.
  pose proof Hset as Hset'.
  destruct Hset' as (Hs1 & Hs2 & Hts & Hmw & Hre & Hsch & Hiw & HdI & HdY & Hpi).
  pose proof (pun_s07_fks_lookup En2_eq_dec Fk2_eq_dec _ fk t t' Hin) as Hfk.
  destruct (Proofs.pi_universal_nodup_s11.pnr_step java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j alpha fk t' Hpi
              (Proofs.pi_universal_nodup_s11.pnr_row_mk En2_eq_dec o t j P alpha HP Ha) Hfk)
    as (l & j1 & beta & Hl & Hk1 & Hrow').
  destruct (Proofs.pi_universal_nodup_s11.pnr_row_inv En2_eq_dec o t' j1 beta Hrow')
    as (P' & HP' & Hb).
  exists l, (t', j1). split; [exact Hl|]. split; [exact Hk1|].
  split.
  { exact (Proofs.pi_universal_nodup_onto.pun_path_fk En2_eq_dec Fk2_eq_dec M JP fk u t t'
             Hpath Hin). }
  exists P', beta. cbn [fst snd]. split; [exact HP'|]. split; [exact Hb|].
  (* the relation between alpha and beta *)
  pose (ut := @Spec.base_term.t_fk V Ty Sym Fk2 Att2 Empty_set Empty_set Obj fk
                (Spec.base_term.t_var fk_var)).
  assert (Hks : Spec.pi_fk_path_comp.pfc_path_fks V_eq_dec fk_var
                  ut = Some [fk]).
  { unfold ut. cbn. destruct (V_eq_dec fk_var fk_var) as [_|C]; [reflexivity|contradiction]. }
  assert (Hend : Spec.pi_fk_path_comp.pfc_path_end En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t [fk] = Some t').
  { cbn. rewrite Hfk. destruct (En2_eq_dec t t) as [_|C]; [reflexivity|contradiction]. }
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_reach_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o fk_var
              ut Hpi HdY HS
              [fk] t j P alpha t' HP Ha Hks Hend) as (j2 & P2 & beta2 & Hev & HP2 & Hb2 & HF).
  pose proof Hev as Hev0.
  unfold ut in Hev. cbn [Spec.pi_fk_sound.pfs_eval] in Hev.
  destruct (V_eq_dec fk_var fk_var) as [_|C]; [|contradiction].
  rewrite Hl, Hk1 in Hev. injection Hev as <-.
  rewrite HP' in HP2. injection HP2 as <-. rewrite Hb in Hb2. injection Hb2 as <-.
  pose proof (Proofs.pi_fk_path_comp_wide_long.pflw_fixed_step_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o fk_var
    (Proofs.pi_fk_path_comp.pfc_faithful_all V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M)
    (Proofs.pi_fk_path_comp_wide_shift.pflw_shift_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    (Proofs.pi_fk_path_comp_wide_kept.pflw_kept_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    Hset) as Hfix.
  pose proof (Proofs.pi_fk_path_comp_wide_long.pflw_agree_path V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o Hpi HdI HdY Hsch HS Hfix fk_var
    ut [fk] t j P alpha t' j1 P' beta
    HP Ha Hks Hend Hev0 HP' Hb) as HA.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P Hpi HP)
    as (_ & HPin & HRT & _).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t' P' Hpi HP')
    as (_ & HP'in & HRT' & _).
  pose proof (nth_error_In _ _ Ha) as Hain.
  pose proof (nth_error_In _ _ Hb) as Hbin.
  (* Step E: the J side of one row. *)
  assert (HE : forall x' x0 w0 u0' rx,
    Spec.pi_fk_path_comp.pfc_path_row Fk2_eq_dec P P' [fk] x' = Some x0 ->
    Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x0 = Some w0 ->
    Proofs.pi_universal_nodup_iface.pun_graft u w0 = Some u0' ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u0' rx ->
    exists w u',
      Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P') x' = Some w
      /\ Proofs.pi_universal_nodup_iface.pun_graft (Spec.base_term.t_fk fk u) w = Some u'
      /\ Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP [] u' rx).
  { intros x' x0 w0 u0' rx H1 H2 H3 H4.
    unfold Spec.pi_fk_path_comp.pfc_path_row in H1.
    destruct (Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P') x') as [w|] eqn:Hw;
      [|discriminate H1].
    unfold Spec.pi_fk_path_comp.pfc_shift in H1. cbn [fold_right] in H1.
    destruct (pun_s07_sat_repr_in _ x' w Hw) as (e & Hwin).
    destruct (Proofs.pi_repr.repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _ En2_eq_dec Fk2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t' _ x' e w HRT' Hwin)
      as (p2 & Ew & Hpe).
    destruct (pun_s07_sat_repr_in _ x0 w0 H2) as (e0 & Hw0in).
    destruct (Proofs.pi_repr.repr_rows_are_paths_proof _ _ _ _ _ _ _ _ _ En2_eq_dec Fk2_eq_dec
                Spec.pi_inst.pi_unit_eq_dec dY fuel _ tt t _ x0 e0 w0 HRT Hw0in)
      as (q & Ew0 & _).
    assert (Hsh : Spec.pi_inst.pi_shift _ _ _ _ _ _ fk w
                  = Spec.pi_repr.fk_path (fk :: p2) (Spec.base_term.t_gen tt)).
    { rewrite Ew, pun_s07_shift_path. reflexivity. }
    rewrite Hsh in H1.
    assert (Hend2 : Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec
                      (Spec.base_mapping.map_dst M) t (fk :: p2) = Some e).
    { cbn [Spec.pi_repr.fk_path_end]. rewrite Hfk.
      destruct (En2_eq_dec t t) as [_|C]; [exact Hpe|contradiction]. }
    destruct (Proofs.pi_universal_nodup_yon2.pun_yon_nf_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
                Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var dI dY fuel size
                M IP o dJ fuelJ JP JT JA DJ u t P (fk :: p2) e x0 w0
                Hset HJ Hpath HP Hend2 H1 H2) as (u1 & u2 & G1 & G2 & Heq).
    rewrite H3 in G2. injection G2 as <-.
    exists w, u1. split; [reflexivity|]. split.
    { rewrite pun_s07_graft_shift, Hsh. exact G1. }
    apply (pun_s07_eqJ_trans java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP u1 u0' rx);
      [|exact Heq|exact H4].
    rewrite Ew0 in H3.
    rewrite (Proofs.pi_universal_nodup_yon1.pyo_graft_fk_path u q (Spec.base_term.t_gen tt) u eq_refl) in H3.
    injection H3 as <-. rewrite pun_s07_objs_path.
    exact (pun_s07_path_objs En2_eq_dec Fk2_eq_dec M JP u t Hpath). }
  assert (Hs : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
  { pose proof Hpi as Hpi'. unfold Spec.pi_inst.pi_inst in Hpi'.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                Gen_eq_dec dI fuel IP) as [IT|w] eqn:Hs;
      [exists IT; reflexivity | discriminate Hpi']. }
  destruct Hs as [IT HIT].
  split.
  - (* generators *)
    intros s x' en Hm.
    pose proof (Proofs.base_term_type.maps_to_in _ _ _ Hm) as Hin'.
    destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P' beta (s, x') en
                HIT Hpi HP'in Hbin Hin') as (ib & ub & Kb & _ & Rb & Gb).
    destruct (Proofs.pi_fk_path_comp_long.pfl_forall2_key _
                (Proofs.pi_fk_path_comp_reduce.pfc_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
                   Obj En1_eq_dec Fk2_eq_dec P P' [fk] alpha)
                (fun gp ri H => proj1 H) _ _ (s, x') ib HF Kb)
      as (gp & _ & Egp & _ & x1 & Hx1 & Ka').
    rewrite Egp in Hx1, Ka'. cbn [fst snd] in Hx1, Ka'.
    pose proof (Proofs.pi_fk_target_sound.pft_key_lookup_in _ _ _ _ _ _ Ka') as Kin.
    apply (in_map fst) in Kin. cbn [fst] in Kin.
    rewrite (Proofs.pi_fk_path_comp_reduce.pfc_elem_keys V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P alpha Hpi HPin Hain) in Kin.
    destruct (pun_s07_in_assoc (Spec.pi_inst.pi_row_eq_dec En1_eq_dec) _ _ Kin) as (en1 & Hm1).
    destruct (Hgen s x1 en1 Hm1) as (w0 & u0' & xJ & rx & u1 & u2 & Hw0 & Hg0 & Hrx & Heq0
                                     & Hu1 & Hu2 & Hpic).
    destruct (HE x' x1 w0 u0' rx Hx1 Hw0 Hg0 Heq0) as (w & u' & Hw & Hg & Heq).
    destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P alpha (s, x1) en1
                HIT Hpi HPin Hain (Proofs.base_term_type.maps_to_in _ _ _ Hm1))
      as (ia & ua & Ka & _ & Ra & Ga).
    rewrite Ka in Ka'. injection Ka' as <-. rewrite Rb in Ra. injection Ra as <-.
    unfold Spec.base_transform.tf_gen_img in Ga, Gb, Hu1 |- *.
    rewrite (pun_s07_assoc_dec _ (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)) in Hu1.
    rewrite Ga in Hu1. injection Hu1 as <-.
    exists w, u', xJ, rx, ub, u2.
    split; [exact Hw|]. split; [exact Hg|]. split; [exact Hrx|]. split; [exact Heq|].
    split; [rewrite (pun_s07_assoc_dec _ (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)); exact Gb|].
    split; [exact Hu2|exact Hpic].
  - (* nulls *)
    intros x' att ty Hm.
    pose proof (Proofs.base_term_type.maps_to_in _ _ _ Hm) as Hin'.
    apply (in_map fst) in Hin'. cbn [fst] in Hin'.
    rewrite <- (Proofs.pi_universal_nodup_base.pun_tf_sk_keys V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P' beta Hpi HP'in Hbin) in Hin'.
    rewrite (Proofs.pi_fk_path_comp_want.pfw_alpha_keys V Ty Sym En1 Fk1 Att1 En2 Fk2
                 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P' beta Hpi HP'in Hbin) in Hin'.
    destruct (HA x' att Hin') as (x0 & wb & v & Hrow0 & Hwb & Hv & HW).
    destruct (Proofs.pi_universal_nodup_s09_lemmas.pun_s09_maps_of_keys _ _ _ _ _
                (Proofs.pi_universal_nodup_base.pun_tf_sk_keys V Ty Sym En1 Fk1 Att1 En2 Fk2
                   Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                   En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                   Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P alpha Hpi HPin Hain) Hv)
      as (ty0 & Hm0).
    destruct (Hnull x0 att ty0 Hm0) as (w0 & u0' & xJ & rx & u1 & u2 & Hw0 & Hg0 & Hrx & Heq0
                                        & Hu1 & Hu2 & Hpic).
    rewrite Hv in Hu1. injection Hu1 as <-.
    destruct (HE x' x0 w0 u0' rx Hrow0 Hw0 Hg0 Heq0) as (w & u' & Hw & Hg & Heq).
    exists w, u', xJ, rx, wb, u2.
    split; [exact Hw|]. split; [exact Hg|]. split; [exact Hrx|]. split; [exact Heq|].
    split; [exact Hwb|]. split; [exact Hu2|].
    exact (Proofs.pi_universal_nodup_claims.pun_pic_trans V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls
             java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             Gen_eq_dec Sk_eq_dec Obj_eq_dec IP wb v u2
             (Proofs.pi_universal_nodup_wide_bridge.pwb_lit_pic java_tys obj_test V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec IP wb v HW) Hpic).
Qed.

Print Assumptions pun_step_onto_HS_proof.
