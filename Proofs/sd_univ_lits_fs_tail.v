(* sd-universal-lits: proof of the lits gap
   Proofs.sd_univ_lits_reduce.sdul_gap_fs_tail (sdul_gap_fs_tail_proof).

   The body is a port of the plain proof
   Proofs/sd_univ_gap_fs.v, with three lits replacements for its plain gaps:
     B_sort  sdulft_B_sort       for sdg_trans_sort (entity sorts transport)
     B_nf    sdulft_B_nf         for sdg_trans_nf, via dpse_gap_cong2_proof,
                                 monotonicity into pcd_th_dst, ec_F2_pu_proof
     C       sdulc_counit_ty_lits_proof  for sdg_counit_ty (port of
                                 Proofs/sd_nat_gap_counit_ty.v run in the
                                 declared collage pi_declare (inst_collage J) l)
   Nothing assumed: no admit, no axiom declarations. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sigma_pres Spec.sigma_trans Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_transform_id_comp Spec.base_saturate_correct
  Spec.base_decide_sound Spec.sd_natural Spec.sd_natural_lits Spec.delta_trans
  Spec.delta_inst_valid.
From CqlCoq Require Proofs.base_term_type Proofs.base_talg
  Proofs.sigma_tables Proofs.sigma_trans Proofs.sigma_pres
  Proofs.sigma_pointwise Proofs.delta_functor Proofs.delta_inst_valid
  Proofs.sigma_sat_presents Proofs.base_transform_id_comp Proofs.sd_unit
  Proofs.sd_counit Proofs.sd_base Proofs.sd_triangles Proofs.sd_natural
  Proofs.sd4_ent_conserv Proofs.sd_univ_lits_entity
  Proofs.sd_univ_lits_reduce Proofs.declare_monotone.

From CqlCoq Require Spec.base_decide_free Spec.base_decide_cong
  Proofs.prov_eq_transform_cong Proofs.map_trans_respects_tables
  Proofs.sd_nat_gap_dt_finishes Proofs.delta_pres_shift_eqs_reduce
  Proofs.delta_pres_shift_eqs_reduce2 Proofs.delta_pres_shift_eqs_gap_cong
  Proofs.sd_nat_gap_trans_nf Proofs.sd_tri_gap_dt_gens
  Spec.prov_eq_cong_declared Spec.declare_monotone Spec.pi_universal
  Spec.base_transform_check Spec.base_sig Spec.pi_inst
  Proofs.sd_nat_gap_counit_ty Proofs.sd_univ_lits_entity.

Set Warnings "-register-all".

(* Entity conservativity (item A, proved in Proofs/sd4_ent_conserv.v):
   an entity-sorted equation provable with literals declared is provable in
   the plain collage. Used through ec_F1_ent / ec_F2 / ec_F2_pu. *)
Check Proofs.sd4_ent_conserv.ec_F1_ent_proof.
Check Proofs.sd4_ent_conserv.ec_F2_proof.
Check Proofs.sd4_ent_conserv.ec_F2_pu_proof.

(* Step 4 of the port needs this: plain provability in P gives
   provability with the images' values declared (pu_eq_with, js = []).
   It turns the plain conclusion pres_provable J w b of GEN/SK into the
   pu_eq_with conjunct of tf_prov_same_lits. *)
Lemma sdulft_pres_to_eq_with
    {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Vd   : forall x y : V,   {x = y} + {x <> y})
    (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd  : forall x y : Sk,  {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End  : forall x y : En,  {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_saturate_correct.pres_provable Vd Tyd Symd Fkd Attd Gend Skd Objd
    End P u v ->
  Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd Gend
    Skd Objd End P [] u v.
Proof.
  intros H. unfold Spec.pi_universal.pu_eq_with.
  rewrite Proofs.declare_monotone.dm_pu_th.
  apply (Proofs.declare_monotone.declare_monotone_provable_proof
           V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
           (Spec.base_collage.inst_collage P) []
           (Spec.declare_monotone.dm_declared java_tys obj_test Tyd P []
              [u; v]) [] u v).
  - intros x Hx. destruct Hx.
  - rewrite Proofs.declare_monotone.dm_pd_nil. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* B_sort: an entity-sorted term of g's source goes to an      *)
(* entity-sorted term of g's target, in the plain theories, when the    *)
(* generator images have their sorts with literals declared.            *)
(* Entity terms are built from generators and foreign keys only.        *)
(* ------------------------------------------------------------------ *)
Section BSort.
  Import Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Context (Vd   : forall x y : V,   {x = y} + {x <> y}).
  Context (Tyd  : forall x y : Ty,  {x = y} + {x <> y}).
  Context (Symd : forall x y : Sym, {x = y} + {x <> y}).
  Context (Fkd  : forall x y : Fk,  {x = y} + {x <> y}).
  Context (Attd : forall x y : Att, {x = y} + {x <> y}).
  Context (Gen1d : forall x y : Gen1, {x = y} + {x <> y}).
  Context (Sk1d  : forall x y : Sk1,  {x = y} + {x <> y}).
  Context (Gen2d : forall x y : Gen2, {x = y} + {x <> y}).
  Context (Sk2d  : forall x y : Sk2,  {x = y} + {x <> y}).
  Context (Objd : forall x y : Obj, {x = y} + {x <> y}).
  Context (End  : forall x y : En,  {x = y} + {x <> y}).
  Context (java_tys : list (Ty * Cls))
          (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict).

  Lemma sdulft_fk_lk : forall (P1 : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
      (P2 : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) k,
    inst_sch P1 = inst_sch P2 ->
    sym_lookup Ty En Sym Fk Att Gen1 Sk1 Obj Tyd Symd Fkd Attd Gen1d Sk1d Objd
      (h_fk Ty Sym Fk Att Gen1 Sk1 Obj k)
      (kb_syms (Spec.base_saturate_correct.col_theory (inst_collage P1)))
    = (sym_lookup Ty En Sym Fk Att Gen2 Sk2 Obj Tyd Symd Fkd Attd Gen2d Sk2d Objd
        (h_fk Ty Sym Fk Att Gen2 Sk2 Obj k)
        (kb_syms (Spec.base_saturate_correct.col_theory (inst_collage P2)))).
  Proof.
    intros P1 P2 k Hs.
    pose proof (@Proofs.prov_eq_transform_cong.lk_syms_fk V Ty En Sym Fk Att
                  Obj Tyd Symd Fkd Attd Objd Gen1 Sk1 Gen1d Sk1d
                  (inst_collage P1) k) as E1.
    pose proof (@Proofs.prov_eq_transform_cong.lk_syms_fk V Ty En Sym Fk Att
                  Obj Tyd Symd Fkd Attd Objd Gen2 Sk2 Gen2d Sk2d
                  (inst_collage P2) k) as E2.
    unfold Proofs.prov_eq_transform_cong.lk in E1, E2.
    cbn [Spec.base_saturate_correct.col_theory col_to_kb kb_syms].
    rewrite E1, E2. cbn [inst_collage col_fks sch_collage]. rewrite Hs.
    destruct (assoc_lookup Fkd k _); reflexivity.
  Qed.

  Lemma sdulft_B_sort : forall (g : transform V Ty En Sym Fk Att Gen1 Sk1
                                     Gen2 Sk2 Obj),
    inst_sch (tf_src g) = inst_sch (tf_dst g) ->
    (forall a en v,
       Spec.base_term_type.maps_to (inst_gens (tf_src g)) a en ->
       tf_gen_img Gen1d g a = Some v ->
       Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd
         Gen2d Sk2d Objd End (tf_dst g) [] v = Some (inr en)) ->
    forall t b en,
      sort_of Vd Tyd Symd Fkd Attd Gen1d Sk1d Objd End
        (Spec.base_saturate_correct.col_theory (inst_collage (tf_src g)))
        [] t = Some (inr en) ->
      tf_apply Gen1d Sk1d g t = inl b ->
      sort_of Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd End
        (Spec.base_saturate_correct.col_theory (inst_collage (tf_dst g)))
        [] b = Some (inr en).
  Proof.
    intros g Hs Hg t.
    induction t as [x|f args|a u IHu|k u IHu|g0|s|o ty]; intros b en H Hb.
    - unfold sort_of in H. cbn in H. discriminate H.
    - unfold sort_of in H.
      destruct (Proofs.map_trans_respects_tables.ksort_sym_inv _ _ _ _ _ H)
        as [ss [Hl _]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sym_shape
                  _ f ss (inr en) Hl) as [d [c0 [_ E]]].
      discriminate E.
    - unfold sort_of in H.
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ H)
        as [s0 [Hl _]].
      apply Proofs.map_trans_respects_tables.lk_in in Hl.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_att_shape
                  _ a [s0] (inr en) Hl)
        as [e0 [ty0 [_ [E _]]]].
      discriminate E.
    - cbn [tf_apply] in Hb.
      destruct (tf_apply Gen1d Sk1d g u) as [w|] eqn:Ew; [|discriminate Hb].
      injection Hb as <-.
      unfold sort_of in H.
      destruct (Proofs.map_trans_respects_tables.ksort_fk_inv _ _ _ _ _ H)
        as [s0 [Hl Hu]].
      assert (Hl' := Hl).
      apply Proofs.map_trans_respects_tables.lk_in in Hl'.
      assert (Hs0 : exists e, s0 = inr e).
      { cbn [Spec.base_saturate_correct.col_theory col_to_kb kb_syms] in Hl'.
        unfold kb_syms_of in Hl'.
        rewrite !in_app_iff in Hl'.
        unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
          kb_gen_entries, kb_sk_entries in Hl'.
        destruct Hl' as [Q|[Q|[Q|[Q|[Q|Q]]]]];
          apply in_map_iff in Q; destruct Q as [p [Heq _]];
          inversion Heq; subst; eexists; reflexivity. }
      destruct Hs0 as [e0 ->].
      unfold sort_of.
      apply (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ (inr e0)).
      + rewrite <- (sdulft_fk_lk _ _ k Hs). exact Hl.
      + exact (IHu w e0 Hu eq_refl).
    - cbn [tf_apply] in Hb.
      destruct (tf_gen_img Gen1d g g0) as [v|] eqn:Ev; [|discriminate Hb].
      injection Hb as <-.
      unfold sort_of in H. cbn [kb_sort] in H.
      pose proof (@Proofs.prov_eq_transform_cong.lk_syms_gen V Ty En Sym Fk
                    Att Obj Tyd Symd Fkd Attd Objd Gen1 Sk1 Gen1d Sk1d
                    (inst_collage (tf_src g)) g0) as E1.
      unfold Proofs.prov_eq_transform_cong.lk in E1.
      cbn [Spec.base_saturate_correct.col_theory col_to_kb kb_syms] in H.
      rewrite E1 in H.
      cbn [inst_collage col_gens sch_collage app] in H.
      destruct (assoc_lookup Gen1d g0 (inst_gens (tf_src g))) as [e1|] eqn:Ea;
        cbn in H; [|discriminate H].
      injection H as ->.
      pose proof (Hg g0 en v
                    (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ Ea)
                    Ev) as Hv.
      unfold Spec.pi_universal.pu_sort_with in Hv.
      exact (Proofs.sd_univ_lits_entity.sdule_pu_ent Vd Tyd Symd Fkd Attd
               Gen2d Sk2d Objd End Cls java_tys obj_test _ _ _ _ _ _ Hv).
    - unfold sort_of in H. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  (kb_syms _))
        as [[[|s1 ss] r]|] eqn:E; try discriminate H.
      injection H as ->.
      apply Proofs.map_trans_respects_tables.lk_in in E.
      destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_sk_shape
                  _ s _ _ E) as [ty0 [E2 _]].
      discriminate E2.
    - unfold sort_of in H.
      apply Proofs.map_trans_respects_tables.ksort_obj_inv in H.
      apply Proofs.map_trans_respects_tables.lk_obj_out in H.
      destruct H as [E _]. discriminate E.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* B_nf helpers.                                                     *)
  (* ---------------------------------------------------------------- *)
  Local Abbreviation ptv2 := (fun (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      (ts : list (term V Ty Sym Fk Att Gen2 Sk2 Obj)) =>
    Spec.pi_universal.pu_term_values java_tys obj_test Tyd
      (Spec.base_sig.sig_sorts (col_sig (inst_collage P))) ts).

  Lemma sdulft_ptv_incl : forall {G S : Type} (sorts : list Ty)
      (ts1 ts2 : list (term V Ty Sym Fk Att G S Obj)),
    incl ts1 ts2 ->
    incl (Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts ts1)
         (Spec.pi_universal.pu_term_values java_tys obj_test Tyd sorts ts2).
  Proof.
    intros G S sorts ts1 ts2 H x Hx.
    unfold Spec.pi_universal.pu_term_values in *.
    apply filter_In in Hx. destruct Hx as [Hx Hf].
    apply filter_In. split; [|exact Hf].
    apply in_flat_map in Hx. destruct Hx as [t [Ht Hx]].
    apply in_flat_map. exists t. split; [apply H; exact Ht|exact Hx].
  Qed.

  Lemma sdulft_assoc_in : forall {K X : Type}
      (kd : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v,
    assoc_lookup kd k l = Some v -> In (k, v) l.
  Proof.
    intros K X kd l k v. induction l as [|[k' v'] l IH]; intro H;
      [discriminate H|].
    simpl in H. destruct (kd k k') as [->|n].
    - injection H as ->. left. reflexivity.
    - right. exact (IH H).
  Qed.

  Lemma sdulft_pcd_as_pu : forall (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) js,
    Spec.prov_eq_cong_declared.pcd_th_dst P js
    = Spec.pi_universal.pu_th_with java_tys obj_test Tyd P js [].
  Proof.
    intros P js. unfold Spec.prov_eq_cong_declared.pcd_th_dst,
      Spec.pi_universal.pu_th_with.
    cbn [Spec.pi_universal.pu_term_values flat_map filter].
    rewrite app_nil_r. reflexivity.
  Qed.

  Lemma sdulft_sort_to_pcd : forall (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      js u s,
    incl (ptv2 P [u]) js ->
    Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd
      Gen2d Sk2d Objd End P [] u = Some s ->
    Spec.prov_eq_cong_declared.pcd_sort Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd
      End (Spec.prov_eq_cong_declared.pcd_th_dst P js) u = Some s.
  Proof.
    intros P js u s Hi H.
    unfold Spec.prov_eq_cong_declared.pcd_sort. rewrite sdulft_pcd_as_pu.
    unfold Spec.pi_universal.pu_sort_with in H.
    refine (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd
              Gen2d Sk2d Objd End P [] js [u] [] [] u s _ H).
    unfold Spec.declare_monotone.dm_declared. cbn [app].
    intros x Hx. apply in_app_iff. left. apply Hi. exact Hx.
  Qed.

  Lemma sdulft_eq_to_pcd : forall (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      js l r,
    incl (ptv2 P [l; r]) js ->
    Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd
      Gen2d Sk2d Objd End P [] l r ->
    Spec.prov_eq_cong_declared.pcd_eq Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd
      End (Spec.prov_eq_cong_declared.pcd_th_dst P js) l r.
  Proof.
    intros P js l r Hi H.
    unfold Spec.prov_eq_cong_declared.pcd_eq. rewrite sdulft_pcd_as_pu.
    unfold Spec.pi_universal.pu_eq_with in H.
    refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd
              Gen2d Sk2d Objd End P [] js [l; r] [] [] l r _ H).
    unfold Spec.declare_monotone.dm_declared. cbn [app].
    intros x Hx. apply in_app_iff. left. apply Hi. exact Hx.
  Qed.

  Definition sdulft_imgs (g : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) :=
    map snd (tf_gens g) ++ map snd (tf_sks g) ++
    flat_map (fun e =>
      match tf_apply Gen1d Sk1d g (ieq_lhs e), tf_apply Gen1d Sk1d g (ieq_rhs e) with
      | inl l, inl r => [l; r]
      | _, _ => []
      end) (inst_eqs (tf_src g)).

  Definition sdulft_js (g : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : list (Obj * Ty) :=
    Proofs.delta_pres_shift_eqs_reduce2.dpse_col_values (tf_src g)
    ++ ptv2 (tf_dst g) (sdulft_imgs g).

  Lemma sdulft_js_img : forall g ts,
    incl ts (sdulft_imgs g) -> incl (ptv2 (tf_dst g) ts) (sdulft_js g).
  Proof.
    intros g ts Hi x Hx. unfold sdulft_js. apply in_app_iff. right.
    exact (sdulft_ptv_incl _ _ _ Hi x Hx).
  Qed.

  Lemma sdulft_weak_valid : forall g,
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test Vd Tyd Symd Fkd
      Attd Gen1d Sk1d Gen2d Sk2d Objd End g ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_weak_valid V Ty En Sym Fk Att
      Gen1 Sk1 Gen2 Sk2 Obj Vd Tyd Symd Fkd Attd Gen1d Sk1d Gen2d Sk2d Objd
      End (sdulft_js g) g.
  Proof.
    intros g [[Htg Hts] [_ [Hgs [Hss Hresp]]]].
    split; [|split].
    - intros g0 en Hm.
      destruct (Htg g0 (Proofs.sd_nat_gap_trans_nf.sdng2_maps_to_has_key _ _ _ Hm))
        as [v Hv].
      exists v. split; [exact Hv|].
      apply sdulft_sort_to_pcd; [|exact (Hgs g0 en v Hm Hv)].
      apply sdulft_js_img. intros t [<-|[]].
      unfold sdulft_imgs. apply in_app_iff. left.
      apply in_map_iff. exists (g0, v). split; [reflexivity|].
      exact (sdulft_assoc_in _ _ _ _ Hv).
    - intros s0 ty Hm.
      destruct (Hts s0 (Proofs.sd_nat_gap_trans_nf.sdng2_maps_to_has_key _ _ _ Hm))
        as [v Hv].
      exists v. split; [exact Hv|].
      apply sdulft_sort_to_pcd; [|exact (Hss s0 ty v Hm Hv)].
      apply sdulft_js_img. intros t [<-|[]].
      unfold sdulft_imgs. apply in_app_iff. right. apply in_app_iff. left.
      apply in_map_iff. exists (s0, v). split; [reflexivity|].
      exact (sdulft_assoc_in _ _ _ _ Hv).
    - intros e He _.
      destruct (Hresp e He) as [l [r [[Hl Hr] Hlr]]].
      unfold Spec.base_transform_check.tfc_trans in Hl, Hr.
      exists l, r. split; [exact Hl|]. split; [exact Hr|].
      apply sdulft_eq_to_pcd; [|exact Hlr].
      apply sdulft_js_img. intros t Ht.
      unfold sdulft_imgs. apply in_app_iff. right. apply in_app_iff. right.
      apply in_flat_map. exists e. split; [exact He|].
      rewrite Hl, Hr. exact Ht.
  Qed.

  Lemma sdulft_en_to_sort_with : forall (P : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
      en a,
    Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gen1d Sk1d
      Objd End P en a ->
    Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fkd Attd
      Gen1d Sk1d Objd End P [] a = Some (inr en).
  Proof.
    intros P en a H. unfold Spec.pi_universal.pu_sort_with.
    rewrite Proofs.declare_monotone.dm_pu_th.
    apply (Proofs.declare_monotone.declare_monotone_sort_proof
             V Ty En Sym Fk Att Gen1 Sk1 Obj Vd Tyd Symd Fkd Attd Gen1d Sk1d
             Objd End (Spec.base_collage.inst_collage P) []
             (Spec.declare_monotone.dm_declared java_tys obj_test Tyd P []
                [a]) [] a (inr en)).
    - intros x Hx. destruct Hx.
    - rewrite Proofs.declare_monotone.dm_pd_nil. exact H.
  Qed.

  (* B_nf: the lits version of Proofs.sd_gaps.sdg_trans_nf. *)
  Lemma sdulft_B_nf :
    forall (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
           (J1 : sat_tables V Ty En Sym Fk Att Gen1 Sk1 Obj)
           (J2 : sat_tables V Ty En Sym Fk Att Gen2 Sk2 Obj)
           (en : En) (x : nat)
           (a r : term V Ty Sym Fk Att Gen1 Sk1 Obj)
           (b b' : term V Ty Sym Fk Att Gen2 Sk2 Obj),
    inst_sch (tf_src t) = inst_sch (tf_dst t) ->
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gen1d Sk1d
      Objd End (tf_src t) J1 ->
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gen2d Sk2d
      Objd End (tf_dst t) J2 ->
    Spec.sd_natural_lits.sdn_tf_valid_lits java_tys obj_test Vd Tyd Symd Fkd
      Attd Gen1d Sk1d Gen2d Sk2d Objd End t ->
    Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gen1d Sk1d
      Objd End (tf_src t) en a ->
    talg_nf Fkd Gen1d J1 a = Some x ->
    sat_repr J1 x = Some r ->
    tf_apply Gen1d Sk1d t a = inl b ->
    tf_apply Gen1d Sk1d t r = inl b' ->
    talg_nf Fkd Gen2d J2 b = talg_nf Fkd Gen2d J2 b'.
  Proof.
    intros t J1 J2 en x a r b b' hsch HP1 HP2 hval Ha Hx Hr Hb Hb'.
    pose proof hval as [[Htg Hts] [_ [Hgs [Hss Hresp]]]].
    destruct HP1 as (Hnd1 & Hrep1 & Hall1 & _ & _ & _).
    destruct HP2 as (_ & _ & Hall2 & Hone2 & _ & _).
    destruct (Hall1 en a Ha) as [x' [r' [Hx' [Hin' Hp']]]].
    rewrite <- Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf in Hx'.
    rewrite Hx in Hx'. injection Hx' as <-.
    unfold sat_repr in Hr.
    destruct (key_lookup Nat.eq_dec x (sat_rows J1)) as [[e0 r0]|] eqn:Ek;
      [|discriminate].
    injection Hr as Er.
    pose proof (Proofs.sd_nat_gap_trans_nf.sdng2_key_lookup_in _ _ _ _ Ek) as Hin0.
    pose proof (Proofs.sd_nat_gap_trans_nf.sdng2_nodup_fst _ _ _ _ Hnd1 Hin0 Hin')
      as E0.
    injection E0 as Ee Er'. rewrite Er in Er'. subst r'.
    (* t(a) and t(r) are provably equal in the target, plainly *)
    pose proof (sdulft_en_to_sort_with _ _ _ Ha) as HsA.
    pose proof (sdulft_pres_to_eq_with java_tys obj_test Vd Tyd Symd Fkd Attd
                  Gen1d Sk1d Objd End _ _ _ Hp') as HpA.
    assert (Hcov : Proofs.delta_pres_shift_eqs_reduce2.dpse_vals_cover
                     (sdulft_js t) (tf_src t) (tf_dst t)).
    { intros p Hp. left. unfold sdulft_js. apply in_app_iff. left. exact Hp. }
    destruct (Proofs.delta_pres_shift_eqs_gap_cong.dpse_gap_cong2_proof
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
                Vd Tyd Symd Fkd Attd Gen1d Sk1d Gen2d Sk2d Objd End
                (sdulft_js t) t Hcov hsch (sdulft_weak_valid t hval)
                a r (inr en) HsA HpA)
      as [u [u' [Hu [Hu' [Heq [Hsu _]]]]]].
    rewrite Hb in Hu. injection Hu as <-.
    rewrite Hb' in Hu'. injection Hu' as <-.
    assert (Hsu2 : sort_of Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd End
                     (Spec.pi_universal.pu_th_with java_tys obj_test Tyd
                        (tf_dst t) (sdulft_js t) [b; b']) [] b = Some (inr en)).
    { unfold Spec.pi_universal.pu_sort_with in Hsu.
      refine (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
                _ _ _ _ _ _ _ _ _ _ java_tys obj_test Vd Tyd Symd Fkd Attd
                Gen2d Sk2d Objd End (tf_dst t) (sdulft_js t) (sdulft_js t)
                [b] [b; b'] [] b (inr en) _ Hsu).
      unfold Spec.declare_monotone.dm_declared.
      intros y Hy. apply in_app_iff in Hy. apply in_app_iff.
      destruct Hy as [Hy|Hy]; [left; exact Hy|right].
      refine (sdulft_ptv_incl _ [b] [b; b'] _ y Hy).
      intros z [<-|[]]. left. reflexivity. }
    pose proof (Proofs.sd4_ent_conserv.ec_F2_pu_proof V Ty En Sym Fk Att Gen2
                  Sk2 Obj Cls Vd Tyd Symd Fkd Attd Gen2d Sk2d Objd End
                  java_tys obj_test (tf_dst t) (sdulft_js t) [b; b'] b b' en
                  Hsu2 Heq) as Hpu.
    (* both have entity en in the target *)
    pose proof (sdulft_B_sort t hsch Hgs a b en Ha Hb) as Kw.
    pose proof (Hrep1 x en r Hin') as Hre.
    pose proof (sdulft_B_sort t hsch Hgs r b' en Hre Hb') as Kw'.
    destruct (Hall2 en b Kw) as [y [rb [Hy [Hiny Hpy]]]].
    destruct (Hall2 en b' Kw') as [y' [rb' [Hy' [Hiny' Hpy']]]].
    rewrite (Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf Fkd Gen2d J2 b).
    rewrite (Proofs.sd_tri_gap_dt_gens.sdg2_talg_nf_sat_nf Fkd Gen2d J2 b').
    rewrite Hy. rewrite Hy'. f_equal.
    apply (Hone2 y y' en en rb rb' Hiny Hiny').
    eapply pv_trans; [apply pv_symm; exact Hpy|].
    eapply pv_trans; [exact Hpu|exact Hpy'].
  Qed.
End BSort.



(* ------------------------------------------------------------------ *)
(* C: the counit on a term of a type, lits version.           *)
(* Port of Proofs/sd_nat_gap_counit_ty.v: the input sort is taken with  *)
(* b's values declared (pu_sort_with), the output equation likewise     *)
(* (pu_eq_with). The core runs in pi_declare (inst_collage JP) l.       *)
(* ------------------------------------------------------------------ *)

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.

Definition sdulc_counit_ty_lits : Prop :=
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
         (fk_var : V)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (k : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj)
         (b : Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj) (ty : Ty)
         (v : Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj),
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M) JP ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec
      dJ fuelJ JP = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
    = Spec.base_talg.ta_ok JA ->
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA = Spec.sd_counit.sdr_ok k ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En2_eq_dec JP [] b = Some (inl ty) ->
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec JA JT b
    = Spec.delta_inst.dl_ok v ->
    exists u w,
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
        (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v)
      = Spec.base_translate.tr_ok u /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.sd_counit.sdo_trans k) u = inl w /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En2_eq_dec JP [] w b.


Section sdulc_Core.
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
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj.
  Variable k : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj.
  Variable l : list (Obj * Ty).

  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation tmD2 := (term V Ty Sym Fk2 Att2 (Spec.delta_inst.delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation IY := (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1
                              En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec Att2_eq_dec
                              Gen_eq_dec Sk_eq_dec JA JT).
  Local Abbreviation DC := (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1
                              Att2 Sk Obj).
  Local Abbreviation MT := (Spec.base_translate.map_trans_term V_eq_dec
                              Fk1_eq_dec Att1_eq_dec M).
  Local Abbreviation TF := (Spec.base_transform.tf_apply
                              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                              (Spec.sd_counit.sdo_trans k)).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
                              Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                              Sk_eq_dec Obj_eq_dec En2_eq_dec
                              (Spec.base_collage.kb_syms_of
                                 (Spec.pi_inst.pi_declare
                                    (Spec.base_collage.inst_collage JP) l)) []).
  Local Abbreviation TH := (Spec.base_saturate_correct.col_theory
                              (Spec.pi_inst.pi_declare
                                 (Spec.base_collage.inst_collage JP) l)).
  Local Abbreviation PP := (Spec.base_decide_sound.provable V_eq_dec
                              Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec TH []).

  Lemma sdulc_lift u w :
    Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec JP u w ->
    PP u w.
  Proof.
    intro H.
    apply (Proofs.declare_monotone.declare_monotone_provable_proof
             V Ty En2 Sym Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
             Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
             (Spec.base_collage.inst_collage JP) [] l [] u w).
    - intros x Hx. destruct Hx.
    - rewrite Proofs.declare_monotone.dm_pd_nil. exact H.
  Qed.

  (* List versions of the inner fixpoints. *)
  Fixpoint sdulc_iy_list (ts : list tm2)
      : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
          (list ttm) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (IY u) (fun u' =>
          Spec.delta_inst.dl_bind (sdulc_iy_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint sdulc_mt_list (l : list tmD)
      : sum (list tmD2) (Spec.base_translate.trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match MT x with
        | Spec.base_translate.tr_err e => inr e
        | Spec.base_translate.tr_ok r =>
            match sdulc_mt_list l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Fixpoint sdulc_tf_list (xs : list tmD2)
      : sum (list tm2) (Spec.base_transform.tf_missing
                          (Spec.delta_inst.delta_row En1)
                          (Spec.base_talg.talg_gen Sk Att2)) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match TF x with
        | inr e => inr e
        | inl y =>
            match sdulc_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Lemma sdulc_iy_sym f (args : list tm2) :
    IY (t_sym f args) =
    Spec.delta_inst.dl_bind (sdulc_iy_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym f a)).
  Proof.
    cbn [Spec.delta_inst.delta_intoY].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdulc_dc_sym f (args : list ttm) :
    DC (t_sym f args) = t_sym f (map DC args).
  Proof.
    cbn [Spec.delta_trans.dt_convert].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdulc_mt_sym f (args : list tmD) rs :
    sdulc_mt_list args = inl rs ->
    MT (t_sym f args) = Spec.base_translate.tr_ok (t_sym f rs).
  Proof.
    intro Hr. cbn [Spec.base_translate.map_trans_term].
    lazymatch goal with |- context [match ?X with _ => _ end] =>
      replace X with (sdulc_mt_list args); [rewrite Hr; reflexivity|] end.
    clear Hr. first [reflexivity
          | induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdulc_tf_sym f (us : list tmD2) ws :
    sdulc_tf_list us = inl ws ->
    TF (t_sym f us) = inl (t_sym f ws).
  Proof.
    intro Hr. cbn [Spec.base_transform.tf_apply].
    lazymatch goal with |- context [match ?X with _ => _ end] =>
      replace X with (sdulc_tf_list us); [rewrite Hr; reflexivity|] end.
    clear Hr. first [reflexivity
          | induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  (* A term the tables read as a row has an entity sort. *)
  Lemma sdulc_nf_en
      (X : Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (t : tm2) s x :
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_collage.kb_syms_of X) [] t = Some s ->
    Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec JT t = Some x ->
    exists e, s = inr e.
  Proof.
    destruct t as [x0|f args|a u|k0 u|g|s0|o ty]; intros Hs Hx;
      cbn [Spec.base_talg.talg_nf] in Hx; try discriminate Hx.
    - (* foreign key *)
      cbn [Spec.base_decide_cong.kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e1 [e2 [-> ->]]].
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L; [|discriminate Hs] end.
      lazymatch type of Hs with context [if ?c then _ else _] =>
        destruct c; [|discriminate Hs] end.
      injection Hs as <-. exists e2. reflexivity.
    - (* generator *)
      cbn [Spec.base_decide_cong.kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e [-> ->]].
      injection Hs as <-. exists e. reflexivity.
  Qed.

  Definition sdulc_P (b : tm2) : Prop :=
    forall s v, KS b = Some s -> IY b = Spec.delta_inst.dl_ok v ->
    exists u w, MT (DC v) = Spec.base_translate.tr_ok u /\ TF u = inl w /\
      PP b w.

  Lemma sdulc_list (args : list tm2) : forall vs,
    Forall sdulc_P args ->
    (forall a, In a args -> exists s', KS a = Some s') ->
    sdulc_iy_list args = Spec.delta_inst.dl_ok vs ->
    exists us ws, sdulc_mt_list (map DC vs) = inl us /\
      sdulc_tf_list us = inl ws /\
      Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        TH [] args ws.
  Proof.
    induction args as [|a args IH]; intros vs HF Hsa Hl.
    - cbn in Hl. injection Hl as <-. exists [], [].
      split; [reflexivity|]. split; [reflexivity|].
      apply Spec.base_decide_sound.pa_nil.
    - cbn [sdulc_iy_list] in Hl.
      destruct (IY a) as [va|wa] eqn:Ea;
        cbn [Spec.delta_inst.dl_bind] in Hl; [|discriminate Hl].
      destruct (sdulc_iy_list args) as [vs'|wa] eqn:Eas;
        cbn [Spec.delta_inst.dl_bind] in Hl; [|discriminate Hl].
      injection Hl as <-.
      pose proof (Forall_inv HF) as Pa. pose proof (Forall_inv_tail HF) as HFs.
      destruct (Hsa a (or_introl eq_refl)) as [sa Hsa'].
      destruct (Pa sa va Hsa' Ea) as [ua [wa' [Hua [Hwa Hpa]]]].
      destruct (IH vs' HFs (fun a' H => Hsa a' (or_intror H)) eq_refl)
        as [us [ws [Hus [Hws Hps]]]].
      exists (ua :: us), (wa' :: ws).
      split; [cbn [map sdulc_mt_list]; rewrite Hua, Hus; reflexivity|].
      split; [cbn [sdulc_tf_list]; rewrite Hwa, Hws; reflexivity|].
      apply Spec.base_decide_sound.pa_cons; [exact Hpa|exact Hps].
  Qed.

  Lemma sdulc_core :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec JP JT ->
    (forall y ty, In (y, ty) (Spec.base_talg.talg_sks JA) ->
       exists t,
         Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj JT (t_sk y) = Spec.delta_inst.dl_ok t /\
         Spec.base_transform.tf_sk_img
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
           (Spec.sd_counit.sdo_trans k) y = Some t) ->
    forall b, sdulc_P b.
  Proof.
    intros Hpres Himg.
    destruct Hpres as [Hnd [_ [Hall _]]].
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - (* variable: no sort in the empty context *)
      intros x. unfold sdulc_P. intros s v Hs Hv.
      cbn in Hs. discriminate Hs.
    - (* function symbol *)
      intros f args IHs. unfold sdulc_P. intros s v Hs Hv.
      rewrite sdulc_iy_sym in Hv.
      destruct (sdulc_iy_list args) as [vs|wh] eqn:Evs;
        cbn [Spec.delta_inst.dl_bind] in Hv; [|discriminate Hv].
      injection Hv as <-.
      assert (Hsa : forall a, In a args -> exists s', KS a = Some s').
      { intros a Ha.
        exact (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ (t_sym f args) s Hs a Ha). }
      destruct (sdulc_list args vs IHs Hsa Evs) as [us [ws [Hus [Hws Hps]]]].
      exists (t_sym f us), (t_sym f ws).
      split; [rewrite sdulc_dc_sym; exact (sdulc_mt_sym f _ us Hus)|].
      split; [exact (sdulc_tf_sym f us ws Hws)|].
      idtac.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_sym f args) (t_sym f ws) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + exact Hps.
    - (* attribute *)
      intros a arg _. unfold sdulc_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv.
      destruct (Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec JT arg) as [x|] eqn:Ex;
        cbn [Spec.delta_inst.dl_of_option Spec.delta_inst.dl_bind] in Hv;
        [|discriminate Hv].
      unfold Spec.base_talg.talg_att_value in Hv.
      destruct (Spec.base_talg.talg_gen_mem Att2_eq_dec Sk_eq_dec (inr (x, a))
                  (Spec.base_talg.talg_sks JA)) eqn:Em;
        cbn [Spec.delta_inst.dl_of_option] in Hv; [|discriminate Hv].
      injection Hv as <-.
      destruct (proj1 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk_eq_dec _ _) Em)
        as [tyx Hin].
      destruct (Himg _ _ Hin) as [t [Ht Hkt]].
      cbn [Spec.delta_inst.delta_reprT] in Ht.
      destruct (Spec.base_saturate.sat_repr JT x) as [r|] eqn:Er;
        cbn in Ht; [|discriminate Ht].
      injection Ht as <-.
      exists (t_sk (inr (x, a))), (t_att a r).
      split; [reflexivity|].
      split; [cbn [Spec.base_transform.tf_apply]; rewrite Hkt; reflexivity|].
      destruct (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ Hs arg (or_introl eq_refl)) as [s' Hs'].
      destruct (sdulc_nf_en _ arg s' x Hs' Ex) as [e ->].
      destruct (Hall e arg
                (Proofs.sd_univ_lits_entity.sdule_ent_sort V_eq_dec Ty_eq_dec
                   Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                   Obj_eq_dec En2_eq_dec (Spec.base_collage.inst_collage JP)
                   l [] arg e Hs')) as [x' [r' [Hx' [Hrow Hp]]]].
      rewrite Proofs.sd_base.sdb_talg_nf_sat_nf in Ex.
      rewrite Ex in Hx'. injection Hx' as <-.
      pose proof (Proofs.sd_base.sdb_sat_repr_row JT x e r' Hnd Hrow) as Er'.
      rewrite Er in Er'. injection Er' as <-.
      idtac.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_att a arg) (t_att a r) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + cbn [term_args].
        apply Spec.base_decide_sound.pa_cons;
          [exact (sdulc_lift _ _ Hp)|apply Spec.base_decide_sound.pa_nil].
    - (* foreign key: intoY stops *)
      intros k0 arg _. unfold sdulc_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv. discriminate Hv.
    - (* generator: intoY stops *)
      intros g. unfold sdulc_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv. discriminate Hv.
    - (* labelled null *)
      intros s0. unfold sdulc_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv.
      unfold Spec.base_talg.talg_sk_value in Hv.
      destruct (Spec.base_talg.talg_gen_mem Att2_eq_dec Sk_eq_dec (inl s0)
                  (Spec.base_talg.talg_sks JA)) eqn:Em;
        cbn [Spec.delta_inst.dl_of_option] in Hv; [|discriminate Hv].
      injection Hv as <-.
      destruct (proj1 (Proofs.base_talg.talg_gen_mem_iff Att2_eq_dec Sk_eq_dec _ _) Em)
        as [tyx Hin].
      destruct (Himg _ _ Hin) as [t [Ht Hkt]].
      cbn [Spec.delta_inst.delta_reprT] in Ht. injection Ht as <-.
      exists (t_sk (inl s0)), (t_sk s0).
      split; [reflexivity|].
      split; [cbn [Spec.base_transform.tf_apply]; rewrite Hkt; reflexivity|].
      idtac.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
    - (* external value *)
      intros o ty0. unfold sdulc_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv. injection Hv as <-.
      exists (t_obj o ty0), (t_obj o ty0).
      split; [reflexivity|]. split; [reflexivity|].
      idtac.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
  Qed.

End sdulc_Core.

Lemma sdulc_counit_ty_lits_proof : sdulc_counit_ty_lits.
Proof.
  unfold sdulc_counit_ty_lits.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ dv d fuel M JP JT JA k b ty v
    _ _ HdJ HJT HJA Hk Hsort Hv.
  pose proof (Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En2_eq_dec dJ fuelJ JP JT HdJ HJT) as Hpres.
  (* the counit's pieces *)
  destruct (Proofs.sd_counit.sd_counit_inv Hk) as [HD [Hs _]].
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hs)
    as [Hsp _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M (Spec.delta_inst.dlo_pres (Spec.sd_counit.sdo_delta k))
              (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k))) Hsp)
    as [_ [EJsks _]].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _
              (Spec.sd_counit.sdo_delta k) HD)
    as [_ EDs].
  (* every labelled null of J's type algebra has an image under k *)
  assert (Himg : forall y ty0, In (y, ty0) (Spec.base_talg.talg_sks JA) ->
    exists t,
      Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj JT (t_sk y) = Spec.delta_inst.dl_ok t /\
      Spec.base_transform.tf_sk_img
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.sd_counit.sdo_trans k) y = Some t).
  { intros y ty0 Hy.
    assert (Hin : In (y, ty0) (Spec.base_instance.inst_sks
                    (Spec.sigma_tables.sgt_out_pres (Spec.sd_counit.sdo_sigma k)))).
    { rewrite EJsks, EDs. exact Hy. }
    exact (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             dv d fuel M JP JT JA k y ty0 Hk Hin). }
  set (l := Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
              JP [] [b]).
  pose proof (sdulc_core V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec M JP JT JA k l Hpres Himg b) as Hc.
  unfold sdulc_P in Hc.
  unfold Spec.pi_universal.pu_sort_with in Hsort.
  rewrite Proofs.declare_monotone.dm_pu_th in Hsort.
  destruct (Hc (inl ty) v Hsort Hv) as [u [w [H1 [H2 H3]]]].
  exists u, w. split; [exact H1|]. split; [exact H2|].
  unfold Spec.pi_universal.pu_eq_with.
  rewrite Proofs.declare_monotone.dm_pu_th.
  apply (Proofs.declare_monotone.declare_monotone_provable_proof
           V Ty En2 Sym Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
           (Spec.base_collage.inst_collage JP) l
           (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
              JP [] [w; b]) [] w b).
  - unfold l, Spec.declare_monotone.dm_declared. cbn [app].
    apply sdulft_ptv_incl. intros z [<-|[]]. right. left. reflexivity.
  - apply Spec.base_decide_sound.pv_symm. exact H3.
Qed.

(* The target: port of Proofs/sd_univ_gap_fs.v with B_sort, B_nf, C. *)
Lemma sdul_gap_fs_tail_proof : Proofs.sd_univ_lits_reduce.sdul_gap_fs_tail.
Proof.
  unfold Proofs.sd_univ_lits_reduce.sdul_gap_fs_tail.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 g
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Egs Egd Hg u dg k Hu Hdg Hk.
  (* ---- ends of the given runs ---- *)
  destruct (Proofs.sd_triangles.sdt_unit_shape V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I s1 K
              u Hs1 HK Hu) as [Eus EuK].
  destruct (Proofs.sd_unit.sdu_run_inv Hu) as [Usrc [Udst _]].
  destruct (Proofs.sd_natural.sdn_dt_ends _ _ _ _ _ _ _ Hdg)
    as [F1 [F2 [G1 G2]]].
  rewrite HK in F1. injection F1 as F1.
  rewrite HD in F2. injection F2 as F2.
  rewrite <- F1 in G1. rewrite <- F2 in G2.
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
              Obj_eq_dec oB dB fuelB M _ _ _ k Hk)
    as [EkD [EkS [Eksrc [Ekdst _]]]].
  rewrite HD in EkD. injection EkD as EkD.
  rewrite <- EkD, Hs2 in EkS. injection EkS as EkS.
  rewrite <- EkS in Eksrc.
  (* ---- names of the presentations ---- *)
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 Hs1) as PP1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M I _ PP1) as [Hn1 Hk1].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
                     _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                     Att1_eq_dec M I _) PP1) as [Esch1 _].
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oB dB fuelB M _ s2 Hs2) as PP2.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _ PP2) as [Hn2 _].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M _ _ K HK)
    as [EKg EKs].
  destruct (Proofs.delta_functor.df_delta_inst_pres
              _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M _ _ D HD)
    as [EDg _].
  (* ---- tables present their instances ---- *)
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 HdA Hs1) as SP1.
  pose proof (Proofs.sd_natural.sdn_presents_of_saturate
                _ _ _ _ _ _ _ _ _ _ _ _ _ HdJ HT) as SPJ.
  pose proof SP1 as [ND1 [Hent1 _]].
  pose proof SPJ as [NDJ [_ [HallJ _]]].
  pose proof SP1 as SP1g. rewrite <- Egs in SP1g.
  pose proof SPJ as SPJg. rewrite <- Egd in SPJg.
  pose proof HI as [HschI [_ [_ [Hge _]]]].
  pose proof HJ as [HschJ _].
  assert (Esch : Spec.base_instance.inst_sch (Spec.base_transform.tf_src g)
                 = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst g))
    by (rewrite Egs, Egd, Esch1, HschJ; reflexivity).
  pose proof Hg as [Hgtot [_ [Hgsort [Hsksort _]]]].
  pose proof Hs1 as Hs1'.
  apply Proofs.sigma_tables.sigma_tables_ok_iff_proof in Hs1'.
  destruct Hs1' as [_ [Hc1 [_ [_ Hta]]]].
  (* ---- one generator of sigma_M(I), all the way round ---- *)
  assert (GEN : forall a,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
    exists e0 x x2 r2 b,
      Spec.base_transform.tf_gen_img Gen_eq_dec (Spec.sd_unit.sdu_out_trans u) a
        = Some (Spec.base_term.t_gen (e0, x)) /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.delta_trans.dto_trans dg) (e0, x)
        = Some (Spec.base_term.t_gen (e0, x2)) /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sd_counit.sdo_trans k) (e0, x2) = Some r2 /\
      Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec J [] r2 b).
  { intros a [e2 Ha2].
    assert (HaI : In a (map fst (Spec.base_instance.inst_gens I))).
    { rewrite <- Hn1. apply in_map_iff. exists (a, e2).
      split; [reflexivity|exact Ha2]. }
    apply in_map_iff in HaI. destruct HaI as [[a0 e] [Ea HinI]].
    cbn [fst] in Ea. subst a0.
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Gen_eq_dec _ a e HinI)
      as [e0 Hfk].
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec oA dA fuelA M I u a e0 Hu) as [_ [_ Him]].
    destruct (Him Hfk) as [x [Hx Hux]]. rewrite Eus in Hx.
    destruct (Proofs.sigma_tables.sigma_tables_gen_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 a e0 Hs1 Hfk)
      as [e' [x' [tg [Hme [Hx' Hrow]]]]].
    rewrite Hx in Hx'. injection Hx' as <-.
    assert (Hxe : In x (Spec.base_saturate.sat_en En2_eq_dec
                          (Spec.sigma_tables.sgt_out_tables s1) e')).
    { apply Proofs.sigma_pointwise.pw_sat_en_in. exists tg. exact Hrow. }
    assert (He0 : In e0 (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M))).
    { rewrite <- HschI.
      exact (Hge a e0 (Proofs.sd_triangles.sdt_first_keys_in Gen_eq_dec _ _ Hfk)). }
    assert (Hrow2 : In ((e0, x), e0) (Spec.delta_inst.dlo_rows K)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                      M _ _ K (e0, x) e0 HK)).
      split; [exact He0|]. exists e', x. split; [exact Hme|].
      split; [exact Hxe|reflexivity]. }
    assert (Hin1 : In ((e0, x), e0) (Spec.base_instance.inst_gens
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg)))).
    { rewrite G1, EKg. exact Hrow2. }
    destruct (Proofs.sd_natural.sdn_dt_gen_img _ _ _ _ _ _ _ Hdg _ Hin1)
      as [bb [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtg_inv _ _ _ _ _ Hb)
      as [r0 [bt [x2 [Hr0 [Ht0 [Hnf Eb]]]]]].
    subst bb. cbn [fst snd] in Himg, Hr0.
    pose proof (Proofs.delta_functor.df_t0_apply (Sk1_eq_dec := Sk_eq_dec)
                  _ _ _ Ht0) as Hap.
    pose proof (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ ND1 Hrow) as Hrep.
    rewrite Hrep in Hr0. injection Hr0 as <-.
    pose proof (Hent1 _ _ _ Hrow) as Hen1.
    rewrite <- Egs in Hen1.
    pose proof (sdulft_B_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
                  SkJ_eq_dec Obj_eq_dec En2_eq_dec java_tys obj_test
                  g Esch Hgsort tg bt e' Hen1 Hap) as Hen2.
    rewrite Egd in Hen2.
    destruct (HallJ e' bt Hen2) as [x3 [r2 [Hnf3 [Hrow3 _]]]].
    rewrite <- Proofs.sd_base.sdb_talg_nf_sat_nf, Hnf in Hnf3.
    injection Hnf3 as <-.
    assert (HrowD : In ((e0, x2), e0) (Spec.delta_inst.dlo_rows D)).
    { apply (proj2 (Proofs.delta_inst_valid.delta_inst_rows_proof
                      _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                      Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                      M _ _ D (e0, x2) e0 HD)).
      split; [exact He0|]. exists e', x2. split; [exact Hme|].
      split; [|reflexivity].
      apply Proofs.sigma_pointwise.pw_sat_en_in. exists r2. exact Hrow3. }
    assert (Hg2 : In (e0, x2) (map fst (Spec.base_instance.inst_gens
                                          (Spec.sigma_tables.sgt_out_pres s2)))).
    { rewrite Hn2, EDg. apply in_map_iff. exists ((e0, x2), e0).
      split; [reflexivity|exact HrowD]. }
    apply in_map_iff in Hg2. destruct Hg2 as [[r3 e3] [Er3 Hg2]].
    cbn [fst] in Er3. subst r3.
    rewrite EkS in Hg2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec oB dB fuelB M _ _ _ k (e0, x2) e3 Hk Hg2)
      as [t2 [Ht2 Hkimg]].
    cbn [snd] in Ht2.
    rewrite (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ NDJ Hrow3) in Ht2.
    injection Ht2 as <-.
    (* g at a *)
    assert (Hka : Spec.base_term_type.has_key
                    (Spec.base_instance.inst_gens (Spec.base_transform.tf_src g)) a)
      by (rewrite Egs; exists e2; exact Ha2).
    destruct (proj1 Hgtot a Hka) as [b Hb'].
    destruct Hka as [e2' Ha2'].
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Gen_eq_dec _ a e2' Ha2')
      as [ea Hfka].
    pose proof (Proofs.sd_base.sdb_first_keys_maps_to Gen_eq_dec _ _ _ Hfka)
      as Hmta.
    pose proof (Hgsort a ea b Hmta Hb') as Hsb.
    unfold Spec.pi_universal.pu_sort_with in Hsb.
    apply (Proofs.sd_univ_lits_entity.sdule_pu_ent V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
             Obj_eq_dec En2_eq_dec) in Hsb.
    pose proof (Proofs.base_term_type.maps_to_lookup Gen_eq_dec _ _ _ Hmta)
      as Hla.
    pose proof (Proofs.sd_triangles.sdt_gen_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En2_eq_dec _ a ea Hla) as Hena.
    assert (Hnfa : Spec.base_talg.talg_nf Fk2_eq_dec Gen_eq_dec
                     (Spec.sigma_tables.sgt_out_tables s1)
                     (Spec.base_term.t_gen a) = Some x)
      by (cbn [Spec.base_talg.talg_nf]; exact Hx).
    assert (Hapa : Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec g
                     (Spec.base_term.t_gen a) = inl b)
      by (cbn [Spec.base_transform.tf_apply]; rewrite Hb'; reflexivity).
    pose proof (sdulft_B_nf V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec
                  SkJ_eq_dec Obj_eq_dec En2_eq_dec java_tys obj_test g _ JT ea x
                  (Spec.base_term.t_gen a) tg b bt
                  Esch SP1g SPJg Hg Hena Hnfa Hrep Hapa Hap) as Enf.
    rewrite Hnf in Enf.
    rewrite Egd in Hsb.
    destruct (HallJ ea b Hsb) as [x4 [r4 [Hnf4 [Hrow4 Hpv4]]]].
    rewrite <- Proofs.sd_base.sdb_talg_nf_sat_nf, Enf in Hnf4.
    injection Hnf4 as <-.
    assert (Er : r4 = r2).
    { pose proof (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ NDJ Hrow4) as Q4.
      rewrite (Proofs.sd_base.sdb_sat_repr_row _ _ _ _ NDJ Hrow3) in Q4.
      injection Q4 as Q4. symmetry. exact Q4. }
    subst r4.
    exists e0, x, x2, r2, b.
    split; [exact Hux|]. split; [exact Himg|]. split; [exact Hkimg|].
    split; [exact Hb'|].
    apply (sdulft_pres_to_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
             Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
             Obj_eq_dec En2_eq_dec).
    unfold Spec.base_saturate_correct.pres_provable in *.
    apply Spec.base_decide_sound.pv_symm. exact Hpv4. }
  (* ---- one labelled null of sigma_M(I), all the way round ---- *)
  assert (SK : forall s,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
    exists v u' w b,
      Spec.base_transform.tf_sk_img Sk_eq_dec (Spec.sd_unit.sdu_out_trans u) s
        = Some (Spec.base_term.t_sk (inl s)) /\
      Spec.base_transform.tf_sk_img
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_trans.dto_trans dg) (inl s) = Some v /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
        = Spec.base_translate.tr_ok u' /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) u' = inl w /\
      Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some b /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec J [] w b).
  { intros s [ty Hs].
    pose proof Hs as HsI. rewrite Hk1 in HsI.
    destruct (Proofs.sd_triangles.sdt_first_keys_cover Sk_eq_dec _ s ty HsI)
      as [ty0 Hfk].
    pose proof (Proofs.sd_unit.sd_unit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
                  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec oA dA fuelA M I u s ty0 Hu Hfk) as Hu1.
    assert (Hin' : In (s, ty0) (Spec.base_saturate.first_keys Sk_eq_dec
                     (Spec.base_collage.col_sks (Spec.sigma_tables.sgt_out_col s1)))).
    { rewrite Hc1. cbn [Spec.base_collage.col_sks Spec.sigma_tables.sigma_collage].
      rewrite Hk1. exact Hfk. }
    pose proof (Proofs.base_talg.talg_of_null_gens_proof
                  _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
                  Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  _ _ _ _ s ty0 Hta Hin') as Hm.
    assert (Hin1 : In (inl s, ty0) (Spec.base_instance.inst_sks
                     (Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg))))
      by (rewrite G1, EKs; exact Hm).
    destruct (Proofs.sd_natural.sdn_dt_sk_img _ _ _ _ _ _ _ Hdg _ Hin1)
      as [bb [Hb Himg]].
    destruct (Proofs.delta_functor.df_dtk_inv _ _ _ _ _ _ Hb)
      as [a0 [bt [v [Ha0 [Hbt [Hv Eb]]]]]].
    subst bb. cbn [fst snd] in Himg, Ha0.
    simpl in Ha0. injection Ha0 as <-.
    assert (Hbs : Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some bt).
    { cbn [Spec.base_transform.tf_apply] in Hbt.
      destruct (Spec.base_transform.tf_sk_img Sk_eq_dec g s);
        [injection Hbt as <-; reflexivity|discriminate]. }
    pose proof (Proofs.sd_base.sdb_first_keys_maps_to Sk_eq_dec _ _ _ Hfk) as Hmt.
    rewrite <- Hk1, <- Egs in Hmt.
    pose proof (Hsksort s ty0 bt Hmt Hbs) as Hsb. rewrite Egd in Hsb.
    destruct (sdulc_counit_ty_lits_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec java_tys obj_test
                fk_var dJ fuelJ oB dB fuelB M J JT JA k bt ty0 v
                HM HJ HdJ HT HA Hk Hsb Hv) as [u' [w [Hmu [Hkw Hpw]]]].
    exists (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v),
      u', w, bt.
    split; [exact Hu1|]. split; [exact Himg|]. split; [exact Hmu|].
    split; [exact Hkw|]. split; [exact Hbs|exact Hpw]. }
  (* ---- 1. f = u; delta_M(g) ---- *)
  assert (Emid : Spec.base_transform.tf_dst (Spec.sd_unit.sdu_out_trans u)
                 = Spec.base_transform.tf_src (Spec.delta_trans.dto_trans dg))
    by (rewrite Udst, G1, EuK; reflexivity).
  assert (HaP : forall a e, In (a, e) (Spec.base_instance.inst_gens I) ->
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a).
  { intros a e H.
    assert (Ha : In a (map fst (Spec.base_instance.inst_gens
                                  (Spec.sigma_tables.sgt_out_pres s1)))).
    { rewrite Hn1. apply in_map_iff. exists (a, e). split; [reflexivity|exact H]. }
    apply in_map_iff in Ha. destruct Ha as [[a0 e'] [Ea Ha]].
    cbn [fst] in Ea. subst a0. exists e'. exact Ha. }
  assert (HaI : forall a,
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
            Spec.base_term_type.has_key (Spec.base_instance.inst_gens I) a).
  { intros a [e2 Ha].
    assert (Q : In a (map fst (Spec.base_instance.inst_gens I))).
    { rewrite <- Hn1. apply in_map_iff. exists (a, e2).
      split; [reflexivity|exact Ha]. }
    apply in_map_iff in Q. destruct Q as [[a0 e] [Ea Q]].
    cbn [fst] in Ea. subst a0. exists e. exact Q. }
  destruct (Proofs.sd_triangles.sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
              PresDS_eq_dec (Spec.sd_unit.sdu_out_trans u)
              (Spec.delta_trans.dto_trans dg) Emid) as [f Hf].
  { intros [a e] Hp. rewrite Usrc in Hp. cbn [fst].
    destruct (GEN a (HaP a e Hp)) as [e0 [x [x2 [r2 [b [H1 [H2 _]]]]]]].
    exists (Spec.base_term.t_gen (e0, x)), (Spec.base_term.t_gen (e0, x2)).
    split; [exact H1|]. cbn [Spec.base_transform.tf_apply]. rewrite H2.
    reflexivity. }
  { intros [s ty] Hp. rewrite Usrc in Hp. cbn [fst].
    assert (Hp' : Spec.base_term_type.has_key
                    (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s)
      by (rewrite Hk1; exists ty; exact Hp).
    destruct (SK s Hp') as [v [u' [w [b [H1 [H2 _]]]]]].
    exists (Spec.base_term.t_sk (inl s)), v.
    split; [exact H1|]. cbn [Spec.base_transform.tf_apply]. rewrite H2.
    reflexivity. }
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf)
    as [Efs [Efd [Hfg Hfs]]].
  rewrite Usrc in Hfg, Hfs.
  assert (FG : forall a,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
    exists e0 x2 r2 b,
      Spec.base_transform.tf_gen_img Gen_eq_dec f a
        = Some (Spec.base_term.t_gen (e0, x2)) /\
      Spec.base_transform.tf_gen_img (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.sd_counit.sdo_trans k) (e0, x2) = Some r2 /\
      Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec J [] r2 b).
  { intros a Ha.
    destruct (GEN a Ha) as [e0 [x [x2 [r2 [b [H1 [H2 [H3 [H4 H5]]]]]]]]].
    destruct (Hfg a (HaI a Ha)) as [v [w [Hv [Hw Hfw]]]].
    rewrite H1 in Hv. injection Hv as <-.
    cbn [Spec.base_transform.tf_apply] in Hw. rewrite H2 in Hw.
    injection Hw as <-.
    exists e0, x2, r2, b.
    split; [exact Hfw|]. split; [exact H3|]. split; [exact H4|exact H5]. }
  assert (FS : forall s,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
    exists v u' w b,
      Spec.base_transform.tf_sk_img Sk_eq_dec f s = Some v /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
        = Spec.base_translate.tr_ok u' /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) u' = inl w /\
      Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some b /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec J [] w b).
  { intros s Hs.
    destruct (SK s Hs) as [v [u' [w [b [H1 [H2 [H3 [H4 [H5 H6]]]]]]]]].
    assert (HsI : Spec.base_term_type.has_key (Spec.base_instance.inst_sks I) s)
      by (rewrite <- Hk1; exact Hs).
    destruct (Hfs s HsI) as [v0 [w0 [Hv [Hw Hfw]]]].
    rewrite H1 in Hv. injection Hv as <-.
    cbn [Spec.base_transform.tf_apply] in Hw. rewrite H2 in Hw.
    injection Hw as <-.
    exists v, u', w, b.
    split; [exact Hfw|]. split; [exact H3|]. split; [exact H4|].
    split; [exact H5|exact H6]. }
  (* ---- 2. sigma_M(f) ---- *)
  pose proof Hs1 as Hs1f. rewrite <- Usrc, <- Efs in Hs1f.
  pose proof Hs2 as Hs2f. rewrite <- G2, <- Efd in Hs2f.
  destruct (Proofs.sd_triangles.sdt_sigma_trans_finishes V_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              Obj_eq_dec oA dA fuelA oB dB fuelB M f s1 s2 Hs1f Hs2f)
    as [sf [Hsf [Esfs Esfd]]].
  { intros [a e2] Hp. cbn [fst].
    destruct (FG a (ex_intro _ e2 Hp)) as [e0 [x2 [r2 [b [H1 _]]]]].
    exists (Spec.base_term.t_gen (e0, x2)), (Spec.base_term.t_gen (e0, x2)).
    split; [exact H1|reflexivity]. }
  { intros [s ty] Hp. cbn [fst].
    destruct (FS s (ex_intro _ ty Hp)) as [v [u' [w [b [H1 [H2 _]]]]]].
    exists v, u'. split; [exact H1|exact H2]. }
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [_ [_ [Etsrc [Etdst _]]]].
  rewrite Esfs in Etsrc. rewrite Esfd in Etdst.
  assert (Hfn : forall a,
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
            In a (map fst (Spec.base_instance.inst_gens
                             (Spec.base_transform.tf_src f)))).
  { intros a [e2 Ha]. rewrite Efs, Usrc, <- Hn1. apply in_map_iff.
    exists (a, e2). split; [reflexivity|exact Ha]. }
  assert (Hfk : forall s,
            Spec.base_term_type.has_key
              (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
            In s (map fst (Spec.base_instance.inst_sks
                             (Spec.base_transform.tf_src f)))).
  { intros s [ty Hs]. rewrite Efs, Usrc, <- Hk1. apply in_map_iff.
    exists (s, ty). split; [reflexivity|exact Hs]. }
  (* ---- 3. g' = sigma_M(f); k ---- *)
  assert (GG : forall a,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) a ->
    exists v w b,
      Spec.base_transform.tf_gen_img Gen_eq_dec (Spec.sigma_trans.sto_trans sf) a
        = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) v = inl w /\
      Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec J [] w b).
  { intros a Ha.
    destruct (FG a Ha) as [e0 [x2 [r2 [b [H1 [H2 [H3 H4]]]]]]].
    destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oA dA fuelA oB dB fuelB M f sf a Hsf (Hfn a Ha))
      as [v [v' [Hv [Hmv Htv]]]].
    rewrite H1 in Hv. injection Hv as <-. simpl in Hmv. injection Hmv as <-.
    exists (Spec.base_term.t_gen (e0, x2)), r2, b.
    split; [exact Htv|]. split.
    - cbn [Spec.base_transform.tf_apply]. rewrite H2. reflexivity.
    - split; [exact H3|exact H4]. }
  assert (GS : forall s,
    Spec.base_term_type.has_key
      (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) s ->
    exists v w b,
      Spec.base_transform.tf_sk_img Sk_eq_dec (Spec.sigma_trans.sto_trans sf) s
        = Some v /\
      Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        (Spec.sd_counit.sdo_trans k) v = inl w /\
      Spec.base_transform.tf_sk_img Sk_eq_dec g s = Some b /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec J [] w b).
  { intros s Hs.
    destruct (FS s Hs) as [v [u' [w [b [H1 [H2 [H3 [H4 H5]]]]]]]].
    destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                Obj_eq_dec oA dA fuelA oB dB fuelB M f sf s Hsf (Hfk s Hs))
      as [v0 [v' [Hv [Hmv Htv]]]].
    rewrite H1 in Hv. injection Hv as <-. rewrite H2 in Hmv.
    injection Hmv as <-.
    exists u', w, b.
    split; [exact Htv|]. split; [exact H3|]. split; [exact H4|exact H5]. }
  assert (Emid2 : Spec.base_transform.tf_dst (Spec.sigma_trans.sto_trans sf)
                  = Spec.base_transform.tf_src (Spec.sd_counit.sdo_trans k))
    by (rewrite Etdst, Eksrc; reflexivity).
  destruct (Proofs.sd_triangles.sdt_tf_comp_ok Gen_eq_dec Sk_eq_dec
              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              PresSD_eq_dec (Spec.sigma_trans.sto_trans sf)
              (Spec.sd_counit.sdo_trans k) Emid2) as [g' Hg'].
  { intros [a e] Hp. rewrite Etsrc in Hp. cbn [fst].
    destruct (GG a (ex_intro _ e Hp)) as [v [w [b [H1 [H2 _]]]]].
    exists v, w. split; [exact H1|exact H2]. }
  { intros [s ty] Hp. rewrite Etsrc in Hp. cbn [fst].
    destruct (GS s (ex_intro _ ty Hp)) as [v [w [b [H1 [H2 _]]]]].
    exists v, w. split; [exact H1|exact H2]. }
  exists f, sf, g'.
  split; [exact Hf|]. split; [exact Hsf|]. split; [exact Hg'|].
  (* ---- 4. g' is g ---- *)
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg')
    as [Ecs [Ecd [Hcg Hcs]]].
  rewrite Etsrc in Hcg, Hcs.
  unfold Spec.sd_natural_lits.tf_prov_same_lits.
  rewrite Ecs, Etsrc, Ecd, Ekdst, Egs, Egd.
  refine (conj eq_refl (conj eq_refl (conj _ _))).
  - intros a Ha.
    destruct (Hcg a Ha) as [v [w [H1 [H2 H3]]]].
    destruct (GG a Ha) as [v0 [w0 [b [H1' [H2' [H3' H4']]]]]].
    rewrite H1 in H1'. injection H1' as <-.
    rewrite H2 in H2'. injection H2' as <-.
    exists w, b. split; [exact H3|]. split; [exact H3'|exact H4'].
  - intros s Hs.
    destruct (Hcs s Hs) as [v [w [H1 [H2 H3]]]].
    destruct (GS s Hs) as [v0 [w0 [b [H1' [H2' [H3' H4']]]]]].
    rewrite H1 in H1'. injection H1' as <-.
    rewrite H2 in H2'. injection H2' as <-.
    exists w, b. split; [exact H3|]. split; [exact H3'|exact H4'].
Qed.

Print Assumptions sdulft_pres_to_eq_with.
Print Assumptions sdulft_B_sort.
Print Assumptions sdulft_weak_valid.
Print Assumptions sdulft_B_nf.
Print Assumptions sdulc_counit_ty_lits_proof.
Print Assumptions sdul_gap_fs_tail_proof.
