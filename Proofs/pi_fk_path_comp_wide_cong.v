(* Piece pi-fk-path-comp-wide: gc_main of
   delta_pres_shift_eqs_gap_cong.v  copied and generalised
   to an arbitrary declared list L on the source side (gcw_main). The
   sort conclusions are dropped (not needed by the wide route). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_transform_check Spec.base_saturate_correct Spec.sigma_types_iff
  Spec.pi_inst Spec.pi_universal Spec.prov_eq_transform_cong
  Spec.prov_eq_cong_declared.
From CqlCoq Require Proofs.base_decide_sound Proofs.delta_pres_shift_eqs_reduce2
  Proofs.delta_pres_shift_eqs_reduce Proofs.prov_eq_cong_declared
  Proofs.prov_eq_transform_cong Proofs.map_trans_respects_tables
  Proofs.declare_monotone Proofs.delta_pres_shift_eqs_gap_cong.

Import Proofs.delta_pres_shift_eqs_gap_cong.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section CongW.

  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable js : list (Obj * Ty).
  Variable h : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Local Abbreviation so1 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation so2 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv1 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv2 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation app := (tf_apply Gen1_eq_dec Sk1_eq_dec).
  Local Abbreviation th1 L := (col_theory (pi_declare (inst_collage (tf_src h)) L)).
  Local Abbreviation th2 L := (col_theory (pi_declare (inst_collage (tf_dst h)) L)).
  Local Abbreviation tvP ts := (pu_term_values java_tys obj_test Ty_eq_dec
    (sig_sorts (col_sig (inst_collage (tf_src h)))) ts).
  Local Abbreviation tvQ ts := (pu_term_values java_tys obj_test Ty_eq_dec
    (sig_sorts (col_sig (inst_collage (tf_dst h)))) ts).

  (* Keep an equation of P when its two sides have one sort in P's
     theory with L declared. *)
  Definition gcw_keep (L : list (Obj * Ty)) (e : inst_eq V Ty Sym Fk Att Gen1 Sk1 Obj)
      : bool :=
    match so1 (th1 L) [] (ieq_lhs e), so1 (th1 L) [] (ieq_rhs e) with
    | Some x, Some y => srt_eqb Ty_eq_dec En_eq_dec x y
    | _, _ => false
    end.

  Definition gcw_Pk (L : list (Obj * Ty)) : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj :=
    Build_inst_pres (inst_sch (tf_src h)) (inst_gens (tf_src h)) (inst_sks (tf_src h))
      (filter (gcw_keep L) (inst_eqs (tf_src h))
       ++ map gc_vq (Proofs.map_trans_respects_tables.col_objs (inst_collage (tf_src h)))).

  Definition gcw_h' (L : list (Obj * Ty))
      : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj :=
    Build_transform (gcw_Pk L) (tf_dst h) (tf_gens h) (tf_sks h).

  Lemma gcw_ext : forall L t, app (gcw_h' L) t = app h t.
  Proof.
    intros L t. apply Proofs.prov_eq_cong_declared.pcd_tf_apply_ext; reflexivity.
  Qed.

  Lemma gcw_objs : forall t t', app h t = inl t' ->
    forall p, In p (term_objs t) -> In p (term_objs t').
  Proof.
    intros t t' E [o ty] Hin.
    exact (Proofs.prov_eq_transform_cong.tf_objs h t t' E o ty Hin).
  Qed.


  (* gc_main with an arbitrary declared list L on the source side: an
     equation a = b of P with L declared goes to a' = b' in Q with
     js ++ L declared. *)
  Lemma gcw_main (L : list (Obj * Ty)) :
    @Proofs.delta_pres_shift_eqs_reduce2.dpse_vals_cover V Ty En Sym Fk Att Gen1 Sk1
      Gen2 Sk2 Obj js (tf_src h) (tf_dst h) ->
    inst_sch (tf_src h) = inst_sch (tf_dst h) ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_weak_valid
      V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h ->
    forall a b, pv1 (th1 L) [] a b ->
    exists a' b', app h a = inl a' /\ app h b = inl b' /\
      pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
        (pcd_th_dst (tf_dst h) (js ++ L)) a' b'.
  Proof.
    intros Hcov Hsch [Hg [Hk He]] a b Hab1.
    assert (Hjs : forall L, incl js (js ++ L))
      by (intros L0 p Hp; apply in_or_app; left; exact Hp).
    assert (HabK : pv1 (col_theory (pi_declare (inst_collage (gcw_Pk L)) L)) [] a b).
    { assert (HS : forall c t s0, so1 (th1 L) c t = Some s0 ->
                   so1 (col_theory (pi_declare (inst_collage (gcw_Pk L)) L)) c t = Some s0).
      { intros c t s0 H0. unfold sort_of in *.
        refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ c t s0 H0).
        apply gc_lk_incl; [reflexivity | reflexivity | reflexivity | reflexivity
                          | reflexivity |].
        intros p Hp.
        apply (proj1 (Proofs.map_trans_respects_tables.colobjs_wv
                        (inst_collage (tf_src h)) L p)) in Hp.
        apply (proj2 (Proofs.map_trans_respects_tables.colobjs_wv
                        (inst_collage (gcw_Pk L)) L p)).
        destruct Hp as [Hp|Hp]; [left | right; exact Hp].
        apply (gc_vals_in (tf_src h)). exact Hp. }
      refine (gc_transfer _ _ _ HS _ [] a b Hab1).
      - intros c Hc. exact Hc.
      - intros c l r s0 Hin Hc Hl Hr.
        apply pv_ax with (s := s0); [| exact Hc | apply HS, Hl | apply HS, Hr].
        apply (gc_eqs_in (tf_src h) _ L); [exact Hin|].
        intros e He0 Ec El Er. subst c l r.
        apply in_or_app. left. apply filter_In. split; [exact He0|].
        unfold gcw_keep. rewrite Hl, Hr.
        apply Proofs.map_trans_respects_tables.seqb_refl. }
    assert (HV : pu_tf_valid Gen1_eq_dec Sk1_eq_dec
              (pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
                 (pcd_th_dst (tf_dst h) (js ++ L)))
              (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
                 (pcd_th_dst (tf_dst h) (js ++ L)))
              (tf_src (gcw_h' L)) (tf_dst (gcw_h' L))
              (gcw_h' L)).
    { unfold pu_tf_valid.
      refine (conj eq_refl (conj eq_refl (conj _ (conj _ _)))).
      - intros g en Hm. destruct (Hg g en Hm) as [u [Hu Ku]].
        exists u. split; [exact Hu|].
        unfold pcd_sort, pcd_th_dst in *.
        rewrite Proofs.declare_monotone.dm_pd_dec in *.
        exact (Proofs.declare_monotone.dm_pd_sort _ js _ [] u _ (Hjs _) Ku).
      - intros g ty Hm. destruct (Hk g ty Hm) as [u [Hu Ku]].
        exists u. split; [exact Hu|].
        unfold pcd_sort, pcd_th_dst in *.
        rewrite Proofs.declare_monotone.dm_pd_dec in *.
        exact (Proofs.declare_monotone.dm_pd_sort _ js _ [] u _ (Hjs _) Ku).
      - unfold tf_respects_eqs. intros e He0.
        change (In e (filter (gcw_keep L) (inst_eqs (tf_src h))
                      ++ map gc_vq (Proofs.map_trans_respects_tables.col_objs
                                      (inst_collage (tf_src h))))) in He0.
        apply in_app_iff in He0. destruct He0 as [He0|He0].
        + apply filter_In in He0. destruct He0 as [He0 Hkp].
          unfold gcw_keep in Hkp.
          destruct (so1 (th1 L) [] (ieq_lhs e)) as [x|] eqn:Ex;
            [|discriminate Hkp].
          destruct (so1 (th1 L) [] (ieq_rhs e)) as [y|] eqn:Ey;
            [|discriminate Hkp].
          apply Proofs.map_trans_respects_tables.seqb_true in Hkp. subst y.
          destruct (He e He0 (ex_intro _ L (ex_intro _ x (conj Ex Ey))))
            as [l [r [Hl [Hr Hlr]]]].
          exists l, r. split.
          * unfold tfc_images, tfc_trans. rewrite !gcw_ext. split; assumption.
          * unfold pcd_eq, pcd_th_dst in *.
            rewrite Proofs.declare_monotone.dm_pd_dec in *.
            exact (Proofs.declare_monotone.dm_pd_provable _ js _ [] l r (Hjs _) Hlr).
        + apply in_map_iff in He0. destruct He0 as [[o ty] [<- Hp]].
          exists (t_obj o ty), (t_obj o ty). split.
          * unfold tfc_images, tfc_trans. split; reflexivity.
          * unfold pcd_eq, pcd_th_dst.
            rewrite Proofs.declare_monotone.dm_pd_dec.
            apply pv_refl with (s := inl ty); [intros x s' []|].
            unfold sort_of.
            apply Proofs.map_trans_respects_tables.ksort_obj_intro.
            apply (Proofs.map_trans_respects_tables.lk_obj_in
                     (pi_declare (inst_collage (tf_dst h)) (js ++ L))).
            apply (proj2 (Proofs.map_trans_respects_tables.colobjs_wv
                            (inst_collage (tf_dst h)) (js ++ L) (o, ty))).
            destruct (Hcov (o, ty) Hp) as [H|H];
              [right; apply in_or_app; left; exact H | left; exact H]. }
    assert (Hincl : incl L (js ++ L)).
    { intros p Hp. apply in_or_app. right. exact Hp. }
    destruct (Proofs.prov_eq_cong_declared.prov_eq_cong_declared_proof
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                Obj_eq_dec En_eq_dec (gcw_h' L) L
                (js ++ L) Hsch HV Hincl a b HabK)
      as [u [u' [Eu [Eu' Huu]]]].
    rewrite gcw_ext in Eu. rewrite gcw_ext in Eu'.
    exists u, u'. split; [exact Eu|]. split; [exact Eu'|]. exact Huu.
  Qed.

End CongW.
