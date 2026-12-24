(* Two gaps of Proofs/sd_univ_gap_fd_same.v (piece sd-universal):
   sdu_fds_gen_eval and sdu_fds_sk.

   gen_eval.  g = sigma_M(f); counit(J).  For a generator a of I with
   f(a) = v, g(a) = counit(sigma_M(v)).  By induction on the D-term v
   (only generators and foreign keys have entity sorts in the empty
   context): a generator r = (e, x) of D = delta_M(J) goes to J's
   representative of the row x, whose normal form is x; a foreign key
   k: a -> b applied to u goes to k's path applied to the image of u,
   whose normal form is the row y that delta_inst wrote in D's equation
   k((a, x_u)) = (b, y).  So v = (e, x) in D, x the normal form of
   g(a).
   Helpers carry the prefix sdulev_. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural
  Spec.sd_counit Spec.sigma_trans.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Spec.base_transform_id_comp Spec.delta_trans
  Spec.delta_inst_valid.
From CqlCoq Require Proofs.sd_univ_lits_fd_iface Proofs.sd_univ_lits_entity
  Spec.sd_natural_lits Spec.map_respects_lits Spec.pi_universal.
From CqlCoq Require Proofs.sd_univ_gap_fd_same Proofs.sd_nat_gap_unit_en
  Proofs.delta_inst_valid Proofs.sd_base Proofs.sd_counit Proofs.sigma_trans
  Proofs.base_transform_id_comp Proofs.base_saturate_roundtrip
  Proofs.sd_natural Proofs.sigma_pointwise.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Small facts.                                                        *)
(* ------------------------------------------------------------------ *)

(* A transform applied to a path of foreign keys. *)
Lemma sdulev_apply_path {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1d : forall x y : Gen1, {x = y} + {x <> y})
    (S1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) (p : list Fk) :
  forall t a, tf_apply G1d S1d T t = inl a ->
    tf_apply G1d S1d T (apply_path p t) = inl (apply_path p a).
Proof.
  induction p as [|k p IH]; intros t a H; [exact H|].
  change (apply_path (k :: p) t) with (apply_path p (t_fk k t)).
  change (apply_path (k :: p) a) with (apply_path p (t_fk k a)).
  apply IH. cbn [tf_apply]. rewrite H. reflexivity.
Qed.

(* A typed path in a schema is a path that ends. *)
Lemma sdulev_path_end {V Ty En Sym Fk Att Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Fd : forall x y : Fk, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj) (p : list Fk) :
  forall e0 e, pathty (sch_fks S) p e0 e ->
    Spec.delta_inst_valid.path_end Ed Fd S e0 p = Some e.
Proof.
  induction p as [|k p IH]; intros e0 e H; cbn in H |- *.
  - subst. reflexivity.
  - destruct H as [e1 [Hm Hp]].
    rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc.
    rewrite (maps_to_lookup Fd _ _ _ Hm).
    destruct (Ed e0 e0) as [_|N]; [|contradiction N; reflexivity].
    exact (IH e1 e Hp).
Qed.

(* ------------------------------------------------------------------ *)
(* The induction on the D-term, from the facts it needs.               *)
(* ------------------------------------------------------------------ *)

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.
  Context {Tyd : forall x y : Ty, {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {GenJd : forall x y : GenJ, {x = y} + {x <> y}}.
  Context {SkJd : forall x y : SkJ, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {JT : sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj}.
  Context {P : inst_pres V Ty En1 Sym Fk1 Att1 (delta_row En1)
                 (talg_gen SkJ Att2) Obj}.
  Context {kk : transform V Ty En2 Sym Fk2 Att2 (delta_row En1)
                  (talg_gen SkJ Att2) GenJ SkJ Obj}.
  Context {rows : list (delta_row En1 * En1)}.

  Local Abbreviation ksP :=
    (kb_sort Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d
       (kb_syms (col_to_kb (inst_collage P))) []).
  Local Abbreviation PV :=
    (pres_provable Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d P).
  Local Abbreviation KA :=
    (tf_apply (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) kk).

  Variable HsP : inst_sch P = map_src M.
  Variable HgP : inst_gens P = rows.
  Variable Hfst : forall r en, In (r, en) rows -> fst r = en.
  Variable Hgen : forall r en, In (r, en) rows ->
    exists t, tf_gen_img (delta_row_eq_dec En1d) kk r = Some t
      /\ talg_nf Fk2d GenJd JT t = Some (snd r).
  Variable Hfk : forall a x k b,
    In ((a, x), a) rows ->
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
    exists st path y, map_fk_img Fk1d M k = Some (st, path)
      /\ delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2d JT
           path x = dl_ok y
      /\ In (Build_inst_eq (t_fk k (t_gen (a, x))) (t_gen (b, y)))
            (inst_eqs P)
      /\ In ((b, y), b) rows.

  Lemma sdulev_gen_sort r en : In (r, en) rows -> ksP (t_gen r) = Some (inr en).
  Proof.
    intro H. cbn [kb_sort]. rewrite ks_gen.
    assert (E : assoc_lookup (delta_row_eq_dec En1d) r
                  (col_gens (inst_collage P)) = Some en).
    { change (assoc_lookup (delta_row_eq_dec En1d) r (inst_gens P) = Some en).
      rewrite HgP.
      exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_fst _ rows r en Hfst H). }
    rewrite E. reflexivity.
  Qed.

  Lemma sdulev_fk_sort k a b w :
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
    ksP w = Some (inr a) -> ksP (t_fk k w) = Some (inr b).
  Proof.
    intros E H. eapply ksort_fk_intro; [|exact H].
    rewrite ks_fk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite HsP, E. reflexivity.
  Qed.

  Lemma sdulev_main : forall u s,
    ksP u = Some (inr s) ->
    exists t' w x,
      map_trans_term Vd Fk1d Att1d M u = tr_ok t'
      /\ KA t' = inl w
      /\ talg_nf Fk2d GenJd JT w = Some x
      /\ In ((s, x), s) rows
      /\ PV u (t_gen (s, x)).
  Proof.
    intros u. induction u as [x|f args|a arg IH|k arg IH|g|sk|o ty];
      intros s H.
    - cbn [kb_sort ctx_lookup] in H. discriminate.
    - exfalso. destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - exfalso. destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      apply lk_in in H1. destruct (mem_inr _ _ _ _ H1) as [[g E]|[k E]]; discriminate.
    - pose proof H as H0.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup Fk1d k (col_fks (inst_collage P))) as [[a b]|] eqn:E;
        [|discriminate].
      assert (Ha : s0 = inr a) by (inversion H1; reflexivity).
      assert (Hb : b = s) by (inversion H1; reflexivity).
      subst s0. subst s.
      change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)) in E.
      rewrite HsP in E.
      destruct (IH a H2) as (t0 & w0 & x0 & Htr0 & Hka0 & Hnf0 & Hr0 & Hpv0).
      destruct (Hfk a x0 k b Hr0 E) as (st & path & y & Himg & Hpath & Heq & Hrb).
      exists (apply_path path t0), (apply_path path w0), y.
      split; [cbn [map_trans_term]; rewrite Htr0, Himg; reflexivity|].
      split; [exact (sdulev_apply_path _ _ kk path t0 w0 Hka0)|].
      split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_path_nf Fk2d GenJd JT
                       path w0 x0 y Hnf0 Hpath)|].
      split; [exact Hrb|].
      unfold pres_provable.
      apply pv_trans with (t' := t_fk k (t_gen (a, x0))).
      + apply pv_fk with (s := inr b).
        * exact Hpv0.
        * exact H0.
        * exact (sdulev_fk_sort k a b _ E (sdulev_gen_sort _ _ Hr0)).
      + apply pv_ax with (s := inr b).
        * unfold col_theory, col_to_kb. cbn [kb_eqs].
          apply in_map_iff.
          exists (inst_eq_to_col (Build_inst_eq (t_fk k (t_gen (a, x0)))
                                                (t_gen (b, y)))).
          split; [reflexivity|].
          unfold inst_collage. cbn zeta. cbn [col_eqs].
          apply in_or_app. right. apply in_map. exact Heq.
        * intros ? ? [].
        * exact (sdulev_fk_sort k a b _ E (sdulev_gen_sort _ _ Hr0)).
        * exact (sdulev_gen_sort _ _ Hrb).
    - cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup (delta_row_eq_dec En1d) g (col_gens (inst_collage P)))
        as [e|] eqn:E; [|discriminate].
      assert (Hes : e = s) by (cbn in H; inversion H; reflexivity). subst e.
      change (col_gens (inst_collage P)) with (inst_gens P) in E.
      rewrite HgP in E.
      apply (lk_some (delta_row_eq_dec En1d)) in E. apply maps_to_in in E.
      pose proof (Hfst g s E) as Hf.
      destruct g as [s' x]. cbn [fst] in Hf. subst s'.
      destruct (Hgen (s, x) s E) as [t [Himg Hnf]].
      exists (t_gen (s, x)), t, x.
      split; [reflexivity|].
      split; [cbn [tf_apply]; rewrite Himg; reflexivity|].
      split; [exact Hnf|].
      split; [exact E|].
      unfold pres_provable. apply pv_refl with (s := inr s).
      + intros ? ? [].
      + exact (sdulev_gen_sort _ _ E).
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (h_sk Ty Sym Fk1 Att1 (delta_row En1) (talg_gen SkJ Att2) Obj sk)
        (kb_syms (col_to_kb (inst_collage P)))) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
End Main.

(* ------------------------------------------------------------------ *)
(* gen_eval.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma sdul_fds_gen_eval_proof : Proofs.sd_univ_lits_fd_iface.sdul_fds_gen_eval.
Proof.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_fds_gen_eval.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg a e0 b x2 Hmt Hb Eb.
  destruct HM as (_ & _ & _ & Hwf).
  pose proof HJ as [HschJ _].
  (* ---- D ---- *)
  destruct (Proofs.sd_nat_gap_unit_en.sdng4_delta_pres V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
              M _ _ _ HD) as (HsP & HgP & Hdata).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                Obj_eq_dec M JT JA D) as Hrows.
  assert (Hfst : forall r en, In (r, en) (dlo_rows D) -> fst r = en).
  { intros r en Hr. apply (proj1 (Hrows r en HD)) in Hr.
    destruct Hr as [_ (en2 & x & _ & _ & ->)]. reflexivity. }
  (* ---- J's tables ---- *)
  assert (HS : saturate En2_eq_dec Fk2_eq_dec GenJ_eq_dec dJ fuelJ
                 (map_dst M) (inst_collage J) = run_ok JT).
  { rewrite <- HschJ. exact HT. }
  (* ---- the counit on generators ---- *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oB dB fuelB M _ _ _ k Hk) as [E1 [Q1 _]].
  rewrite HD in E1. injection E1 as E1.
  rewrite <- E1 in Q1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ Q1)) as [HnK _].
  assert (Hgen : forall r en, In (r, en) (dlo_rows D) ->
    exists t, tf_gen_img (delta_row_eq_dec En1_eq_dec) (sdo_trans k) r = Some t
      /\ talg_nf Fk2_eq_dec GenJ_eq_dec JT t = Some (snd r)).
  { intros r en Hr.
    assert (Hr' : In r (map fst (inst_gens
                    (sgt_out_pres (sdo_sigma k))))).
    { rewrite HnK, HgP. apply in_map_iff. exists (r, en). split; [reflexivity|exact Hr]. }
    apply in_map_iff in Hr'. destruct Hr' as [[r2 e2] [Er Hr2]].
    cbn [fst] in Er. subst r2.
    destruct (Proofs.sd_counit.sd_counit_gen_img_proof
                _ _ _ _ _ _ _ _ _ _ _ _
                V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                oB dB fuelB M _ _ _ k r e2 Hk Hr2) as [t [Hrep Himg]].
    exists t. split; [exact Himg|].
    unfold sat_repr in Hrep.
    destruct (key_lookup Nat.eq_dec (snd r) (sat_rows JT)) as [[e t1]|] eqn:EL;
      [|discriminate].
    injection Hrep as <-.
    apply Proofs.base_saturate.key_lookup_in in EL.
    exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
  (* ---- the foreign key steps ---- *)
  assert (Hfk : forall a x k0 b,
    In ((a, x), a) (dlo_rows D) ->
    assoc_lookup Fk1_eq_dec k0 (sch_fks (map_src M)) = Some (a, b) ->
    exists st path y, map_fk_img Fk1_eq_dec M k0 = Some (st, path)
      /\ delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Fk2_eq_dec JT
           path x = dl_ok y
      /\ In (Build_inst_eq (t_fk k0 (t_gen (a, x))) (t_gen (b, y)))
            (inst_eqs (dlo_pres D))
      /\ In ((b, y), b) (dlo_rows D)).
  { intros a0 x k0 b0 Hr E.
    destruct (Hdata (a0, x) a0 Hr) as (dd & Hdd & Hsub).
    assert (Hkin : In (k0, b0) (fks_from En1_eq_dec Fk1_eq_dec (map_src M) a0)).
    { unfold fks_from. apply in_map_iff. exists (k0, (a0, b0)).
      split; [reflexivity|]. apply filter_In.
      split; [exact (Proofs.sd_nat_gap_unit_en.sdng4_lk_first Fk1_eq_dec _ k0 (a0, b0) E)|].
      cbn.
      destruct (En1_eq_dec a0 a0) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    destruct (Proofs.sd_nat_gap_unit_en.sdng4_row_fk V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
                M _ _ (a0, x) a0 dd k0 b0 Hdd Hkin) as [y0 [Hy0 Hin]].
    unfold delta_fk in Hy0.
    destruct (map_fk_img Fk1_eq_dec M k0) as [[st path]|] eqn:Hm; [|discriminate].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hy0) as [y [Hp H1]].
    rewrite Proofs.sd_nat_gap_unit_en.sdng4_key_assoc, E in H1.
    injection H1 as <-.
    exists st, path, y. split; [reflexivity|]. split; [exact Hp|].
    split; [exact (Hsub _ Hin)|].
    (* the row (b0, y) of D *)
    destruct (fk_step' (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec)
                java_tys obj_test fk_var M Hwf k0 a0 b0 E)
      as (st' & path' & t2 & Himg' & Ha & Hb2 & Hs).
    rewrite Hm in Himg'. injection Himg' as <- <-.
    destruct (proj1 (Hrows (a0, x) a0 HD) Hr)
      as [_ (en2 & x' & Hen2 & Hx & Er)].
    injection Er as <-.
    rewrite Ha in Hen2. injection Hen2 as <-.
    destruct (pathA obj_test _ path (t_var fk_var) [(fk_var, st)] t2 Hs)
      as [e1 [Hv Hpt]].
    destruct (my_hs_var1 obj_test _ fk_var st fk_var (s_en e1) Hv) as [_ Ee].
    injection Ee as ->.
    pose proof (sdulev_path_end En2_eq_dec Fk2_eq_dec (map_dst M) path st t2 Hpt)
      as Hpe.
    destruct (Proofs.delta_inst_valid.tables_path_lands En2_eq_dec Fk2_eq_dec
                GenJ_eq_dec (map_dst M) dJ fuelJ (inst_collage J) JT HS
                path st t2 x Hx Hpe) as [y' [Hy' Hin']].
    rewrite (Proofs.delta_inst_valid.delta_path_tables Fk2_eq_dec JT path x y Hp)
      in Hy'.
    injection Hy' as <-.
    apply (proj2 (Hrows (b0, y) b0 HD)). split.
    - unfold map_en_img in Hb2. apply (lk_some En1_eq_dec) in Hb2.
      apply maps_to_in in Hb2.
      pose proof Hwf as (_ & _ & _ & W4 & _).
      exact (proj2 (W4 b0 t2 Hb2)).
    - exists t2, y. split; [exact Hb2|]. split; [exact Hin'|reflexivity]. }
  (* ---- f(a), sigma_M(f)(a), g(a) ---- *)
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [S1 [_ [Ets _]]].
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ S1)) as [Hn1 _].
  assert (HaI : In a (map fst (inst_gens (tf_src f)))).
  { rewrite Efs. apply in_map_iff. exists (a, e0). split; [reflexivity|].
    exact (maps_to_in _ _ _ Hmt). }
  destruct (Proofs.sigma_trans.sigma_trans_gen_img_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              Obj_eq_dec oA dA fuelA oB dB fuelB M f sf a Hsf HaI)
    as [v [w1 [Hfa [Htrv Hsfa]]]].
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg)
    as [_ [_ [Hcg _]]].
  assert (Hka : Spec.base_term_type.has_key
                  (inst_gens (tf_src (sto_trans sf))) a).
  { rewrite Ets.
    assert (Ha2 : In a (map fst (inst_gens (sgt_out_pres (sto_src sf)))))
      by (rewrite Hn1; exact HaI).
    apply in_map_iff in Ha2. destruct Ha2 as [[a2 e2] [Ea Ha2]].
    cbn [fst] in Ea. subst a2. exists e2. exact Ha2. }
  destruct (Hcg a Hka) as [v1 [w [Hv1 [Hw Hga]]]].
  rewrite Hsfa in Hv1. injection Hv1 as <-.
  rewrite Hb in Hga. injection Hga as <-.
  (* ---- the sort of f(a) ---- *)
  destruct Hf as (_ & _ & Hfs & _).
  assert (Hsv : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  Obj_eq_dec En1_eq_dec
                  (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) [] v
                = Some (inr e0)).
  { pose proof (Hfs a e0 v) as H0. rewrite Efs, Efd in H0.
    pose proof (H0 Hmt Hfa) as H1.
    unfold Spec.pi_universal.pu_sort_with in H1.
    apply Proofs.sd_univ_lits_entity.sdule_pu_ent in H1.
    exact H1. }
  destruct (sdulev_main (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              HsP HgP Hfst Hgen Hfk v e0 Hsv)
    as (t' & w' & x & Ht' & Hw' & Hnf & _ & Hpv).
  rewrite Htrv in Ht'. injection Ht' as <-.
  rewrite Hw in Hw'. injection Hw' as <-.
  rewrite Eb in Hnf. injection Hnf as <-.
  exists v. split; [exact Hfa|].
  unfold pres_provable in *. apply pv_symm. exact Hpv.
Qed.

Print Assumptions sdul_fds_gen_eval_proof.
