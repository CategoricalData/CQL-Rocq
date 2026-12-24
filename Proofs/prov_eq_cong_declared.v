(* Proofs for piece prov-eq-cong-declared (Spec/prov_eq_cong_declared.v). Route: declaring js on P's collage is
   P's collage with the equations o = o appended to its instance
   equations (pcd_with_objs). Then the transform with source D' = D with
   jsD's equations and target I' = I with jsI's, and the image lists of
   h, is valid in the undeclared sense (each added source equation
   o = o goes to t_obj o ty, sorted in I' since (o, ty) is in jsI), and
   prov_eq_transform_cong / prov_eq_transform_same (proved in
   Proofs/prov_eq_transform_cong.v) give the claims. tf_apply reads only
   the image lists, so applying the new transform is applying h.
   No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_transform_check Spec.base_saturate_correct Spec.pi_inst
  Spec.pi_universal Spec.prov_eq_transform_cong Spec.prov_eq_cong_declared.
From CqlCoq Require Proofs.prov_eq_transform_cong.

Set Warnings "-register-all".

Section PCD.

  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
          (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
          (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
          (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
          (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
          (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
          (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
          (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
          (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
          (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
          (En_eq_dec   : forall x y : En,   {x = y} + {x <> y}).

  (* ---------------------------------------------------------------- *)
  (* Fact 4: declaring is appending o = o instance equations.          *)
  (* ---------------------------------------------------------------- *)

  Definition pcd_with_objs {Gen Sk : Type}
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty))
      : inst_pres V Ty En Sym Fk Att Gen Sk Obj :=
    Build_inst_pres
      (inst_sch P) (inst_gens P) (inst_sks P)
      (inst_eqs P ++ map (fun p : Obj * Ty =>
         Build_inst_eq
           (t_obj V Ty Sym Fk Att Gen Sk Obj (fst p) (snd p))
           (t_obj V Ty Sym Fk Att Gen Sk Obj (fst p) (snd p))) js).

  Lemma pcd_fact4 {Gen Sk : Type} (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js :
    pi_declare (inst_collage P) js = inst_collage (pcd_with_objs P js).
  Proof.
    unfold pi_declare, inst_collage, pcd_with_objs. simpl.
    rewrite map_app, map_map, app_assoc. reflexivity.
  Qed.

  Lemma pcd_fact4_dst {Gen Sk : Type} (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js :
    pi_dec_collage P js = inst_collage (pcd_with_objs P js).
  Proof.
    destruct js as [|p js].
    - unfold pi_dec_collage, pcd_with_objs. simpl. rewrite app_nil_r.
      destruct P; reflexivity.
    - apply pcd_fact4.
  Qed.

  Lemma pcd_th_src_eq {Gen Sk : Type} (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js :
    pcd_th_src P js = col_theory (inst_collage (pcd_with_objs P js)).
  Proof. unfold pcd_th_src. rewrite pcd_fact4. reflexivity. Qed.

  Lemma pcd_th_dst_eq {Gen Sk : Type} (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js :
    pcd_th_dst P js = col_theory (inst_collage (pcd_with_objs P js)).
  Proof. unfold pcd_th_dst. rewrite pcd_fact4_dst. reflexivity. Qed.

  (* ---------------------------------------------------------------- *)
  (* A declared value has its type as sort.                            *)
  (* ---------------------------------------------------------------- *)

  Lemma pcd_lookup_obj {Gen Sk : Type}
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
      (o : Obj) (ty : Ty) (L : list (Obj * Ty)) rest :
    In (o, ty) L ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec
      (map (fun p : Obj * Ty =>
              (h_obj Ty Sym Fk Att Gen Sk Obj (fst p) (snd p),
               (@nil (Ty + En), @inl Ty En (snd p)))) L ++ rest)
      [] (t_obj V Ty Sym Fk Att Gen Sk Obj o ty) = Some (inl ty).
  Proof.
    induction L as [|[p q] L IH]; intros Hin; [destruct Hin|].
    cbn. destruct (Ty_eq_dec ty q) as [->|Hne].
    - destruct (Obj_eq_dec o p) as [->|Hne2].
      + reflexivity.
      + destruct Hin as [Hin|Hin]; [injection Hin as <- ; contradiction|].
        specialize (IH Hin). cbn in IH. exact IH.
    - destruct Hin as [Hin|Hin]; [injection Hin as <- <-; contradiction|].
      specialize (IH Hin). cbn in IH. exact IH.
  Qed.

  Lemma pcd_obj_sort {Gen Sk : Type}
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
      (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) js o ty :
    In (o, ty) js ->
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec
      (col_theory (inst_collage (pcd_with_objs P js))) []
      (t_obj V Ty Sym Fk Att Gen Sk Obj o ty) = Some (inl ty).
  Proof.
    intros Hin. rewrite <- pcd_fact4.
    unfold sort_of, col_theory, col_to_kb, kb_syms_of. cbn [kb_syms].
    unfold kb_obj_entries.
    apply pcd_lookup_obj.
    apply in_flat_map.
    exists (Build_col_eq []
              (t_obj V Ty Sym Fk Att Gen Sk Obj o ty)
              (t_obj V Ty Sym Fk Att Gen Sk Obj o ty)).
    split.
    - unfold pi_declare. cbn [col_eqs]. apply in_or_app. right.
      apply in_map_iff. exists (o, ty). split; [reflexivity|exact Hin].
    - cbn. left. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* tf_apply reads only the image lists.                              *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation TF := (transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj).

  Definition pcd_targs (T : TF) (args : list (term V Ty Sym Fk Att Gen1 Sk1 Obj))
      : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
    (fix go (xs : list (term V Ty Sym Fk Att Gen1 Sk1 Obj)) {struct xs}
       : list (term V Ty Sym Fk Att Gen2 Sk2 Obj) + tf_missing Gen1 Sk1 :=
       match xs with
       | [] => inl []
       | x :: xs' =>
           match tf_apply Gen1_eq_dec Sk1_eq_dec T x with
           | inr e => inr e
           | inl y =>
               match go xs' with
               | inl ys => inl (y :: ys)
               | inr e => inr e
               end
           end
       end) args.

  Lemma pcd_tf_apply_sym (T : TF) f args :
    tf_apply Gen1_eq_dec Sk1_eq_dec T (t_sym V Ty Sym Fk Att Gen1 Sk1 Obj f args) =
    match pcd_targs T args with
    | inl ys => inl (t_sym V Ty Sym Fk Att Gen2 Sk2 Obj f ys)
    | inr e => inr e
    end.
  Proof. reflexivity. Qed.

  Lemma pcd_tf_apply_ext (T1 T2 : TF) :
    tf_gens T1 = tf_gens T2 -> tf_sks T1 = tf_sks T2 ->
    forall t, tf_apply Gen1_eq_dec Sk1_eq_dec T1 t = tf_apply Gen1_eq_dec Sk1_eq_dec T2 t.
  Proof.
    intros Hg Hs t.
    induction t as [x|f args IH|a u IH|k u IH|g|s0|o ty]
      using Proofs.prov_eq_transform_cong.term_ind'.
    - reflexivity.
    - rewrite !pcd_tf_apply_sym.
      assert (E : pcd_targs T1 args = pcd_targs T2 args).
      { induction IH as [|u us Hu Hus IHus]; [reflexivity|].
        cbn [pcd_targs]. unfold pcd_targs in IHus. rewrite Hu, IHus. reflexivity. }
      rewrite E. reflexivity.
    - cbn [tf_apply]. rewrite IH. reflexivity.
    - cbn [tf_apply]. rewrite IH. reflexivity.
    - cbn [tf_apply]. unfold tf_gen_img. rewrite Hg. reflexivity.
    - cbn [tf_apply]. unfold tf_sk_img. rewrite Hs. reflexivity.
    - reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The lifted transform and its validity.                            *)
  (* ---------------------------------------------------------------- *)

  Definition pcd_lift (D : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
      (I : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) jsD jsI (h : TF) : TF :=
    Build_transform (pcd_with_objs D jsD) (pcd_with_objs I jsI) (tf_gens h) (tf_sks h).

  Lemma pcd_lift_apply D I jsD jsI (h : TF) t :
    tf_apply Gen1_eq_dec Sk1_eq_dec (pcd_lift D I jsD jsI h) t
    = tf_apply Gen1_eq_dec Sk1_eq_dec h t.
  Proof. apply pcd_tf_apply_ext; reflexivity. Qed.

  Local Abbreviation dsort th :=
    (pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th).
  Local Abbreviation deq th :=
    (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th).

  Lemma pcd_deq_iff (I : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) jsI u v :
    deq (pcd_th_dst I jsI) u v <->
    pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (pcd_with_objs I jsI) u v.
  Proof. unfold pcd_eq, pres_provable. rewrite pcd_th_dst_eq. reflexivity. Qed.

  Lemma pcd_dsort_eq (I : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) jsI u :
    dsort (pcd_th_dst I jsI) u =
    ptc_dst_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec (pcd_with_objs I jsI) u.
  Proof. unfold pcd_sort, ptc_dst_sort. rewrite pcd_th_dst_eq. reflexivity. Qed.

  Lemma pcd_lift_valid D I jsD jsI (h : TF) :
    pu_tf_valid Gen1_eq_dec Sk1_eq_dec (dsort (pcd_th_dst I jsI))
      (deq (pcd_th_dst I jsI)) D I h ->
    incl jsD jsI ->
    ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
      (pcd_lift D I jsD jsI h).
  Proof.
    intros [Hsrc [Hdst [Hg [Hs Hr]]]] Hincl.
    split; [|split].
    - intros g en Hm. destruct (Hg g en Hm) as [u [Hu Hsu]].
      exists u. split; [exact Hu|]. rewrite pcd_dsort_eq in Hsu. exact Hsu.
    - intros s ty Hm. destruct (Hs s ty Hm) as [u [Hu Hsu]].
      exists u. split; [exact Hu|]. rewrite pcd_dsort_eq in Hsu. exact Hsu.
    - intros e He. cbn [pcd_lift tf_src pcd_with_objs inst_eqs] in He.
      apply in_app_iff in He. destruct He as [He|He].
      + rewrite <- Hsrc in He. destruct (Hr e He) as [l [r [[Hl Hrr] Hlr]]].
        exists l, r. split.
        * unfold tfc_images, tfc_trans in *. rewrite !pcd_lift_apply. split; assumption.
        * apply pcd_deq_iff. exact Hlr.
      + apply in_map_iff in He. destruct He as [[o ty] [<- Hin]].
        exists (t_obj V Ty Sym Fk Att Gen2 Sk2 Obj o ty),
               (t_obj V Ty Sym Fk Att Gen2 Sk2 Obj o ty).
        split; [split; reflexivity|].
        cbn [tf_dst pcd_lift]. unfold pres_provable.
        eapply pv_refl.
        * intros x s0 Hx. destruct Hx.
        * apply pcd_obj_sort. exact (Hincl _ Hin).
  Qed.

End PCD.

(* ------------------------------------------------------------------ *)
(* The two propositions.                                               *)
(* ------------------------------------------------------------------ *)

Theorem prov_eq_cong_declared_proof : prov_eq_cong_declared.
Proof.
  unfold prov_eq_cong_declared.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Vd Tyd Symd Fkd Attd
    G1d S1d G2d S2d Objd End h jsD jsI Hsch Hval Hincl t t' Hpv.
  set (h' := pcd_lift (tf_src h) (tf_dst h) jsD jsI h).
  assert (Hv' := pcd_lift_valid Vd Tyd Symd Fkd Attd G1d S1d G2d S2d Objd End
                   (tf_src h) (tf_dst h) jsD jsI h Hval Hincl).
  assert (Hsch' : inst_sch (tf_src h') = inst_sch (tf_dst h')) by exact Hsch.
  assert (Hpv' : pres_provable Vd Tyd Symd Fkd Attd G1d S1d Objd End (tf_src h') t t').
  { unfold pres_provable. cbn [h' pcd_lift tf_src].
    rewrite <- pcd_th_src_eq. exact Hpv. }
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof
              V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Vd Tyd Symd Fkd Attd
              G1d S1d G2d S2d Objd End h' Hsch' Hv' t t' Hpv')
    as [u [u' [Hu [Hu' Huu]]]].
  exists u, u'.
  split; [|split].
  - rewrite <- (pcd_lift_apply G1d S1d (tf_src h) (tf_dst h) jsD jsI h). exact Hu.
  - rewrite <- (pcd_lift_apply G1d S1d (tf_src h) (tf_dst h) jsD jsI h). exact Hu'.
  - apply pcd_deq_iff. exact Huu.
Qed.

Theorem prov_eq_same_declared_proof : prov_eq_same_declared.
Proof.
  unfold prov_eq_same_declared.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Vd Tyd Symd Fkd Attd
    G1d S1d G2d S2d Objd End h1 h2 jsD jsI Hsrc Hdst Hsch Hv1 Hv2 Hsame Hincl t s Hs.
  set (D := tf_src h1) in *. set (I := tf_dst h1) in *.
  set (h1' := pcd_lift D I jsD jsI h1).
  set (h2' := pcd_lift D I jsD jsI h2).
  assert (Hv1' := pcd_lift_valid Vd Tyd Symd Fkd Attd G1d S1d G2d S2d Objd End
                   D I jsD jsI h1 Hv1 Hincl).
  assert (Hv2' := pcd_lift_valid Vd Tyd Symd Fkd Attd G1d S1d G2d S2d Objd End
                   D I jsD jsI h2 Hv2 Hincl).
  assert (Hsch' : inst_sch (tf_src h1') = inst_sch (tf_dst h1')) by exact Hsch.
  assert (Hsame' : ptc_same Vd Tyd Symd Fkd Attd G1d S1d G2d S2d Objd End h1' h2').
  { destruct Hsame as [Hg Hk]. split.
    - intros g en Hm. destruct (Hg g en Hm) as [u1 [u2 [H1 [H2 H3]]]].
      exists u1, u2. split; [exact H1|]. split; [exact H2|].
      apply pcd_deq_iff. exact H3.
    - intros k ty Hm. destruct (Hk k ty Hm) as [u1 [u2 [H1 [H2 H3]]]].
      exists u1, u2. split; [exact H1|]. split; [exact H2|].
      apply pcd_deq_iff. exact H3. }
  assert (Hs' : sort_of Vd Tyd Symd Fkd Attd G1d S1d Objd End
                  (col_theory (inst_collage (tf_src h1'))) [] t = Some s).
  { cbn [h1' pcd_lift tf_src]. rewrite <- pcd_th_src_eq. exact Hs. }
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_same_proof
              V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Vd Tyd Symd Fkd Attd
              G1d S1d G2d S2d Objd End h1' h2' eq_refl eq_refl Hsch'
              Hv1' Hv2' Hsame' t s Hs')
    as [u [u' [Hu [Hu' Huu]]]].
  exists u, u'.
  split; [|split].
  - rewrite <- (pcd_lift_apply G1d S1d D I jsD jsI h1). exact Hu.
  - rewrite <- (pcd_lift_apply G1d S1d D I jsD jsI h2). exact Hu'.
  - apply pcd_deq_iff. exact Huu.
Qed.

Print Assumptions prov_eq_cong_declared_proof.
Print Assumptions prov_eq_same_declared_proof.
