(* Helper for step s03, talg case (pi-universal-nodup):
   labelled nulls of translated terms are generators, so h^b applies.
     s03n_tx_nulls  a sorted J term t with trans_x t = y: every labelled
                    null of y is a key of talg_gens (inst_sch JP)... JT.
     s03n_flat_img  under h^b = pu_flat... = pu_ok f, every labelled
                    null of D has an image under f.
     s03n_emb_tf    an embedded talg term whose nulls all have images
                    is sent by tf_apply f to some term.
   Used by the talg case (s03_Etalg.v) and usable by the att case.
   All Qed, nothing assumed. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_saturate.
From CqlCoq Require Spec.pi_universal Spec.delta_inst Spec.base_transform
  Spec.base_talg Spec.base_saturate_correct Spec.base_collage Spec.base_instance
  Spec.base_schema Spec.base_decide_cong Spec.pi_types Spec.pi_inst
  Proofs.pi_universal Proofs.sd_nat_gap_counit_ty Proofs.sd_valid_cresp_talg
  Proofs.sort_with_check_agree Proofs.map_trans_respects_tables
  Proofs.delta_inst_valid Proofs.talg_nf_sorts Proofs.sigma_pointwise
  Proofs.sd_base Proofs.base_decide_sound Proofs.pi_types.
Set Warnings "-register-all,-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Nulls.
  Context {V Ty Sym Fk2 Att2 GenJ SkJ Obj En2 : Type}.
  Variable Vd   : forall x y : V,    {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gend : forall x y : GenJ, {x = y} + {x <> y}.
  Variable Skd  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En2d : forall x y : En2,  {x = y} + {x <> y}.
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.

  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation TX := (Spec.base_talg.trans_x Fk2d Gend JT).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort Vd Tyd Symd Fk2d Att2d
                              Gend Skd Objd En2d
                              (Spec.base_collage.kb_syms_of
                                 (Spec.base_collage.inst_collage JP))).
  Local Abbreviation TG := (map fst (Spec.base_talg.talg_gens En2d Att2d Skd
                              (Spec.base_instance.inst_sch JP)
                              (Spec.base_collage.inst_collage JP) JT)).

  Fixpoint s03n_tx_list (args : list tm2)
      : Spec.base_talg.ta_run V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj (list ttm) :=
    match args with
    | [] => Spec.base_talg.ta_ok []
    | u :: us =>
        match TX u with
        | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
        | Spec.base_talg.ta_ok u' =>
            match s03n_tx_list us with
            | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
            | Spec.base_talg.ta_ok us' => Spec.base_talg.ta_ok (u' :: us')
            end
        end
    end.

  Lemma s03n_tx_sym f (args : list tm2) :
    TX (t_sym f args) =
    match s03n_tx_list args with
    | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
    | Spec.base_talg.ta_ok a => Spec.base_talg.ta_ok (t_sym f a)
    end.
  Proof.
    cbn [Spec.base_talg.trans_x].
    first [reflexivity
          | lazymatch goal with |- context [match ?X with _ => _ end] =>
              replace X with (s03n_tx_list args); [reflexivity|] end;
            induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Definition s03n_P (t : tm2) : Prop :=
    forall s y, KS [] t = Some s -> TX t = Spec.base_talg.ta_ok y ->
      forall g, In g (Spec.pi_types.pi_types_nulls y) -> In g TG.

  Lemma s03n_tx_list_nulls (args : list tm2) :
    Forall s03n_P args ->
    (forall a, In a args -> exists s', KS [] a = Some s') ->
    forall ys, s03n_tx_list args = Spec.base_talg.ta_ok ys ->
      forall g, In g (concat (map Spec.pi_types.pi_types_nulls ys)) -> In g TG.
  Proof.
    induction args as [|a args IH]; intros HF Hsa ys Hx g Hg.
    - cbn in Hx. injection Hx as <-. cbn in Hg. destruct Hg.
    - cbn [s03n_tx_list] in Hx.
      destruct (TX a) as [ya|wh] eqn:Ea; [|discriminate Hx].
      destruct (s03n_tx_list args) as [ys'|wh] eqn:Eys; [|discriminate Hx].
      injection Hx as <-.
      cbn [map concat] in Hg. apply in_app_or in Hg. destruct Hg as [Hg|Hg].
      + destruct (Hsa a (or_introl eq_refl)) as [sa Hsa'].
        exact (Forall_inv HF sa ya Hsa' Ea g Hg).
      + exact (IH (Forall_inv_tail HF) (fun a' H => Hsa a' (or_intror H))
                 ys' eq_refl g Hg).
  Qed.

  Lemma s03n_tx_nulls :
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fk2d Att2d Gend Skd
      Objd En2d JP JT ->
    (forall a en ty, In (a, (en, ty)) (Spec.base_schema.sch_atts
                                         (Spec.base_instance.inst_sch JP)) ->
                     In en (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch JP))) ->
    forall t s y, KS [] t = Some s -> TX t = Spec.base_talg.ta_ok y ->
      forall g, In g (Spec.pi_types.pi_types_nulls y) -> In g TG.
  Proof.
    intros Hpres Hens.
    destruct Hpres as [Hnd [_ [Hall _]]].
    intro t. revert t.
    apply (Proofs.sd_nat_gap_counit_ty.sdng8_term_ind s03n_P).
    - intros x. unfold s03n_P. intros s y Hs _. cbn in Hs. discriminate Hs.
    - intros f args IHs. unfold s03n_P. intros s y Hs Hx g Hg.
      rewrite s03n_tx_sym in Hx.
      destruct (s03n_tx_list args) as [ys|wh] eqn:Eys; [|discriminate Hx].
      injection Hx as <-.
      rewrite Proofs.pi_types.nulls_sym in Hg.
      assert (Hsa : forall a, In a args -> exists s', KS [] a = Some s').
      { intros a Ha.
        exact (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ (t_sym f args) s Hs a Ha). }
      exact (s03n_tx_list_nulls args IHs Hsa ys Eys g Hg).
    - intros a arg _. unfold s03n_P. intros s y Hs Hx g Hg.
      cbn [Spec.base_talg.trans_x] in Hx.
      destruct (Spec.base_talg.talg_nf Fk2d Gend JT arg) as [x|] eqn:Ex;
        [|discriminate Hx].
      injection Hx as <-.
      cbn in Hg. destruct Hg as [<-|[]].
      destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ Hs)
        as [s0 [L Hu]].
      rewrite Proofs.sort_with_check_agree.swc_lk_att in L.
      destruct (assoc_lookup Att2d a
                  (Spec.base_collage.col_atts (Spec.base_collage.inst_collage JP)))
        as [[e ty]|] eqn:E2; [|discriminate L].
      cbn in L. injection L as E3 E4. subst s0.
      destruct (Hall e arg Hu) as [x' [r' [Hx' [Hrow _]]]].
      rewrite Proofs.sd_base.sdb_talg_nf_sat_nf in Ex.
      rewrite Ex in Hx'. injection Hx' as <-.
      change (Spec.base_collage.col_atts (Spec.base_collage.inst_collage JP))
        with (Spec.base_schema.sch_atts (Spec.base_instance.inst_sch JP)) in E2.
      pose proof (Proofs.sd_valid_cresp_talg.sdvcrt_assoc_in _ _ _ _ E2) as Hin.
      pose proof (Hens a e ty Hin) as He.
      rewrite <- Proofs.talg_nf_sorts.tns_kl_al in E2.
      pose proof (Proofs.delta_inst_valid.atts_from_of_key En2d Att2d _ e a ty E2)
        as Haf.
      assert (Hxe : In x (Spec.base_saturate.sat_en En2d JT e)).
      { apply Proofs.sigma_pointwise.pw_sat_en_in. exists r'. exact Hrow. }
      unfold Spec.base_talg.talg_gens. rewrite map_app. apply in_or_app. right.
      apply in_map_iff. exists (inr (x, a), ty). split; [reflexivity|].
      apply in_flat_map. exists e. split; [exact He|].
      apply in_flat_map. exists x. split; [exact Hxe|].
      apply in_map_iff. exists (a, ty). split; [reflexivity|exact Haf].
    - intros k0 arg _. unfold s03n_P. intros s y Hs Hx.
      cbn [Spec.base_talg.trans_x] in Hx. discriminate Hx.
    - intros g0. unfold s03n_P. intros s y Hs Hx.
      cbn [Spec.base_talg.trans_x] in Hx. discriminate Hx.
    - intros s0. unfold s03n_P. intros s y Hs Hx g Hg.
      cbn [Spec.base_talg.trans_x] in Hx. injection Hx as <-.
      cbn in Hg. destruct Hg as [<-|[]].
      cbn [Spec.base_decide_cong.kb_sort] in Hs.
      rewrite Proofs.sort_with_check_agree.swc_lk_sk in Hs.
      destruct (assoc_lookup Skd s0
                  (Spec.base_collage.col_sks (Spec.base_collage.inst_collage JP)))
        as [d|] eqn:E2; [|discriminate Hs].
      rewrite <- Proofs.talg_nf_sorts.tns_kl_al in E2.
      apply Proofs.talg_nf_sorts.tns_kl_first in E2.
      unfold Spec.base_talg.talg_gens. rewrite map_app. apply in_or_app. left.
      apply in_map_iff. exists (inl s0, d). split; [reflexivity|].
      apply in_map_iff. exists (s0, d). split; [reflexivity|exact E2].
    - intros ob ty. unfold s03n_P. intros s y Hs Hx g Hg.
      cbn [Spec.base_talg.trans_x] in Hx. injection Hx as <-.
      cbn in Hg. destruct Hg.
  Qed.
End Nulls.

(* A Forall2 that keeps keys gives every key of the left list a value
   in the right list. *)
Lemma s03n_forall2_keys {A B C : Type} (dec : forall x y : A, {x = y} + {x <> y})
    (Q : A * B -> A * C -> Prop) (l1 : list (A * B)) (l2 : list (A * C)) :
  Forall2 (fun p q => fst q = fst p /\ Q p q) l1 l2 ->
  forall g, In g (map fst l1) -> exists u, assoc_lookup dec g l2 = Some u.
Proof.
  induction 1 as [|p q l1' l2' [Hq _] _ IH]; intros g Hg; [destruct Hg|].
  destruct q as [k v]. cbn [map fst] in Hg. cbn [fst] in Hq. subst k.
  cbn [assoc_lookup]. destruct (dec g (fst p)) as [_|N].
  - exists v. reflexivity.
  - destruct Hg as [E|Hg]; [exfalso; exact (N (eq_sym E))|exact (IH g Hg)].
Qed.

Section Emb.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2)
                 Gen Sk Obj.

  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                               (Spec.base_talg.talg_gen SkJ Att2) Obj).
  Local Abbreviation RUN := (Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation EMB := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation TF := (Spec.base_transform.tf_apply
                              (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                              (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f).
  Local Abbreviation IMG := (Spec.base_transform.tf_sk_img
                               (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f).

  Fixpoint s03n_emb_list (ts : list ttm) : RUN (list tmD) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (EMB u) (fun u' =>
          Spec.delta_inst.dl_bind (s03n_emb_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint s03n_tf_list (xs : list tmD) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match TF x with
        | inr e => inr e
        | inl y =>
            match s03n_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Lemma s03n_emb_sym g (args : list ttm) :
    EMB (t_sym g args) =
    Spec.delta_inst.dl_bind (s03n_emb_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym g a)).
  Proof.
    cbn [Spec.delta_inst.delta_embed].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma s03n_tf_sym g (us : list tmD) :
    TF (t_sym g us) =
    match s03n_tf_list us with
    | inl ys => inl (t_sym g ys)
    | inr e => inr e
    end.
  Proof.
    cbn [Spec.base_transform.tf_apply].
    first [reflexivity
          | lazymatch goal with |- context [match ?X with _ => _ end] =>
              replace X with (s03n_tf_list us); [reflexivity|] end;
            induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Definition s03n_PE (y : ttm) : Prop :=
    forall ey, EMB y = Spec.delta_inst.dl_ok ey ->
      (forall g, In g (Spec.pi_types.pi_types_nulls y) -> exists u, IMG g = Some u) ->
      exists l, TF ey = inl l.

  Lemma s03n_emb_tf_list (args : list ttm) :
    Forall s03n_PE args ->
    forall eys, s03n_emb_list args = Spec.delta_inst.dl_ok eys ->
      (forall g, In g (concat (map Spec.pi_types.pi_types_nulls args)) ->
                 exists u, IMG g = Some u) ->
      exists ls, s03n_tf_list eys = inl ls.
  Proof.
    induction args as [|y args IH]; intros HF eys He Hn.
    - cbn in He. injection He as <-. exists []. reflexivity.
    - cbn [s03n_emb_list] in He.
      destruct (EMB y) as [ey|w] eqn:Ey;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      destruct (s03n_emb_list args) as [eys'|w] eqn:Eys;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      injection He as <-.
      cbn [map concat] in Hn.
      destruct (Forall_inv HF ey Ey
                  (fun g Hg => Hn g (in_or_app _ _ _ (or_introl Hg)))) as [l0 El].
      destruct (IH (Forall_inv_tail HF) eys' eq_refl
                  (fun g Hg => Hn g (in_or_app _ _ _ (or_intror Hg)))) as [ls' Els].
      exists (l0 :: ls'). cbn [s03n_tf_list]. rewrite El, Els. reflexivity.
  Qed.

  Lemma s03n_emb_tf : forall y, s03n_PE y.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros x. unfold s03n_PE. intros ey He _.
      cbn [Spec.delta_inst.delta_embed] in He. discriminate He.
    - intros g args IH. unfold s03n_PE. intros ey He Hn.
      rewrite s03n_emb_sym in He.
      destruct (s03n_emb_list args) as [eys|w] eqn:Eys;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      injection He as <-.
      rewrite Proofs.pi_types.nulls_sym in Hn.
      destruct (s03n_emb_tf_list args IH eys Eys Hn) as [ls Els].
      exists (t_sym g ls). rewrite s03n_tf_sym, Els. reflexivity.
    - intros a0. destruct a0.
    - intros k0. destruct k0.
    - intros g0. destruct g0.
    - intros g. unfold s03n_PE. intros ey He Hn.
      cbn [Spec.delta_inst.delta_embed] in He. injection He as <-.
      cbn [Spec.base_transform.tf_apply].
      destruct (Hn g (or_introl eq_refl)) as [u Hu].
      change (Spec.base_transform.tf_sk_img
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) f g)
        with (IMG g).
      rewrite Hu. exists u. reflexivity.
    - intros ob ty. unfold s03n_PE. intros ey He _.
      cbn [Spec.delta_inst.delta_embed] in He. injection He as <-.
      exists (t_obj ob ty). reflexivity.
  Qed.

  Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj.
  Variable D : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj.
  Variable h : Spec.pi_universal.pu_hom En2 GenJ SkJ (term V Ty Sym Fk1 Att1 Gen Sk Obj).

  Lemma s03n_flat_img :
    Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec IP o JT D h = Spec.pi_universal.pu_ok f ->
    forall g, In g (map fst (Spec.base_instance.inst_sks D)) ->
      exists u, IMG g = Some u.
  Proof.
    intros Hf.
    destruct (Proofs.pi_universal.pu_flat_ok_inv En1_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h f Hf)
      as (_ & _ & _ & Hs).
    unfold Spec.base_transform.tf_sk_img.
    exact (s03n_forall2_keys _ _ _ _ Hs).
  Qed.

  (* The null lemma for one embedded term: if every labelled null of the
     talg term y is a labelled null of D, then h^b succeeds on y. *)
  Lemma s03n_emb_ok :
    Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec IP o JT D h = Spec.pi_universal.pu_ok f ->
    forall y ey, EMB y = Spec.delta_inst.dl_ok ey ->
      (forall g, In g (Spec.pi_types.pi_types_nulls y) ->
                 In g (map fst (Spec.base_instance.inst_sks D))) ->
      exists l, TF ey = inl l.
  Proof.
    intros Hf y ey He Hn.
    exact (s03n_emb_tf y ey He (fun g Hg => s03n_flat_img Hf g (Hn g Hg))).
  Qed.
End Emb.

Print Assumptions s03n_tx_nulls.
Print Assumptions s03n_emb_tf.
Print Assumptions s03n_flat_img.
Print Assumptions s03n_emb_ok.
