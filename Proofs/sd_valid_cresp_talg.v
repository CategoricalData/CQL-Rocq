(* Piece sd-valid: the step
   Proofs.sd_valid_cresp_iface.sdvcr_step_talg. Helpers carry the prefix
   sdvcrt_. Nothing assumed.

   Plan.
   (A) embed: for a talg term y, tf_apply (map_trans_term (delta_embed y))
       is delta_reprT JT y (the counit sends each labelled null g to
       delta_reprT JT (t_sk g)).
   (E) an equation (a0, b0) of talg_eqs JA is trans_x of two terms lhs,
       rhs of JP that are provably equal in JP (an axiom of the collage,
       for schema equations instantiated at a row representative).
   (R) readback: delta_reprT JT (trans_x b) is provably equal to b.
   So l = RT a0 ~ lhs ~ rhs ~ RT b0 = rr. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_counit Spec.base_instance_check.
From CqlCoq Require Proofs.sd_valid_cresp_iface Proofs.sd_valid_counit_shape
  Proofs.sd_counit Proofs.sd_nat_gap_counit_ty Proofs.sd_nat_lits_bridge
  Proofs.map_trans_respects_tables Proofs.map_trans_respects_core
  Proofs.sigma_pointwise Proofs.sd_base Proofs.base_decide_sound
  Proofs.base_saturate_correct Proofs.check_sort_to_sort_of
  Proofs.sort_with_check_agree Proofs.delta_pres_obs_eqs
  Proofs.sigma_talg_presents_repr_ffwd2 Proofs.base_term Proofs.base_term_type.
From CqlCoq Require Spec.base_decide_sound Spec.sd_valid Spec.map_respects_lits
  Spec.pi_universal Spec.base_decide_cong Spec.base_schema_check
  Spec.base_typeside_check Spec.pi_inst.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sdvcrt_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn [assoc_lookup]; intro H; [discriminate H|].
  destruct (dec k k') as [->|_].
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Section Talg.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,    {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1d : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2d : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen Sk Obj.

  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation tmD2 := (term V Ty Sym Fk2 Att2 (Spec.delta_inst.delta_row En1)
                               (Spec.base_talg.talg_gen Sk Att2) Obj).
  Local Abbreviation RUN := (Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation EMB := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation RT := (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1
                               En2 Fk2 Att2 Gen Sk Obj JT).
  Local Abbreviation TX := (Spec.base_talg.trans_x Fk2d Gend JT).
  Local Abbreviation MT := (Spec.base_translate.map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation TF := (Spec.base_transform.tf_apply
                              (Spec.delta_inst.delta_row_eq_dec En1d)
                              (Spec.base_talg.talg_gen_eq_dec Att2d Skd)
                              (Spec.sd_counit.sdo_trans o)).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort Vd Tyd Symd Fk2d Att2d
                              Gend Skd Objd En2d
                              (Spec.base_collage.kb_syms_of
                                 (Spec.base_collage.inst_collage JP))).
  Local Abbreviation TH := (Spec.base_saturate_correct.col_theory
                              (Spec.base_collage.inst_collage JP)).
  Local Abbreviation PV := (Spec.base_decide_sound.provable Vd Tyd Symd Fk2d Att2d
                              Gend Skd Objd En2d TH).
  Local Abbreviation PA := (Spec.base_decide_sound.provable_args Vd Tyd Symd Fk2d
                              Att2d Gend Skd Objd En2d TH).

  (* ---- list versions of the inner fixpoints ---- *)

  Fixpoint sdvcrt_emb_list (ts : list ttm) : RUN (list tmD) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (EMB u) (fun u' =>
          Spec.delta_inst.dl_bind (sdvcrt_emb_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint sdvcrt_rt_list (ts : list ttm) : RUN (list tm2) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (RT u) (fun u' =>
          Spec.delta_inst.dl_bind (sdvcrt_rt_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint sdvcrt_tx_list (ts : list tm2)
      : Spec.base_talg.ta_run V Ty En2 Sym Fk2 Att2 Gen Sk Obj (list ttm) :=
    match ts with
    | [] => Spec.base_talg.ta_ok []
    | u :: us =>
        match TX u with
        | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
        | Spec.base_talg.ta_ok u' =>
            match sdvcrt_tx_list us with
            | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
            | Spec.base_talg.ta_ok us' => Spec.base_talg.ta_ok (u' :: us')
            end
        end
    end.

  Fixpoint sdvcrt_mt_list (l : list tmD)
      : sum (list tmD2) (Spec.base_translate.trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match MT x with
        | Spec.base_translate.tr_err e => inr e
        | Spec.base_translate.tr_ok r =>
            match sdvcrt_mt_list l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Fixpoint sdvcrt_tf_list (xs : list tmD2)
      : sum (list tm2) (Spec.base_transform.tf_missing
                          (Spec.delta_inst.delta_row En1)
                          (Spec.base_talg.talg_gen Sk Att2)) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match TF x with
        | inr e => inr e
        | inl y =>
            match sdvcrt_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Lemma sdvcrt_emb_sym f (args : list ttm) :
    EMB (t_sym f args) =
    Spec.delta_inst.dl_bind (sdvcrt_emb_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym f a)).
  Proof.
    cbn [Spec.delta_inst.delta_embed].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdvcrt_rt_sym f (args : list ttm) :
    RT (t_sym f args) =
    Spec.delta_inst.dl_bind (sdvcrt_rt_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym f a)).
  Proof.
    cbn [Spec.delta_inst.delta_reprT].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdvcrt_tx_sym f (args : list tm2) :
    TX (t_sym f args) =
    match sdvcrt_tx_list args with
    | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
    | Spec.base_talg.ta_ok a => Spec.base_talg.ta_ok (t_sym f a)
    end.
  Proof.
    cbn [Spec.base_talg.trans_x].
    first [reflexivity
          | lazymatch goal with |- context [match ?X with _ => _ end] =>
              replace X with (sdvcrt_tx_list args); [reflexivity|] end;
            induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdvcrt_mt_sym f (args : list tmD) :
    MT (t_sym f args) =
    match sdvcrt_mt_list args with
    | inl rs => Spec.base_translate.tr_ok (t_sym f rs)
    | inr e => Spec.base_translate.tr_err e
    end.
  Proof.
    cbn [Spec.base_translate.map_trans_term].
    first [reflexivity
          | lazymatch goal with |- context [match ?X with _ => _ end] =>
              replace X with (sdvcrt_mt_list args); [reflexivity|] end;
            induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdvcrt_tf_sym f (us : list tmD2) :
    TF (t_sym f us) =
    match sdvcrt_tf_list us with
    | inl ys => inl (t_sym f ys)
    | inr e => inr e
    end.
  Proof.
    cbn [Spec.base_transform.tf_apply].
    first [reflexivity
          | lazymatch goal with |- context [match ?X with _ => _ end] =>
              replace X with (sdvcrt_tf_list us); [reflexivity|] end;
            induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  (* ---- (A) embed, translate, transform = delta_reprT ---- *)

  Definition sdvcrt_PA (y : ttm) : Prop :=
    forall ey a l, EMB y = Spec.delta_inst.dl_ok ey ->
      MT ey = Spec.base_translate.tr_ok a -> TF a = inl l ->
      RT y = Spec.delta_inst.dl_ok l.

  Lemma sdvcrt_embA_list (args : list ttm) :
    Forall sdvcrt_PA args ->
    forall eys rs ls, sdvcrt_emb_list args = Spec.delta_inst.dl_ok eys ->
      sdvcrt_mt_list eys = inl rs -> sdvcrt_tf_list rs = inl ls ->
      sdvcrt_rt_list args = Spec.delta_inst.dl_ok ls.
  Proof.
    induction args as [|y args IH]; intros HF eys rs ls He Hm Ht.
    - cbn in He. injection He as <-. cbn in Hm. injection Hm as <-.
      cbn in Ht. injection Ht as <-. reflexivity.
    - cbn [sdvcrt_emb_list] in He.
      destruct (EMB y) as [ey|w] eqn:Ey;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      destruct (sdvcrt_emb_list args) as [eys'|w] eqn:Eys;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      injection He as <-.
      cbn [sdvcrt_mt_list] in Hm.
      destruct (MT ey) as [r|e] eqn:Er; [|discriminate Hm].
      destruct (sdvcrt_mt_list eys') as [rs'|e] eqn:Ers; [|discriminate Hm].
      injection Hm as <-.
      cbn [sdvcrt_tf_list] in Ht.
      destruct (TF r) as [l0|e] eqn:El; [|discriminate Ht].
      destruct (sdvcrt_tf_list rs') as [ls'|e] eqn:Els; [|discriminate Ht].
      injection Ht as <-.
      pose proof (Forall_inv HF) as Py. pose proof (Forall_inv_tail HF) as HFs.
      cbn [sdvcrt_rt_list].
      rewrite (Py ey r l0 Ey Er El).
      cbn [Spec.delta_inst.dl_bind].
      rewrite (IH HFs eys' rs' ls' eq_refl Ers Els).
      reflexivity.
  Qed.

  Lemma sdvcrt_embA :
    (forall g u, Spec.base_transform.tf_sk_img
                   (Spec.base_talg.talg_gen_eq_dec Att2d Skd)
                   (Spec.sd_counit.sdo_trans o) g = Some u ->
                 RT (t_sk g) = Spec.delta_inst.dl_ok u) ->
    forall y, sdvcrt_PA y.
  Proof.
    intro Himg.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros x. unfold sdvcrt_PA. intros ey a l He _ _.
      cbn [Spec.delta_inst.delta_embed] in He. discriminate He.
    - intros f args IH. unfold sdvcrt_PA. intros ey a l He Hm Ht.
      rewrite sdvcrt_emb_sym in He.
      destruct (sdvcrt_emb_list args) as [eys|w] eqn:Eys;
        cbn [Spec.delta_inst.dl_bind] in He; [|discriminate He].
      injection He as <-.
      rewrite sdvcrt_mt_sym in Hm.
      destruct (sdvcrt_mt_list eys) as [rs|e] eqn:Ers; [|discriminate Hm].
      injection Hm as <-.
      rewrite sdvcrt_tf_sym in Ht.
      destruct (sdvcrt_tf_list rs) as [ls|e] eqn:Els; [|discriminate Ht].
      injection Ht as <-.
      rewrite sdvcrt_rt_sym.
      rewrite (sdvcrt_embA_list args IH eys rs ls Eys Ers Els).
      reflexivity.
    - intros a0. destruct a0.
    - intros k0. destruct k0.
    - intros g0. destruct g0.
    - intros g. unfold sdvcrt_PA. intros ey a l He Hm Ht.
      cbn [Spec.delta_inst.delta_embed] in He. injection He as <-.
      cbn [Spec.base_translate.map_trans_term] in Hm. injection Hm as <-.
      cbn [Spec.base_transform.tf_apply] in Ht.
      destruct (Spec.base_transform.tf_sk_img
                  (Spec.base_talg.talg_gen_eq_dec Att2d Skd)
                  (Spec.sd_counit.sdo_trans o) g) as [u|] eqn:Eu;
        [|discriminate Ht].
      injection Ht as <-. exact (Himg g u Eu).
    - intros ob ty. unfold sdvcrt_PA. intros ey a l He Hm Ht.
      cbn [Spec.delta_inst.delta_embed] in He. injection He as <-.
      cbn [Spec.base_translate.map_trans_term] in Hm. injection Hm as <-.
      cbn [Spec.base_transform.tf_apply] in Ht. injection Ht as <-.
      reflexivity.
  Qed.

  (* ---- (R) readback: delta_reprT JT (trans_x b) is provably b ---- *)

  Lemma sdvcrt_nf_en (t : tm2) s x :
    KS [] t = Some s ->
    Spec.base_talg.talg_nf Fk2d Gend JT t = Some x ->
    exists e, s = inr e.
  Proof.
    destruct t as [x0|f args|a u|k0 u|g|s0|ob ty]; intros Hs Hx;
      cbn [Spec.base_talg.talg_nf] in Hx; try discriminate Hx.
    - cbn [Spec.base_decide_cong.kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e1 [e2 [-> ->]]].
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L; [|discriminate Hs] end.
      lazymatch type of Hs with context [if ?c then _ else _] =>
        destruct c; [|discriminate Hs] end.
      injection Hs as <-. exists e2. reflexivity.
    - cbn [Spec.base_decide_cong.kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e [-> ->]].
      injection Hs as <-. exists e. reflexivity.
  Qed.

  Definition sdvcrt_PR (b : tm2) : Prop :=
    forall s y w, KS [] b = Some s -> TX b = Spec.base_talg.ta_ok y ->
      RT y = Spec.delta_inst.dl_ok w -> PV [] b w.

  Lemma sdvcrt_R_list (args : list tm2) :
    Forall sdvcrt_PR args ->
    (forall a, In a args -> exists s', KS [] a = Some s') ->
    forall ys ws, sdvcrt_tx_list args = Spec.base_talg.ta_ok ys ->
      sdvcrt_rt_list ys = Spec.delta_inst.dl_ok ws -> PA [] args ws.
  Proof.
    induction args as [|a args IH]; intros HF Hsa ys ws Hx Hr.
    - cbn in Hx. injection Hx as <-. cbn in Hr. injection Hr as <-.
      apply Spec.base_decide_sound.pa_nil.
    - cbn [sdvcrt_tx_list] in Hx.
      destruct (TX a) as [ya|wh] eqn:Ea; [|discriminate Hx].
      destruct (sdvcrt_tx_list args) as [ys'|wh] eqn:Eys; [|discriminate Hx].
      injection Hx as <-.
      cbn [sdvcrt_rt_list] in Hr.
      destruct (RT ya) as [wa|wh] eqn:Ewa;
        cbn [Spec.delta_inst.dl_bind] in Hr; [|discriminate Hr].
      destruct (sdvcrt_rt_list ys') as [ws'|wh] eqn:Ews;
        cbn [Spec.delta_inst.dl_bind] in Hr; [|discriminate Hr].
      injection Hr as <-.
      destruct (Hsa a (or_introl eq_refl)) as [sa Hsa'].
      apply Spec.base_decide_sound.pa_cons.
      + exact (Forall_inv HF sa ya wa Hsa' Ea Ewa).
      + exact (IH (Forall_inv_tail HF) (fun a' H => Hsa a' (or_intror H))
                 ys' ws' eq_refl Ews).
  Qed.

  Lemma sdvcrt_R :
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fk2d Att2d Gend Skd
      Objd En2d JP JT ->
    forall b, sdvcrt_PR b.
  Proof.
    intros Hpres.
    destruct Hpres as [Hnd [_ [Hall _]]].
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - intros x. unfold sdvcrt_PR. intros s y w Hs _ _.
      cbn in Hs. discriminate Hs.
    - intros f args IHs. unfold sdvcrt_PR. intros s y w Hs Hx Hr.
      rewrite sdvcrt_tx_sym in Hx.
      destruct (sdvcrt_tx_list args) as [ys|wh] eqn:Eys; [|discriminate Hx].
      injection Hx as <-.
      rewrite sdvcrt_rt_sym in Hr.
      destruct (sdvcrt_rt_list ys) as [ws|wh] eqn:Ews;
        cbn [Spec.delta_inst.dl_bind] in Hr; [|discriminate Hr].
      injection Hr as <-.
      assert (Hsa : forall a, In a args -> exists s', KS [] a = Some s').
      { intros a Ha.
        exact (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ (t_sym f args) s Hs a Ha). }
      pose proof (sdvcrt_R_list args IHs Hsa ys ws Eys Ews) as Hps.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_sym f args) (t_sym f ws) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + exact Hps.
    - intros a arg _. unfold sdvcrt_PR. intros s y w Hs Hx Hr.
      cbn [Spec.base_talg.trans_x] in Hx.
      destruct (Spec.base_talg.talg_nf Fk2d Gend JT arg) as [x|] eqn:Ex;
        [|discriminate Hx].
      injection Hx as <-.
      cbn [Spec.delta_inst.delta_reprT] in Hr.
      destruct (Spec.base_saturate.sat_repr JT x) as [r|] eqn:Er;
        cbn in Hr; [|discriminate Hr].
      injection Hr as <-.
      destruct (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ Hs arg (or_introl eq_refl)) as [s' Hs'].
      destruct (sdvcrt_nf_en arg s' x Hs' Ex) as [e ->].
      destruct (Hall e arg Hs') as [x' [r' [Hx' [Hrow Hp]]]].
      rewrite Proofs.sd_base.sdb_talg_nf_sat_nf in Ex.
      rewrite Ex in Hx'. injection Hx' as <-.
      pose proof (Proofs.sd_base.sdb_sat_repr_row JT x e r' Hnd Hrow) as Er'.
      rewrite Er in Er'. injection Er' as <-.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_att a arg) (t_att a r) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + cbn [term_args].
        apply Spec.base_decide_sound.pa_cons;
          [exact Hp|apply Spec.base_decide_sound.pa_nil].
    - intros k0 arg _. unfold sdvcrt_PR. intros s y w Hs Hx Hr.
      cbn [Spec.base_talg.trans_x] in Hx. discriminate Hx.
    - intros g. unfold sdvcrt_PR. intros s y w Hs Hx Hr.
      cbn [Spec.base_talg.trans_x] in Hx. discriminate Hx.
    - intros s0. unfold sdvcrt_PR. intros s y w Hs Hx Hr.
      cbn [Spec.base_talg.trans_x] in Hx. injection Hx as <-.
      cbn [Spec.delta_inst.delta_reprT] in Hr. injection Hr as <-.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
    - intros ob ty. unfold sdvcrt_PR. intros s y w Hs Hx Hr.
      cbn [Spec.base_talg.trans_x] in Hx. injection Hx as <-.
      cbn [Spec.delta_inst.delta_reprT] in Hr. injection Hr as <-.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
  Qed.

  (* ---- (E) the equations of the type algebra come from provable ones ---- *)

  Context {Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Local Abbreviation COBJ := (Proofs.map_trans_respects_tables.col_objs
                                (Spec.base_collage.inst_collage JP)).
  Local Abbreviation OSW := (Proofs.check_sort_to_sort_of.csso_osw).

  Lemma sdvcrt_tbl :
    Proofs.check_sort_to_sort_of.csso_tbl_ok Tyd Symd Fk2d Att2d Gend Skd Objd
      (Spec.base_collage.kb_syms_of (Spec.base_collage.inst_collage JP))
      (Spec.base_instance_check.ic_decls java_tys JP) COBJ.
  Proof.
    destruct (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Tyd Symd Fk2d
                Att2d Gend Skd Objd JP []) as (H1 & H2 & H3 & H4 & H5 & _).
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 _))))).
    intros ob ty Hin.
    exact (Proofs.map_trans_respects_tables.lk_obj_in
             (Spec.base_collage.inst_collage JP) ob ty Hin).
  Qed.

  Lemma sdvcrt_ts_sort : forall (u : Spec.base_typeside.ts_term V Ty Sym Obj) ty,
    has_sort obj_test (Spec.base_typeside_check.ts_decls java_tys
       (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (inst_sch JP)))) [] [] u
       (s_ty ty) ->
    incl (term_objs u) COBJ ->
    KS [] (col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := Gen) (Sk := Sk) u)
    = Some (inl ty).
  Proof.
    destruct sdvcrt_tbl as (Hsym & _ & _ & _ & _ & Hobj).
    intros u.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set Empty_set Obj
      (fun u => forall ty,
        has_sort obj_test (Spec.base_typeside_check.ts_decls java_tys
          (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (inst_sch JP)))) [] [] u
          (s_ty ty) ->
        incl (term_objs u) COBJ ->
        KS [] (col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := Gen) (Sk := Sk) u)
        = Some (inl ty)) _ _ _ _ _ _ _ u); clear u.
    - intros y ty H _. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH ty H Hi.
      destruct (Proofs.map_trans_respects_core.hs_sym_inv _ _ _ _ _ _ _ H)
        as [dom [cod [Ec [H1 H2]]]].
      injection Ec as <-.
      cbn [col_ts_lift].
      apply (Proofs.map_trans_respects_tables.ksort_sym_intro _ _ _ _ (map inl dom)).
      + exact (Hsym f dom ty H1).
      + cbn [term_objs] in Hi. clear H1 H. revert IH Hi.
        induction H2 as [|a d0 l0 dl Had _ IH']; intros IH Hi; cbn [map]; constructor.
        * inversion IH as [|? ? Ha _]; subst. apply (Ha _ Had).
          intros p Hp. apply Hi. apply in_flat_map. exists a.
          split; [left; reflexivity|exact Hp].
        * apply IH'; [inversion IH; assumption|].
          intros p Hp. apply Hi. apply in_flat_map in Hp.
          destruct Hp as [b [Hb Hpb]]. apply in_flat_map. exists b.
          split; [right; exact Hb|exact Hpb].
    - intros a0. destruct a0.
    - intros k0. destruct k0.
    - intros g0. destruct g0.
    - intros k0. destruct k0.
    - intros ob ty0 ty H Hi.
      apply Proofs.map_trans_respects_core.hs_obj_inv in H.
      injection H as H. subst ty0.
      cbn [col_ts_lift]. apply Proofs.map_trans_respects_tables.ksort_obj_intro.
      apply Hobj. apply Hi. left. reflexivity.
  Qed.

  Lemma sdvcrt_sch_sort (w : V) (en : En2) :
    forall (t : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) srt,
    has_sort obj_test (Spec.base_schema_check.sch_decls java_tys (inst_sch JP))
      [] [(w, en)] t srt ->
    incl (term_objs t) COBJ ->
    KS [(w, inr en)] (col_sch_lift (Gen := Gen) (Sk := Sk) t) = Some (OSW srt).
  Proof.
    destruct sdvcrt_tbl as (Hsym & Hatt & Hfk & _ & _ & Hobj).
    intros t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2
      Empty_set Empty_set Obj
      (fun t => forall srt,
        has_sort obj_test (Spec.base_schema_check.sch_decls java_tys (inst_sch JP))
          [] [(w, en)] t srt ->
        incl (term_objs t) COBJ ->
        KS [(w, inr en)] (col_sch_lift (Gen := Gen) (Sk := Sk) t) = Some (OSW srt))
      _ _ _ _ _ _ _ t); clear t.
    - intros y srt H _. apply Proofs.map_trans_respects_core.hs_var1 in H.
      destruct H as [-> ->]. cbn.
      destruct (Vd w w) as [_|C0]; [reflexivity|exfalso; apply C0; reflexivity].
    - intros f args IH srt H Hi.
      destruct (Proofs.map_trans_respects_core.hs_sym_inv _ _ _ _ _ _ _ H)
        as [dom [cod [-> [H1 H2]]]].
      cbn [col_sch_lift].
      apply (Proofs.map_trans_respects_tables.ksort_sym_intro _ _ _ _ (map inl dom)).
      + exact (Hsym f dom cod H1).
      + cbn [term_objs] in Hi. clear H1 H. revert IH Hi.
        induction H2 as [|a d0 l0 dl Had _ IH']; intros IH Hi; cbn [map]; constructor.
        * inversion IH as [|? ? Ha _]; subst. apply (Ha _ Had).
          intros p Hp. apply Hi. apply in_flat_map. exists a.
          split; [left; reflexivity|exact Hp].
        * apply IH'; [inversion IH; assumption|].
          intros p Hp. apply Hi. apply in_flat_map in Hp.
          destruct Hp as [b [Hb Hpb]]. apply in_flat_map. exists b.
          split; [right; exact Hb|exact Hpb].
    - intros a arg IH srt H Hi.
      destruct (Proofs.map_trans_respects_core.hs_att_inv _ _ _ _ _ _ _ H)
        as [en' [ty [-> [H1 H2]]]].
      cbn [col_sch_lift].
      apply (Proofs.map_trans_respects_tables.ksort_att_intro _ _ _ _ (inr en')).
      + exact (Hatt a en' ty H1).
      + exact (IH _ H2 Hi).
    - intros k arg IH srt H Hi.
      destruct (Proofs.map_trans_respects_core.hs_fk_inv _ _ _ _ _ _ _ H)
        as [e1 [e2 [-> [H1 H2]]]].
      cbn [col_sch_lift].
      apply (Proofs.map_trans_respects_tables.ksort_fk_intro _ _ _ _ (inr e1)).
      + exact (Hfk k e1 e2 H1).
      + exact (IH _ H2 Hi).
    - intros g0. destruct g0.
    - intros k0. destruct k0.
    - intros ob ty srt H Hi.
      apply Proofs.map_trans_respects_core.hs_obj_inv in H. subst srt.
      cbn [col_sch_lift]. apply Proofs.map_trans_respects_tables.ksort_obj_intro.
      apply Hobj. apply Hi. left. reflexivity.
  Qed.

  Lemma sdvcrt_objs_in (ce : col_eq V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
    In ce (col_eqs (inst_collage JP)) ->
    incl (term_objs (ceq_lhs ce)) COBJ /\ incl (term_objs (ceq_rhs ce)) COBJ.
  Proof.
    intro H. unfold Proofs.map_trans_respects_tables.col_objs.
    split; intros p Hp; apply in_flat_map; exists ce; split; try exact H;
      apply in_or_app; [left|right]; exact Hp.
  Qed.

  Lemma sdvcrt_ax_in (ce : col_eq V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
    In ce (col_eqs (inst_collage JP)) ->
    In (ceq_ctx ce, ceq_lhs ce, ceq_rhs ce) (Spec.base_decide_free.kb_eqs TH).
  Proof.
    intro H. apply in_map_iff. exists ce. split; [reflexivity|exact H].
  Qed.

  Lemma sdvcrt_sch_col_in (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj) :
    In e (Spec.base_schema.sch_eqs (inst_sch JP)) ->
    In (sch_eq_to_col e) (col_eqs (inst_collage JP)).
  Proof.
    intro He. cbn [inst_collage col_eqs sch_collage].
    apply in_or_app. left. apply in_or_app. left. apply in_map. exact He.
  Qed.

  Lemma sdvcrt_E :
    Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch JP) ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fk2d Att2d Gend Skd
      Objd En2d JP JT ->
    forall JA, Spec.base_talg.talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd
      (inst_sch JP) (inst_collage JP) JT = Spec.base_talg.ta_ok JA ->
    forall a0 b0, In (a0, b0) (Spec.base_talg.talg_eqs JA) ->
    exists lhs rhs, PV [] lhs rhs /\ TX lhs = Spec.base_talg.ta_ok a0
                    /\ TX rhs = Spec.base_talg.ta_ok b0.
  Proof.
    intros Hwfd Hiwf Hsat JA HJA a0 b0 Hin.
    pose proof HJA as H. unfold Spec.base_talg.talg_of in H.
    destruct (Spec.base_talg.talg_col_eqs _ _ _ _ _ _ _ _ JT
                (col_eqs (inst_collage JP))) as [e1|w] eqn:E1; [|discriminate].
    destruct (Spec.base_talg.talg_sch_eqs _ _ _ _ _ _ _ _ _ JT
                (Spec.base_schema.sch_eqs (inst_sch JP))) as [e2|w] eqn:E2;
      [|discriminate].
    injection H as H. rewrite <- H in Hin. cbn [Spec.base_talg.talg_eqs] in Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    - destruct (Proofs.delta_pres_obs_eqs.dpo_col_eqs_in _ _ _ _ _ _ _ _ JT _ _ _ E1 Hin)
        as (ce & k' & Hce & Hctx & Ek & Hp).
      destruct (Proofs.delta_pres_obs_eqs.dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp)
        as (l' & r' & El & Er & Epq).
      injection Epq as <- <-.
      exists (ceq_lhs ce), (ceq_rhs ce). split; [|split; assumption].
      pose proof (sdvcrt_ax_in ce Hce) as Hax. rewrite Hctx in Hax.
      destruct (sdvcrt_objs_in ce Hce) as [Ol Or].
      cut (exists s, KS [] (ceq_lhs ce) = Some s /\ KS [] (ceq_rhs ce) = Some s).
      { intros [s [S1 S2]].
        apply Spec.base_decide_sound.pv_ax with (s := s);
          [exact Hax|intros y s0 []|exact S1|exact S2]. }
      cbn [inst_collage col_eqs sch_collage] in Hce.
      apply in_app_or in Hce. destruct Hce as [Hce|Hce].
      + apply in_app_or in Hce. destruct Hce as [Hce|Hce].
        * apply in_map_iff in Hce. destruct Hce as (e & <- & _). discriminate Hctx.
        * apply in_map_iff in Hce. destruct Hce as (e & <- & He).
          cbn [ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs] in Hctx, Ol, Or |- *.
          unfold ts_ctx_to_col in Hctx. apply map_eq_nil in Hctx.
          destruct Hwfd as [[_ Htsw] _].
          destruct (Htsw e He) as (_ & _ & ty & Hl & Hr). rewrite Hctx in Hl, Hr.
          exists (inl ty). split.
          -- apply sdvcrt_ts_sort; [exact Hl|].
             intros p0 Hp0. apply Ol.
             rewrite Proofs.sort_with_check_agree.swc_ts_lift_objs. exact Hp0.
          -- apply sdvcrt_ts_sort; [exact Hr|].
             intros p0 Hp0. apply Or.
             rewrite Proofs.sort_with_check_agree.swc_ts_lift_objs. exact Hp0.
      + apply in_map_iff in Hce. destruct Hce as (e & <- & He).
        cbn [inst_eq_to_col ceq_lhs ceq_rhs] in Ol, Or |- *.
        destruct Hiwf as (_ & _ & _ & _ & Hie).
        destruct (Hie e He) as (s & Hl & Hr).
        unfold Spec.base_instance_check.ic_has_sort in Hl, Hr.
        exists (OSW s). split.
        * exact (Proofs.check_sort_to_sort_of.csso_complete obj_test Vd Tyd En2d Symd
                   Fk2d Att2d Gend Skd Objd _ _ _ sdvcrt_tbl _ s Hl Ol).
        * exact (Proofs.check_sort_to_sort_of.csso_complete obj_test Vd Tyd En2d Symd
                   Fk2d Att2d Gend Skd Objd _ _ _ sdvcrt_tbl _ s Hr Or).
    - destruct (proj1 (Proofs.delta_pres_obs_eqs.dpo_sch_eqs_in _ _ _ _ _ _ _ _ _ JT _ _ E2)
                  _ Hin) as (e & x & q & k' & He & Hn & Hx & Hq & Ek & Hp).
      destruct (Proofs.delta_pres_obs_eqs.dpo_teq_in _ _ _ _ _ _ _ _ _ _ _ _ _ Ek Hp)
        as (l' & r' & El & Er & Epq).
      injection Epq as <- <-.
      exists (subst1 Vd (sch_eq_var e) q
                (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_lhs e))),
             (subst1 Vd (sch_eq_var e) q
                (col_sch_lift (Gen := Gen) (Sk := Sk) (sch_eq_rhs e))).
      split; [|split; assumption].
      destruct Hwfd as (_ & _ & _ & _ & _ & Heqs).
      destruct (Heqs e He) as (Hen & srt & Hl & Hr).
      unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
        Spec.base_schema_check.eq_ctxe in Hl, Hr.
      destruct Hsat as (Hnd & Hrrow & _).
      destruct (proj1 (Proofs.sigma_pointwise.pw_sat_en_in En2d JT (sch_eq_en e) x) Hx)
        as (t0 & Hrow).
      pose proof (Proofs.sigma_pointwise.pw_repr_of_row JT x (sch_eq_en e) t0 Hnd Hrow)
        as Hq'.
      rewrite Hq in Hq'. injection Hq' as <-.
      pose proof (Hrrow _ _ _ Hrow) as Hrep.
      pose proof (sdvcrt_sch_col_in e He) as Hce.
      destruct (sdvcrt_objs_in _ Hce) as [Ol Or].
      cbn [sch_eq_to_col ceq_lhs ceq_rhs] in Ol, Or.
      rewrite Proofs.sort_with_check_agree.swc_sch_lift_objs in Ol, Or.
      rewrite <- !(Proofs.sigma_talg_presents_repr_ffwd2.subst1_tm Vd).
      apply Spec.base_decide_sound.pv_subst
        with (theta := [(sch_eq_var e, inr (sch_eq_en e))]).
      + apply Spec.base_decide_sound.pv_ax with (s := OSW srt).
        * exact (sdvcrt_ax_in _ Hce).
        * intros y s0 [E|[]]. injection E as <- <-.
          exact (in_or_app _ _ _ (or_intror (in_map inr _ _ Hen))).
        * exact (sdvcrt_sch_sort _ _ _ _ Hl Ol).
        * exact (sdvcrt_sch_sort _ _ _ _ Hr Or).
      + intros y s0 [].
      + intros y s0 Hy. unfold Spec.base_decide_sound.sort_of in Hy |- *.
        cbn in Hy. cbn beta.
        destruct (Vd y (sch_eq_var e)) as [->|n]; [|discriminate Hy].
        injection Hy as <-. exact Hrep.
  Qed.

End Talg.

(* ---- the step ---- *)

Lemma sdvcr_step_talg_proof : Proofs.sd_valid_cresp_iface.sdvcr_step_talg.
Proof.
  unfold Proofs.sd_valid_cresp_iface.sdvcr_step_talg.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dvJ dJ fuelJ dv d fuel M JP o
    HM _ HsJ Hiwf HdJ _ _ JT JA HJT HJA Hk _ a0 b0 ea eb Hab Ea Eb a b l rr
    Ha Hb Hl Hrr.
  pose proof (Proofs.sd_valid_counit_shape.sdvcc_guard_sat_run JP HJT) as HS0.
  pose proof (Proofs.sd_nat_gap_counit_ty.sdng8_presents_of_saturate
                Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d dJ fuelJ JP JT HdJ HS0)
    as Hsat0.
  destruct HM as (_ & HWd & _ & _).
  rewrite <- HsJ in HWd.
  pose proof (sdvcrt_embA Vd En1d Fk1d Att1d Att2d Skd M JT o) as HPA.
  match type of HPA with ?H -> _ => assert (Himg : H) end.
  { intros g u Hg. unfold Spec.base_transform.tf_sk_img in Hg.
    apply sdvcrt_assoc_in in Hg.
    destruct (Proofs.sd_counit.sd_counit_inv Hk) as (_ & _ & _ & HFk & _).
    destruct (Proofs.sd_counit.F2_in_r _ _ _ _ _ HFk (g, u) Hg) as [p [_ [Hf Hr]]].
    cbn [fst snd] in Hf, Hr. rewrite <- Hf in Hr. exact Hr. }
  specialize (HPA Himg).
  pose proof (HPA a0 ea a l Ea Ha Hl) as Rl.
  pose proof (HPA b0 eb b rr Eb Hb Hrr) as Rr.
  destruct (sdvcrt_E Vd Tyd Symd En2d Fk2d Att2d Gend Skd Objd JP JT java_tys obj_test
              HWd Hiwf Hsat0 JA HJA a0 b0 Hab) as (lhs & rhs & Hpv & Tl & Tr).
  destruct (Proofs.base_decide_sound.pv_sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage JP))
              [] lhs rhs Hpv) as (s & Sl & Sr).
  pose proof (sdvcrt_R (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) Vd Tyd Symd En2d Fk2d Att2d Gend Skd Objd JP JT Hsat0) as HRb.
  pose proof (HRb lhs s a0 l Sl Tl Rl) as P1.
  pose proof (HRb rhs s b0 rr Sr Tr Rr) as P2.
  apply (Proofs.sd_nat_lits_bridge.sdnl_eq_with_of_plain java_tys obj_test
           Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d JP l rr).
  unfold Spec.base_saturate_correct.pres_provable.
  apply Spec.base_decide_sound.pv_trans with (t' := lhs);
    [apply Spec.base_decide_sound.pv_symm; exact P1|].
  apply Spec.base_decide_sound.pv_trans with (t' := rhs); [exact Hpv|exact P2].
Qed.

Print Assumptions sdvcr_step_talg_proof.
