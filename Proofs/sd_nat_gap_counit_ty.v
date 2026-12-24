(* Gap (G8) of sd-natural: the counit on a term of a type.
   Proof of Proofs.sd_gaps.sdg_counit_ty.

   Plan: induction on the term b of J. intoY keeps variables, external
   values and function symbols, sends a labelled null s to the
   generator inl s and an attribute a(arg) to the generator inr (x, a)
   with x the row of arg; the counit sends inl s back to s and
   inr (x, a) to a(repr x), and repr x is provably equal to arg
   (sat_presents). So the result is b with some arguments of
   attributes replaced by provably equal row representatives. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sigma_pres Spec.sigma_trans
  Spec.base_translate Spec.sd_counit.
From CqlCoq Require Spec.base_saturate_correct Spec.base_decide_sound
  Spec.base_decide_cong Spec.sd_natural Spec.delta_trans.
From CqlCoq Require Proofs.base_talg Proofs.sigma_tables Proofs.sigma_pres
  Proofs.delta_functor Proofs.sd_counit Proofs.sd_base
  Proofs.base_decide_sound Proofs.base_saturate_correct Proofs.sd_gaps.

Set Warnings "-register-all".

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

(* Term induction with a Forall hypothesis for function symbols (copy
   of prov_eq_transform_cong's term_ind'). *)
Fixpoint sdng8_term_ind {V Ty Sym Fk Att Gen Sk Obj : Type}
    (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop)
    (Hvar : forall x, P (t_var x))
    (Hsym : forall f args, Forall P args -> P (t_sym f args))
    (Hatt : forall a u, P u -> P (t_att a u))
    (Hfk : forall k u, P u -> P (t_fk k u))
    (Hgen : forall g, P (t_gen g))
    (Hsk : forall s, P (t_sk s))
    (Hobj : forall o ty, P (t_obj o ty))
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : P t :=
  match t with
  | t_var x => Hvar x
  | t_sym f args =>
      Hsym f args
        ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) {struct l}
            : Forall P l :=
          match l with
          | [] => Forall_nil P
          | u :: l' => Forall_cons u (sdng8_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u) (go l')
          end) args)
  | t_att a u => Hatt a u (sdng8_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u)
  | t_fk k u => Hfk k u (sdng8_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u)
  | t_gen g => Hgen g
  | t_sk s => Hsk s
  | t_obj o ty => Hobj o ty
  end.

(* Saturated tables present their instance (copy of sd_natural's
   sdn_presents_of_saturate). *)
Lemma sdng8_presents_of_saturate {V Ty En Sym Fk Att Gen Sk Obj : Type}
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
  (fuel : nat) (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.sd_natural.sdn_decider_right Vd Tyd Symd Fkd Attd Gend Skd Objd End d ->
  Spec.base_saturate.saturate_inst End Fkd Gend d fuel I
    = Spec.base_saturate.run_ok T ->
  Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd
    End I T.
Proof.
  intros Hd H. pose proof H as H0.
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in H.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch I)
              (Spec.base_collage.inst_collage I)) as [Z|w] eqn:EZ;
    [|discriminate].
  destruct (d fuel Z) as [q|why] eqn:Eq; [|discriminate].
  exact (Proofs.base_saturate_correct.saturate_correct_proof
           V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
           d fuel I Z q T EZ Eq (Hd fuel Z q Eq) H0).
Qed.

Section sdng8_Core.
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
                                 (Spec.base_collage.inst_collage JP)) []).
  Local Abbreviation PP := (Spec.base_saturate_correct.pres_provable V_eq_dec
                              Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                              Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec JP).
  Local Abbreviation TH := (Spec.base_saturate_correct.col_theory
                              (Spec.base_collage.inst_collage JP)).

  (* List versions of the inner fixpoints. *)
  Fixpoint sdng8_iy_list (ts : list tm2)
      : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
          (list ttm) :=
    match ts with
    | [] => Spec.delta_inst.dl_ok []
    | u :: us =>
        Spec.delta_inst.dl_bind (IY u) (fun u' =>
          Spec.delta_inst.dl_bind (sdng8_iy_list us) (fun us' =>
            Spec.delta_inst.dl_ok (u' :: us')))
    end.

  Fixpoint sdng8_mt_list (l : list tmD)
      : sum (list tmD2) (Spec.base_translate.trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match MT x with
        | Spec.base_translate.tr_err e => inr e
        | Spec.base_translate.tr_ok r =>
            match sdng8_mt_list l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Fixpoint sdng8_tf_list (xs : list tmD2)
      : sum (list tm2) (Spec.base_transform.tf_missing
                          (Spec.delta_inst.delta_row En1)
                          (Spec.base_talg.talg_gen Sk Att2)) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match TF x with
        | inr e => inr e
        | inl y =>
            match sdng8_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Lemma sdng8_iy_sym f (args : list tm2) :
    IY (t_sym f args) =
    Spec.delta_inst.dl_bind (sdng8_iy_list args)
      (fun a => Spec.delta_inst.dl_ok (t_sym f a)).
  Proof.
    cbn [Spec.delta_inst.delta_intoY].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdng8_dc_sym f (args : list ttm) :
    DC (t_sym f args) = t_sym f (map DC args).
  Proof.
    cbn [Spec.delta_trans.dt_convert].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdng8_mt_sym f (args : list tmD) rs :
    sdng8_mt_list args = inl rs ->
    MT (t_sym f args) = Spec.base_translate.tr_ok (t_sym f rs).
  Proof.
    intro Hr. cbn [Spec.base_translate.map_trans_term].
    lazymatch goal with |- context [match ?X with _ => _ end] =>
      replace X with (sdng8_mt_list args); [rewrite Hr; reflexivity|] end.
    clear Hr. first [reflexivity
          | induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdng8_tf_sym f (us : list tmD2) ws :
    sdng8_tf_list us = inl ws ->
    TF (t_sym f us) = inl (t_sym f ws).
  Proof.
    intro Hr. cbn [Spec.base_transform.tf_apply].
    lazymatch goal with |- context [match ?X with _ => _ end] =>
      replace X with (sdng8_tf_list us); [rewrite Hr; reflexivity|] end.
    clear Hr. first [reflexivity
          | induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  (* A term the tables read as a row has an entity sort. *)
  Lemma sdng8_nf_en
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

  Definition sdng8_P (b : tm2) : Prop :=
    forall s v, KS b = Some s -> IY b = Spec.delta_inst.dl_ok v ->
    exists u w, MT (DC v) = Spec.base_translate.tr_ok u /\ TF u = inl w /\
      PP b w.

  Lemma sdng8_list (args : list tm2) : forall vs,
    Forall sdng8_P args ->
    (forall a, In a args -> exists s', KS a = Some s') ->
    sdng8_iy_list args = Spec.delta_inst.dl_ok vs ->
    exists us ws, sdng8_mt_list (map DC vs) = inl us /\
      sdng8_tf_list us = inl ws /\
      Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        TH [] args ws.
  Proof.
    induction args as [|a args IH]; intros vs HF Hsa Hl.
    - cbn in Hl. injection Hl as <-. exists [], [].
      split; [reflexivity|]. split; [reflexivity|].
      apply Spec.base_decide_sound.pa_nil.
    - cbn [sdng8_iy_list] in Hl.
      destruct (IY a) as [va|wa] eqn:Ea;
        cbn [Spec.delta_inst.dl_bind] in Hl; [|discriminate Hl].
      destruct (sdng8_iy_list args) as [vs'|wa] eqn:Eas;
        cbn [Spec.delta_inst.dl_bind] in Hl; [|discriminate Hl].
      injection Hl as <-.
      pose proof (Forall_inv HF) as Pa. pose proof (Forall_inv_tail HF) as HFs.
      destruct (Hsa a (or_introl eq_refl)) as [sa Hsa'].
      destruct (Pa sa va Hsa' Ea) as [ua [wa' [Hua [Hwa Hpa]]]].
      destruct (IH vs' HFs (fun a' H => Hsa a' (or_intror H)) eq_refl)
        as [us [ws [Hus [Hws Hps]]]].
      exists (ua :: us), (wa' :: ws).
      split; [cbn [map sdng8_mt_list]; rewrite Hua, Hus; reflexivity|].
      split; [cbn [sdng8_tf_list]; rewrite Hwa, Hws; reflexivity|].
      apply Spec.base_decide_sound.pa_cons; [exact Hpa|exact Hps].
  Qed.

  Lemma sdng8_core :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec JP JT ->
    (forall y ty, In (y, ty) (Spec.base_talg.talg_sks JA) ->
       exists t,
         Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen Sk Obj JT (t_sk y) = Spec.delta_inst.dl_ok t /\
         Spec.base_transform.tf_sk_img
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
           (Spec.sd_counit.sdo_trans k) y = Some t) ->
    forall b, sdng8_P b.
  Proof.
    intros Hpres Himg.
    destruct Hpres as [Hnd [_ [Hall _]]].
    apply sdng8_term_ind.
    - (* variable: no sort in the empty context *)
      intros x. unfold sdng8_P. intros s v Hs Hv.
      cbn in Hs. discriminate Hs.
    - (* function symbol *)
      intros f args IHs. unfold sdng8_P. intros s v Hs Hv.
      rewrite sdng8_iy_sym in Hv.
      destruct (sdng8_iy_list args) as [vs|wh] eqn:Evs;
        cbn [Spec.delta_inst.dl_bind] in Hv; [|discriminate Hv].
      injection Hv as <-.
      assert (Hsa : forall a, In a args -> exists s', KS a = Some s').
      { intros a Ha.
        exact (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ (t_sym f args) s Hs a Ha). }
      destruct (sdng8_list args vs IHs Hsa Evs) as [us [ws [Hus [Hws Hps]]]].
      exists (t_sym f us), (t_sym f ws).
      split; [rewrite sdng8_dc_sym; exact (sdng8_mt_sym f _ us Hus)|].
      split; [exact (sdng8_tf_sym f us ws Hws)|].
      unfold Spec.base_saturate_correct.pres_provable.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_sym f args) (t_sym f ws) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + exact Hps.
    - (* attribute *)
      intros a arg _. unfold sdng8_P. intros s v Hs Hv.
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
      destruct (sdng8_nf_en _ arg s' x Hs' Ex) as [e ->].
      destruct (Hall e arg Hs') as [x' [r' [Hx' [Hrow Hp]]]].
      rewrite Proofs.sd_base.sdb_talg_nf_sat_nf in Ex.
      rewrite Ex in Hx'. injection Hx' as <-.
      pose proof (Proofs.sd_base.sdb_sat_repr_row JT x e r' Hnd Hrow) as Er'.
      rewrite Er in Er'. injection Er' as <-.
      unfold Spec.base_saturate_correct.pres_provable.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_att a arg) (t_att a r) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + cbn [term_args].
        apply Spec.base_decide_sound.pa_cons;
          [exact Hp|apply Spec.base_decide_sound.pa_nil].
    - (* foreign key: intoY stops *)
      intros k0 arg _. unfold sdng8_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv. discriminate Hv.
    - (* generator: intoY stops *)
      intros g. unfold sdng8_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv. discriminate Hv.
    - (* labelled null *)
      intros s0. unfold sdng8_P. intros s v Hs Hv.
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
      unfold Spec.base_saturate_correct.pres_provable.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
    - (* external value *)
      intros o ty0. unfold sdng8_P. intros s v Hs Hv.
      cbn [Spec.delta_inst.delta_intoY] in Hv. injection Hv as <-.
      exists (t_obj o ty0), (t_obj o ty0).
      split; [reflexivity|]. split; [reflexivity|].
      unfold Spec.base_saturate_correct.pres_provable.
      eapply Spec.base_decide_sound.pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
  Qed.

End sdng8_Core.

Lemma sdg_counit_ty_proof : Proofs.sd_gaps.sdg_counit_ty.
Proof.
  unfold Proofs.sd_gaps.sdg_counit_ty.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dJ fuelJ dv d fuel M JP JT JA k b ty v
    _ _ HdJ HJT HJA Hk Hsort Hv.
  pose proof (sdng8_presents_of_saturate V_eq_dec Ty_eq_dec Sym_eq_dec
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
  pose proof (sdng8_core V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec M JP JT JA k Hpres Himg b) as Hc.
  unfold sdng8_P in Hc.
  destruct (Hc (inl ty) v Hsort Hv) as [u [w [H1 [H2 H3]]]].
  exists u, w. split; [exact H1|]. split; [exact H2|].
  unfold Spec.base_saturate_correct.pres_provable in *.
  apply Spec.base_decide_sound.pv_symm. exact H3.
Qed.
