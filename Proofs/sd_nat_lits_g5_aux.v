(* sd-natural, gap G5 (weak form): helpers for
   Proofs/sd_nat_lits_g5.v (sdnl_gap_unit_ty_w_proof).

   Part A (Section G5A): the type-sorted induction.  A term t of I whose
   sort, read with the values LI declared, is a type ty goes through the
   unit (tf_apply), the mapping (map_trans_term) and delta_intoY; its
   image w and the converted value are provably equal in K (the delta
   presentation) with any list L declared that holds the accepted values
   of both sides.  The attribute case is a hypothesis of the section
   (Hatt), discharged in Part B.

   Part B (Section G5B): the attribute case, from the entity gap G4'
   (Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof) and the row data of
   the delta presentation. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural
  Spec.pi_inst Spec.pi_universal Spec.sigma_types_iff Spec.declare_monotone.
From CqlCoq Require Import Proofs.prov_eq_transform_cong
  Proofs.map_trans_respects_tables.
From CqlCoq Require Spec.delta_trans Spec.sd_natural_lits
  Proofs.declare_monotone Proofs.sd_univ_lits_entity
  Proofs.sigma_pointwise_types_lpa Proofs.lit_bridge_b2
  Proofs.base_decide_sound Proofs.check_sort_to_sort_of
  Proofs.sd_univ_gap_sdus_att Proofs.sd_valid_deqs_att Proofs.delta_null_types
  Proofs.sd_unit Proofs.delta_inst_valid Proofs.base_talg Proofs.sd_nat_lits_gaps
  Proofs.sigma_sat_presents Proofs.sigma_tables Proofs.sigma_pres
  Proofs.sigma_pw_trans_sort Proofs.base_term_type Proofs.sd_base
  Proofs.base_saturate_roundtrip Spec.map_respects_lits.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma g5_srt_inr {Ty En : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}) en s :
  srt_eqb Tyd End (inr en) s = true -> s = inr en.
Proof.
  destruct s as [a|e]; cbn; [discriminate|].
  destruct (End en e) as [->|_]; [reflexivity|discriminate].
Qed.

Lemma g5_srt_inl {Ty En : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}) ty s :
  srt_eqb Tyd End (inl ty) s = true -> s = inl ty.
Proof.
  destruct s as [a|e]; cbn; [|discriminate].
  destruct (Tyd ty a) as [->|_]; [reflexivity|discriminate].
Qed.

Lemma g5_srt_refl {Ty En : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y}) s :
  srt_eqb Tyd End s s = true.
Proof.
  destruct s as [a|e]; cbn; [destruct (Tyd a a)|destruct (End e e)];
    first [reflexivity | contradiction].
Qed.

Section G5A.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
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
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> obj_verdict.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable K : inst_pres V Ty En1 Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj.
Variable T : transform V Ty En1 Sym Fk1 Att1 Gen Sk (delta_row En1)
               (talg_gen Sk Att2) Obj.
Variable JA : talg V Ty Sym Sk Att2 Obj.
Variable J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
Variable LI : list (Obj * Ty).

Local Abbreviation rowd := (delta_row_eq_dec En1d).
Local Abbreviation ygd := (talg_gen_eq_dec Att2d Skd).
Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation tmM := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation tmK := (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Sk Att2) Obj).
Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation TF := (tf_apply Gend Skd T).
Local Abbreviation MT := (map_trans_term Vd Fk1d Att1d M).
Local Abbreviation IY := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                            Fk2d Att2d Gend Skd JA J).
Local Abbreviation DC := (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj).
Local Abbreviation CI := (inst_collage I).
Local Abbreviation CK := (inst_collage K).
Local Abbreviation KSI :=
  (@ks V Ty En1 Sym Fk1 Att1 Obj Vd Tyd Symd Fk1d Att1d Objd En1d Gen Sk Gend Skd
     (kb_syms_of (pi_declare CI LI)) []).
Local Abbreviation KSK L :=
  (@ks V Ty En1 Sym Fk1 Att1 Obj Vd Tyd Symd Fk1d Att1d Objd En1d
     (delta_row En1) (talg_gen Sk Att2) rowd ygd
     (kb_syms_of (pi_declare CK L)) []).
Local Abbreviation KAI :=
  (@kb_args V Ty En1 Sym Fk1 Att1 Obj Vd Tyd Symd Fk1d Att1d Objd En1d Gen Sk Gend Skd
     (kb_syms_of (pi_declare CI LI)) []).
Local Abbreviation KAK L :=
  (@kb_args V Ty En1 Sym Fk1 Att1 Obj Vd Tyd Symd Fk1d Att1d Objd En1d
     (delta_row En1) (talg_gen Sk Att2) rowd ygd
     (kb_syms_of (pi_declare CK L)) []).
Local Abbreviation PK L :=
  (provable Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d
     (col_theory (pi_declare CK L)) []).
Local Abbreviation PAK L :=
  (provable_args Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d
     (col_theory (pi_declare CK L)) []).
Local Abbreviation acc :=
  (pu_obj_accepted java_tys obj_test Tyd (sig_sorts (col_sig CK))).

Hypothesis H_sch : inst_sch K = inst_sch I.
Hypothesis HLI : forall p, In p LI -> acc p = true.
Hypothesis H_Ieq : forall e, In e (inst_eqs I) -> ic_eq_wf java_tys obj_test I e.

Lemma g5_sigKI L : col_sig (pi_declare CK L) = col_sig (pi_declare CI LI).
Proof. unfold pi_declare, inst_collage. simpl. rewrite H_sch. reflexivity. Qed.

Lemma g5_src_rej : forall p, In p (objs_of CI) -> acc p = false ->
  In p (objs_of CK).
Proof.
  intros [o ty] Hin Hrej. unfold objs_of in Hin.
  apply in_flat_map in Hin as [e [He Hy]].
  unfold inst_collage in He. simpl in He.
  apply in_app_iff in He as [He|He].
  - apply in_app_iff in He as [He|He]; apply in_map_iff in He as [se [<- Hse]].
    + unfold objs_of. apply in_flat_map. exists (sch_eq_to_col se). split.
      * unfold inst_collage. simpl. rewrite H_sch. apply in_app_iff. left.
        apply in_app_iff. left.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *. rewrite !objs_sch_lift in Hy |- *. exact Hy.
    + unfold objs_of. apply in_flat_map. exists (ts_eq_to_col se). split.
      * unfold inst_collage. simpl. rewrite H_sch. apply in_app_iff. left.
        apply in_app_iff. right.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *. rewrite !objs_ts_lift in Hy |- *. exact Hy.
  - apply in_map_iff in He as [ie [<- Hie]].
    exfalso.
    destruct (H_Ieq ie Hie) as [s [Hl Hr]].
    assert (Hp : Proofs.sigma_pointwise_types_lpa.objP obj_test
                   (ic_decls java_tys I) (o, ty)).
    { simpl in Hy. apply in_app_iff in Hy as [Hy|Hy].
      - exact (Proofs.sigma_pointwise_types_lpa.hs_objs obj_test _ _ _ _ _ Hl _ Hy).
      - exact (Proofs.sigma_pointwise_types_lpa.hs_objs obj_test _ _ _ _ _ Hr _ Hy). }
    pose proof (Proofs.sigma_pointwise_types_lpa.lok_of_objP java_tys obj_test
                  (inst_sch I) (ic_decls java_tys I) (o, ty) eq_refl eq_refl Hp) as Hok.
    rewrite <- H_sch in Hok.
    apply (Proofs.lit_bridge_b2.lb_lit_ok_acc java_tys obj_test Tyd K) in Hok.
    rewrite Hok in Hrej. discriminate Hrej.
Qed.

Lemma g5_objs_decl {Gen' Sk' : Type} (C : collage V Ty En1 Sym Fk1 Att1 Gen' Sk' Obj) l p :
  In p (objs_of (pi_declare C l)) <-> In p (objs_of C) \/ In p l.
Proof. exact (colobjs_wv C l p). Qed.

Lemma g5_obj_K L o ty :
  In (o, ty) (objs_of (pi_declare CI LI)) ->
  (acc (o, ty) = true -> In (o, ty) L) ->
  In (o, ty) (objs_of (pi_declare CK L)).
Proof.
  intros Hin HL. apply g5_objs_decl in Hin.
  apply g5_objs_decl.
  destruct (acc (o, ty)) eqn:Ea; [right; exact (HL eq_refl)|].
  left. destruct Hin as [Hin|Hin].
  - exact (g5_src_rej _ Hin Ea).
  - rewrite (HLI _ Hin) in Ea. discriminate Ea.
Qed.

Lemma g5_lk_first {Kt X : Type} (dec : forall x y : Kt, {x = y} + {x <> y})
    (l : list (Kt * X)) k v :
  assoc_lookup dec k l = Some v -> In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [discriminate|].
  destruct (dec k k') as [<-|N].
  - injection H as <-. left. reflexivity.
  - right. apply filter_In. split; [exact (IH H)|]. cbn.
    destruct (dec k k') as [E|_]; [contradiction|reflexivity].
Qed.

Hypothesis Hsk : forall s ty, In (s, ty) (first_keys Skd (inst_sks I)) ->
  tf_sk_img Skd T s = Some (t_sk (inl s)) /\
  talg_gen_mem Att2d Skd (inl s) (talg_sks JA) = true /\
  assoc_lookup ygd (inl s) (inst_sks K) = Some ty.

Definition g5_concl (w : tmK) (v : ttm) (ty : Ty) : Prop :=
  forall L, (forall p, In p (term_objs w ++ term_objs (DC v)) -> acc p = true -> In p L) ->
    KSK L w = Some (inl ty) /\ PK L w (DC v).

Hypothesis Hatt : forall a (arg : tmI) en ty,
  kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d (kb_syms_of CI) [] arg = Some (inr en) ->
  assoc_lookup Att1d a (sch_atts (inst_sch I)) = Some (en, ty) ->
  exists w t' v, TF (t_att a arg) = inl w /\ MT (t_att a arg) = tr_ok t' /\
    IY t' = dl_ok v /\ g5_concl w v ty.

Definition g5_P (t : tmI) : Prop :=
  forall ty, KSI t = Some (inl ty) ->
  exists w t' v, TF t = inl w /\ MT t = tr_ok t' /\ IY t' = dl_ok v /\ g5_concl w v ty.

Fixpoint g5_iy_list (ts : list tmM) : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list ttm) :=
  match ts with
  | [] => dl_ok []
  | u :: us => dl_bind (IY u) (fun u' => dl_bind (g5_iy_list us) (fun us' => dl_ok (u' :: us')))
  end.

Fixpoint g5_mt_list (l : list tmI) : sum (list tmM) (trans_error Fk1 Att1) :=
  match l with
  | [] => inl []
  | x :: l' =>
      match MT x with
      | tr_err e => inr e
      | tr_ok r => match g5_mt_list l' with inr e => inr e | inl rs => inl (r :: rs) end
      end
  end.

Fixpoint g5_tf_list (xs : list tmI) : sum (list tmK) (tf_missing Gen Sk) :=
  match xs with
  | [] => inl []
  | x :: xs' =>
      match TF x with
      | inr e => inr e
      | inl y => match g5_tf_list xs' with inl ys => inl (y :: ys) | inr e => inr e end
      end
  end.

Lemma g5_iy_sym f (args : list tmM) :
  IY (t_sym f args) = dl_bind (g5_iy_list args) (fun a => dl_ok (t_sym f a)).
Proof.
  cbn [delta_intoY].
  first [reflexivity
        | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma g5_dc_sym f (args : list ttm) : DC (t_sym f args) = t_sym f (map DC args).
Proof.
  cbn [Spec.delta_trans.dt_convert].
  first [reflexivity
        | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma g5_mt_sym f (args : list tmI) rs :
  g5_mt_list args = inl rs -> MT (t_sym f args) = tr_ok (t_sym f rs).
Proof.
  intro Hr. cbn [map_trans_term].
  lazymatch goal with |- context [match ?X with _ => _ end] =>
    replace X with (g5_mt_list args); [rewrite Hr; reflexivity|] end.
  clear Hr. first [reflexivity
        | induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma g5_tf_sym f (us : list tmI) ws :
  g5_tf_list us = inl ws -> TF (t_sym f us) = inl (t_sym f ws).
Proof.
  intro Hr. cbn [tf_apply].
  lazymatch goal with |- context [match ?X with _ => _ end] =>
    replace X with (g5_tf_list us); [rewrite Hr; reflexivity|] end.
  clear Hr. first [reflexivity
        | induction us as [|a us IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma g5_list : forall (args : list tmI) dom, Forall g5_P args ->
  KAI args (map inl dom) = true ->
  exists ws ts vs, g5_tf_list args = inl ws /\ g5_mt_list args = inl ts /\
    g5_iy_list ts = dl_ok vs /\
    forall L, (forall p, In p (flat_map term_objs ws ++ flat_map term_objs (map DC vs)) ->
                 acc p = true -> In p L) ->
      KAK L ws (map inl dom) = true /\ PAK L ws (map DC vs).
Proof.
  induction args as [|a args IH]; intros dom HF Ha; destruct dom as [|d dom].
  - exists [], [], []. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros L _. split; [reflexivity|apply pa_nil].
  - cbn [map] in Ha. rewrite kb_args_nil_cons in Ha. discriminate Ha.
  - cbn [map] in Ha. rewrite kb_args_cons_nil in Ha. discriminate Ha.
  - cbn [map] in Ha. rewrite kb_args_cons in Ha.
    destruct (KSI a) as [s'|] eqn:Ea; [|discriminate Ha].
    apply andb_true_iff in Ha as [H1 H2].
    apply g5_srt_inl in H1. subst s'.
    destruct (Forall_inv HF d Ea) as (w & t' & v & Hw & Ht & Hv & Hc).
    destruct (IH dom (Forall_inv_tail HF) H2) as (ws & ts & vs & Hws & Hts & Hvs & HL).
    exists (w :: ws), (t' :: ts), (v :: vs).
    split; [cbn [g5_tf_list]; rewrite Hw, Hws; reflexivity|].
    split; [cbn [g5_mt_list]; rewrite Ht, Hts; reflexivity|].
    split; [cbn [g5_iy_list]; rewrite Hv, Hvs; reflexivity|].
    intros L HL'.
    destruct (Hc L) as [Hk Hp].
    { intros p Hin Hacc. apply HL'; [|exact Hacc].
      cbn [flat_map map]. rewrite !in_app_iff. rewrite in_app_iff in Hin. tauto. }
    destruct (HL L) as [Hks Hps].
    { intros p Hin Hacc. apply HL'; [|exact Hacc].
      cbn [flat_map map]. rewrite !in_app_iff. rewrite in_app_iff in Hin. tauto. }
    split.
    + cbn [map]. rewrite kb_args_cons, Hk, g5_srt_refl. exact Hks.
    + cbn [map]. apply pa_cons; [exact Hp|exact Hps].
Qed.

Lemma g5_main : forall t, g5_P t.
Proof.
  intro t.
  induction t as [x|f args IH|a arg IH|k arg IH|g|s0|o ty0] using term_ind'; intros ty Hs.
  - rewrite ks_var in Hs. cbn in Hs. discriminate Hs.
  - rewrite ks_sym, lk_syms_sym in Hs.
    destruct (assoc_lookup Symd f (sig_syms (col_sig (pi_declare CI LI))))
      as [[dom cod]|] eqn:Ef; cbn [option_map fst snd] in Hs; [|discriminate Hs].
    destruct (KAI args (map inl dom)) eqn:Ea; [|discriminate Hs].
    injection Hs as ->.
    destruct (g5_list args dom IH Ea) as (ws & ts & vs & Hws & Hts & Hvs & HL).
    exists (t_sym f ws), (t_sym f ts), (t_sym f vs).
    split; [exact (g5_tf_sym f args ws Hws)|].
    split; [exact (g5_mt_sym f args ts Hts)|].
    split; [rewrite g5_iy_sym, Hvs; reflexivity|].
    intros L HL'. rewrite g5_dc_sym in HL' |- *.
    destruct (HL L) as [HaK HpK].
    { intros p Hp Hacc. apply HL'; [exact Hp|exact Hacc]. }
    assert (Hk : KSK L (t_sym f ws) = Some (inl ty)).
    { rewrite ks_sym, lk_syms_sym, (g5_sigKI L), Ef. cbn [option_map fst snd].
      rewrite HaK. reflexivity. }
    split; [exact Hk|].
    apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (col_theory (pi_declare CK L)) (t_sym f ws) (t_sym f (map DC vs)) (inl ty) Hk).
    + reflexivity.
    + eexists. reflexivity.
    + exact HpK.
  - rewrite ks_att, lk_syms_att in Hs.
    destruct (assoc_lookup Att1d a (col_atts (pi_declare CI LI)))
      as [[en ty']|] eqn:Ea; cbn [option_map fst snd] in Hs; [|discriminate Hs].
    destruct (KSI arg) as [s'|] eqn:Eu; [|discriminate Hs].
    destruct (srt_eqb Tyd En1d (inr en) s') eqn:Eq; [|discriminate Hs].
    injection Hs as ->. apply g5_srt_inr in Eq. subst s'.
    apply (Hatt a arg en ty).
    + exact (Proofs.sd_univ_lits_entity.sdule_ent_sort Vd Tyd Symd Fk1d Att1d Gend Skd
               Objd En1d CI LI [] arg en Eu).
    + exact Ea.
  - rewrite ks_fk, lk_syms_fk in Hs.
    destruct (assoc_lookup Fk1d k (col_fks (pi_declare CI LI)))
      as [[e1 e2]|]; cbn [option_map fst snd] in Hs; [|discriminate Hs].
    destruct (KSI arg); [|discriminate Hs].
    destruct (srt_eqb Tyd En1d (inr e1) s); discriminate Hs.
  - rewrite ks_gen, lk_syms_gen in Hs.
    destruct (assoc_lookup Gend g (col_gens (pi_declare CI LI)));
      cbn [option_map] in Hs; discriminate Hs.
  - rewrite ks_sk, lk_syms_sk in Hs.
    destruct (assoc_lookup Skd s0 (col_sks (pi_declare CI LI))) as [ty'|] eqn:Es;
      cbn [option_map] in Hs; [|discriminate Hs].
    injection Hs as ->.
    change (assoc_lookup Skd s0 (inst_sks I) = Some ty) in Es.
    destruct (Hsk s0 ty (g5_lk_first Skd _ s0 ty Es)) as (Htf & Hmem & HK).
    exists (t_sk (inl s0)), (t_sk s0), (t_sk (inl s0)).
    split; [cbn [tf_apply]; rewrite Htf; reflexivity|].
    split; [reflexivity|].
    split; [cbn [delta_intoY]; unfold talg_sk_value; rewrite Hmem; reflexivity|].
    intros L _.
    assert (Hk : KSK L (t_sk (inl s0)) = Some (inl ty)).
    { rewrite ks_sk, lk_syms_sk.
      change (col_sks (pi_declare CK L)) with (inst_sks K). rewrite HK. reflexivity. }
    split; [exact Hk|]. cbn [Spec.delta_trans.dt_convert].
    eapply pv_refl; [|exact Hk]. intros x0 s1 Hx0. destruct Hx0.
  - rewrite ks_obj, lk_syms_obj in Hs.
    lazymatch type of Hs with context [match ?X with _ => _ end] =>
      destruct X as [e|] eqn:El; [|discriminate Hs] end.
    apply lk_map_obj in El as [Hin ->]. cbn in Hs. injection Hs as ->.
    exists (t_obj o ty), (t_obj o ty), (t_obj o ty).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros L HL.
    assert (Hk : KSK L (t_obj o ty) = Some (inl ty)).
    { rewrite ks_obj, lk_syms_obj, lk_map_obj_in; [reflexivity|].
      apply g5_obj_K; [exact Hin|]. intro Ha. apply HL; [cbn; left; reflexivity|exact Ha]. }
    split; [exact Hk|]. cbn [Spec.delta_trans.dt_convert].
    eapply pv_refl; [|exact Hk]. intros x0 s1 Hx0. destruct Hx0.
Qed.

End G5A.

(* ------------------------------------------------------------------ *)
(* Part F: evaluating M's attribute term at a row agrees with intoY of  *)
(* the translated term.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma g5_maps_to_one {Kt X : Type} (a k : Kt) (b v : X) :
  maps_to [(a, b)] k v -> k = a.
Proof.
  intros [l1 [l2 [E _]]]. destruct l1 as [|p l1].
  - cbn in E. injection E as E1 _. symmetry. exact E1.
  - cbn in E. injection E as _ E. destruct l1; discriminate E.
Qed.

Lemma g5_maps_to_nil {Kt X : Type} (k : Kt) (v : X) : ~ maps_to [] k v.
Proof. intros [l1 [l2 [E _]]]. destruct l1; discriminate E. Qed.

Section G5F.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Variable Vd   : forall x y : V,    {x = y} + {x <> y}.
Variable Fk2d : forall x y : Fk2,  {x = y} + {x <> y}.
Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
Variable Gend : forall x y : Gen,  {x = y} + {x <> y}.
Variable Skd  : forall x y : Sk,   {x = y} + {x <> y}.
Variable obj_test : Cls -> Obj -> obj_verdict.
Variable D : term_decls Ty En2 Sym Fk2 Att2 Empty_set Empty_set Cls.
Variable J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
Variable A : talg V Ty Sym Sk Att2 Obj.
Variable xv : V.
Variable en0 : En2.
Variable t0 : term V Ty Sym Fk2 Att2 Gen Sk Obj.
Variable x : nat.
Hypothesis Hn : talg_nf Fk2d Gend J t0 = Some x.

Local Abbreviation stm := (sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation tmM := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation ATX := (delta_att_x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d J).
Local Abbreviation ATY := (delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                             Fk2d Att2d Skd A J).
Local Abbreviation IY := (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                            Fk2d Att2d Gend Skd A J).
Local Abbreviation SUB := (fun s : stm => term_subst1 Vd xv t0 (sch_term_lift (Gen := Gen) (Sk := Sk) s)).
Local Abbreviation HS := (has_sort (V := V) obj_test D [] [(xv, en0)]).

Lemma g5f_attx : forall (s : stm) srt, HS s srt ->
  forall y, ATX s x = dl_ok y -> talg_nf Fk2d Gend J (SUB s) = Some y.
Proof.
  intro s. induction s as [v|f args|a arg IH|k arg IH|g|s0|o ty]; intros srt Hs y H.
  - cbn in H. injection H as <-. inversion Hs; subst.
    + exfalso. lazymatch goal with Hm : maps_to [] _ _ |- _ => exact (g5_maps_to_nil _ _ Hm) end.
    + lazymatch goal with Hm : maps_to [(_, _)] _ _ |- _ => apply g5_maps_to_one in Hm; subst v end.
      cbn [sch_term_lift term_subst1].
      destruct (Vd xv xv) as [_|N]; [exact Hn|contradiction N; reflexivity].
  - cbn in H. discriminate H.
  - cbn in H. discriminate H.
  - cbn [delta_att_x] in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [z [Ez H1]].
    apply Proofs.delta_inst_valid.dl_of_option_ok in H1.
    inversion Hs; subst.
    cbn [sch_term_lift term_subst1 talg_nf].
    lazymatch goal with Hh : has_sort _ _ _ _ arg _ |- _ => rewrite (IH _ Hh z Ez) end.
    exact H1.
  - destruct g.
  - destruct s0.
  - cbn in H. discriminate H.
Qed.

Fixpoint g5f_aty_list (ts : list stm) : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list ttm) :=
  match ts with
  | [] => dl_ok []
  | u :: us => dl_bind (ATY u x) (fun u' => dl_bind (g5f_aty_list us) (fun us' => dl_ok (u' :: us')))
  end.

Fixpoint g5f_iy_list (ts : list tmM) : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj (list ttm) :=
  match ts with
  | [] => dl_ok []
  | u :: us => dl_bind (IY u) (fun u' => dl_bind (g5f_iy_list us) (fun us' => dl_ok (u' :: us')))
  end.

Lemma g5f_aty_sym f (args : list stm) :
  ATY (t_sym f args) x = dl_bind (g5f_aty_list args) (fun a => dl_ok (t_sym f a)).
Proof.
  cbn [delta_att_y].
  first [reflexivity
        | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Lemma g5f_iy_sym f (args : list tmM) :
  IY (t_sym f args) = dl_bind (g5f_iy_list args) (fun a => dl_ok (t_sym f a)).
Proof.
  cbn [delta_intoY].
  first [reflexivity
        | f_equal; induction args as [|a args IH]; [reflexivity|cbn; rewrite IH; reflexivity]].
Qed.

Definition g5f_P (s : stm) : Prop :=
  forall srt, HS s srt -> forall y, ATY s x = dl_ok y -> IY (SUB s) = dl_ok y.

Lemma g5f_list : forall (args : list stm) dom ys, Forall g5f_P args ->
  Forall2 (fun u d => HS u (s_ty d)) args dom ->
  g5f_aty_list args = dl_ok ys ->
  g5f_iy_list (map (term_subst1 Vd xv t0) (map (sch_term_lift (Gen := Gen) (Sk := Sk)) args))
  = dl_ok ys.
Proof.
  induction args as [|a args IH]; intros dom ys HF H2 H.
  - cbn in H. injection H as <-. reflexivity.
  - inversion H2 as [|a0 d0 args0 dom0 Ha H2' E1 E2]; subst.
    cbn [g5f_aty_list] in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [y [Ey H1]].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H1) as [ys' [Eys H3]].
    cbn in H3. injection H3 as <-.
    cbn [map g5f_iy_list].
    rewrite (Forall_inv HF _ Ha y Ey).
    cbn [dl_bind]. rewrite (IH dom0 ys' (Forall_inv_tail HF) H2' Eys). reflexivity.
Qed.

Lemma g5f_atty : forall (s : stm), g5f_P s.
Proof.
  intro s.
  induction s as [v|f args IH|a arg IH|k arg IH|g|s0|o ty] using term_ind';
    intros srt Hs y H.
  - cbn in H. discriminate H.
  - rewrite g5f_aty_sym in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [ys [Eys H1]].
    cbn in H1. injection H1 as <-.
    inversion Hs; subst.
    cbn [sch_term_lift term_subst1]. rewrite g5f_iy_sym.
    lazymatch goal with Hh : Forall2 _ args _ |- _ =>
      rewrite (g5f_list args _ ys IH Hh Eys) end.
    reflexivity.
  - cbn [delta_att_y] in H.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ H) as [z [Ez H1]].
    inversion Hs; subst.
    cbn [sch_term_lift term_subst1 delta_intoY].
    lazymatch goal with Hh : has_sort _ _ _ _ arg _ |- _ =>
      rewrite (g5f_attx arg _ Hh z Ez) end.
    cbn [dl_of_option dl_bind]. exact H1.
  - cbn in H. discriminate H.
  - destruct g.
  - destruct s0.
  - cbn in H. injection H as <-. reflexivity.
Qed.

End G5F.

(* ------------------------------------------------------------------ *)
(* Part B: the hypotheses Hsk and Hatt of Part A hold for the unit.     *)
(* ------------------------------------------------------------------ *)

Section G5B.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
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
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> obj_verdict.
Variable fk_var : V.
Variable dv : diverge_opts.
Variable d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
               (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
Variable fuel : nat.
Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable u : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Hypothesis Hmok : sdn_mapping_ok java_tys obj_test fk_var M.
Hypothesis Hinst : sdn_inst_on java_tys obj_test (map_src M) I.
Hypothesis Hdec : sdn_decider_right Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d d.
Hypothesis Hsdu : sd_unit Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd
                    Objd dv d fuel M I = sdu_ok u.

Local Abbreviation SG := (sdu_out_sigma u).
Local Abbreviation DO := (sdu_out_delta u).
Local Abbreviation KP := (dlo_pres (sdu_out_delta u)).
Local Abbreviation JT := (sgt_out_tables (sdu_out_sigma u)).
Local Abbreviation JA := (sgt_out_talg (sdu_out_sigma u)).
Local Abbreviation CS := (sgt_out_col (sdu_out_sigma u)).
Local Abbreviation rowd := (delta_row_eq_dec En1d).
Local Abbreviation ygd := (talg_gen_eq_dec Att2d Skd).

Lemma g5B_st :
  sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
    dv d fuel M I = sgt_ok SG
  /\ delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M JT JA
     = dl_ok DO.
Proof.
  clear - Hsdu. unfold sd_unit in Hsdu.
  destruct (sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend
              Skd Objd dv d fuel M I) as [so|w] eqn:E1; [|discriminate].
  cbv beta iota zeta in Hsdu.
  destruct (delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
              (sgt_out_tables so) (sgt_out_talg so)) as [K|w] eqn:E2;
    [|discriminate].
  repeat match type of Hsdu with
         | context [match ?x with _ => _ end] => destruct x
         end; try discriminate.
  injection Hsdu as <-. cbn [sdu_out_sigma sdu_out_delta].
  split; [first [reflexivity|exact E1]|exact E2].
Qed.

Lemma g5B_sp : Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I
               = Spec.sigma_pres.sp_ok (sgt_out_pres SG).
Proof.
  pose proof (proj1 g5B_st) as Hsgt. clear - Hsgt.
  unfold Spec.sigma_tables.sigma_tables in Hsgt.
  destruct (Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I) as [J|w];
    [|discriminate].
  repeat match type of Hsgt with
         | context [match ?x with _ => _ end] => destruct x
         end; try discriminate.
  injection Hsgt as <-. reflexivity.
Qed.

Lemma g5B_tabs :
  CS = sigma_collage (sgt_out_pres SG)
  /\ saturate En2d Fk2d Gend d fuel (map_dst M) CS = run_ok JT
  /\ talg_of Vd Tyd En2d Symd Fk2d Att2d Gend Skd Objd (map_dst M) CS JT = ta_ok JA.
Proof.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I SG) (proj1 g5B_st)) as (_ & H2 & _ & H4 & H5).
  split; [exact H2|]. split; [exact H4|exact H5].
Qed.

Lemma g5B_HRT : forall y a w, talg_att_value Att2d Skd JA y a = Some w ->
  exists r, sat_repr JT y = Some r /\ talg_nf Fk2d Gend JT r = Some y.
Proof.
  destruct g5B_tabs as (_ & HS & HA).
  intros y a w Hv. unfold talg_att_value in Hv.
  destruct (talg_gen_mem Att2d Skd (inr (y, a)) (talg_sks JA)) eqn:Em;
    [|discriminate Hv].
  apply Proofs.base_talg.talg_gen_mem_iff in Em. destruct Em as [ty0 Em].
  rewrite (Proofs.delta_inst_valid.talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA) in Em.
  destruct (Proofs.delta_inst_valid.talg_gens_row _ _ _ _ _ _ _ _ _ Em) as [en2 Hy].
  exact (Proofs.base_saturate_roundtrip.sat_en_repr En2d Fk2d Gend _ d fuel _ _ HS y en2 Hy).
Qed.

Lemma g5B_row : forall u0 s t',
  kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
    (kb_syms (col_to_kb (inst_collage I))) [] u0 = Some (inr s) ->
  In s (sch_ens (map_src M)) ->
  map_trans_term Vd Fk1d Att1d M u0 = tr_ok t' ->
  exists x, talg_nf Fk2d Gend JT t' = Some x
    /\ In ((s, x), s) (dlo_rows DO).
Proof.
  pose proof Hmok as (_ & _ & _ & Hwf).
  destruct Hinst as [HsI _].
  destruct g5B_st as [Hsgt Hdi].
  destruct (Proofs.sigma_sat_presents.sigma_sat_presents_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I SG Hdec Hsgt)
    as (_ & _ & EvJ & _).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                M JT JA DO) as Hrows.
  intros u0 s t' Hk Hs Htr.
  pose proof Hwf as (_ & _ & _ & _ & _ & _ & W7 & _).
  destruct (Proofs.base_term_type.has_key_lookup En1d _ _ (W7 s Hs)) as [s2 Hs2].
  destruct (Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_pres_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var M I (sgt_out_pres SG)
              Hwf HsI g5B_sp s s2 u0 Hs2 Hk) as [u' [Htr' Hpe']].
  rewrite Htr in Htr'. injection Htr' as <-.
  destruct (EvJ s2 t' Hpe') as (x & r & Hnf & Hin & _).
  exists x. split.
  - rewrite Proofs.sd_base.sdb_talg_nf_sat_nf. exact Hnf.
  - apply (proj2 (Hrows (s, x) s Hdi)). split; [exact Hs|].
    exists s2, x. split; [exact Hs2|].
    split; [exact (Proofs.sd_nat_lits_gaps.sdng4_in_sat_en En2d _ _ _ _ Hin)|reflexivity].
Qed.

Lemma g5B_sk : forall s ty, In (s, ty) (first_keys Skd (inst_sks I)) ->
  tf_sk_img Skd (sdu_out_trans u) s = Some (t_sk (inl s)) /\
  talg_gen_mem Att2d Skd (inl s) (talg_sks JA) = true /\
  assoc_lookup ygd (inl s) (inst_sks KP) = Some ty.
Proof.
  intros s ty Hin.
  destruct g5B_tabs as (HC & HS & HA).
  assert (Hcs : col_sks CS = inst_sks I).
  { rewrite HC. unfold sigma_collage. cbn [col_sks].
    exact (proj1 (proj2 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
             V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Vd En1d Fk1d Att1d
             M I (sgt_out_pres SG)) g5B_sp))). }
  split; [exact (Proofs.sd_unit.sd_unit_sk_img_proof
                   V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                   dv d fuel M I u s ty Hsdu Hin)|].
  split.
  - apply Proofs.base_talg.talg_gen_mem_iff. exists ty.
    rewrite (Proofs.delta_inst_valid.talg_of_sks_eq _ _ _ _ _ _ _ _ _ _ _ _ _ HA).
    unfold talg_gens. apply in_or_app. left.
    apply in_map_iff. exists (s, ty). split; [reflexivity|].
    rewrite Hcs. exact Hin.
  - destruct (Proofs.delta_null_types.delta_null_types_gen_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                M (map_dst M) CS JT JA DO HA (proj2 g5B_st)) as (_ & _ & Hn3 & _).
    rewrite <- Hcs in Hin.
    exact (proj2 (proj2 (Hn3 s ty Hin) ygd)).
Qed.

Lemma g5B_att : forall a (arg : term V Ty Sym Fk1 Att1 Gen Sk Obj) en ty,
  kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d (kb_syms_of (inst_collage I)) [] arg
    = Some (inr en) ->
  assoc_lookup Att1d a (sch_atts (inst_sch I)) = Some (en, ty) ->
  exists w t' v,
    tf_apply Gend Skd (sdu_out_trans u) (t_att a arg) = inl w /\
    map_trans_term Vd Fk1d Att1d M (t_att a arg) = tr_ok t' /\
    delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d Att2d Gend
      Skd JA JT t' = dl_ok v /\
    g5_concl Vd Tyd Symd En1d Fk1d Att1d Att2d Skd Objd java_tys obj_test KP w v ty.
Proof.
  intros a arg en ty Hk Ha.
  destruct (Proofs.sd_nat_lits_gaps.sdnl_gap_unit_en_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
              java_tys obj_test fk_var dv d fuel M I u en arg Hmok Hinst Hdec Hsdu Hk)
    as (w0 & t0 & x & Hw0 & Ht0 & Hn0 & Hpv0).
  pose proof Hmok as (Hsw & _ & _ & Hwf).
  pose proof Hsw as (_ & _ & HKA & W4 & _).
  pose proof Hwf as (_ & _ & _ & _ & _ & W6 & _).
  destruct Hinst as [HsI _].
  destruct g5B_tabs as (_ & HS & HA).
  destruct g5B_st as [_ Hdi].
  rewrite HsI in Ha.
  pose proof Ha as Ham. apply (Proofs.base_term_type.lk_some Att1d) in Ham.
  apply Proofs.base_term_type.maps_to_in in Ham.
  pose proof (proj2 (W4 a en ty Ham)) as Hen.
  destruct (g5B_row arg en t0 Hk Hen Ht0) as (x' & Hn' & Hr).
  rewrite Hn0 in Hn'. injection Hn' as <-.
  destruct (Proofs.sd_nat_lits_gaps.sdng4_delta_pres Vd Tyd Symd En1d Fk1d Att1d
              En2d Fk2d Att2d Gend Skd Objd M _ _ _ Hdi) as (HsP & HgP & Hdata).
  destruct (Hdata (en, x) en Hr) as (dd & Hdd & Hsub).
  assert (Hatin : In (a, ty) (atts_from En1d Att1d (map_src M) en)).
  { unfold atts_from. apply in_map_iff. exists (a, (en, ty)).
    split; [reflexivity|]. apply filter_In.
    split; [exact (g5_lk_first Att1d _ a (en, ty) Ha)|]. cbn.
    destruct (En1d en en) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
  destruct (Proofs.sd_univ_gap_sdus_att.sdua_row_att Vd Tyd Symd En1d Fk1d Att1d
              Fk2d Att2d Gend Skd Objd M JT JA (en, x) en dd a ty Hdd Hatin)
    as (val & em & Hval & Hem & Hq).
  pose proof Hval as Hval0.
  unfold delta_att in Hval.
  destruct (map_att_img Att1d M a) as [img|] eqn:Eimg;
    [|cbn in Hval; discriminate Hval].
  cbn [dl_of_option dl_bind] in Hval.
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hval) as [ret [Ey Hv3]].
  destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hv3) as [tt [Et Hv4]].
  destruct (Proofs.delta_inst_valid.ATY_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Fk2d Att2d Gend Skd JT JA g5B_HRT (snd (en, x)) _ _ Ey) as [_ RT].
  pose proof (RT tt Et) as Hv5. rewrite Hv4 in Hv5. injection Hv5 as Hvr.
  subst val. cbn [snd] in Ey.
  pose proof Eimg as Eimg'. unfold map_att_img in Eimg'.
  apply (Proofs.base_term_type.lk_some Att1d) in Eimg'.
  apply Proofs.base_term_type.maps_to_in in Eimg'.
  destruct (W6 a img Eimg') as (en' & ty' & Hm1 & Hm2 & Hhs).
  pose proof (g5f_atty Vd Fk2d Att2d Gend Skd obj_test _ JT JA (ai_var img) (ai_en img)
                t0 x Hn0 (ai_term img) _ Hhs ret Ey) as HIY.
  exists (t_att a w0), (term_subst1 Vd (ai_var img) t0 (sch_term_lift (ai_term img))), ret.
  split; [cbn [tf_apply]; rewrite Hw0; reflexivity|].
  split; [cbn [map_trans_term]; rewrite Ht0, Eimg; reflexivity|].
  split; [exact HIY|].
  pose proof (Proofs.sd_univ_gap_sdus_att.sdua_embed_dc _ _ Hem) as Hdc.
  unfold g5_concl. rewrite Hdc. intros L HL.
  (* the sort of both sides of the K equation *)
  destruct (Proofs.sd_valid_deqs_att.sdes_att_case Vd Tyd Symd En1d Fk1d Att1d
              En2d Fk2d Att2d Gend Skd Objd java_tys obj_test fk_var d fuel CS M JT JA DO
              (en, x) en a ty ret em HS HA Hdi Hmok HKA Hr Hatin Hval0 Hem)
    as (s & Hs1 & Hs2).
  assert (Hst : s = s_ty ty).
  { inversion Hs1; subst.
    lazymatch goal with Hm : maps_to (td_atts _) a _ |- _ =>
      apply (Proofs.base_term_type.maps_to_lookup Att1d) in Hm;
      unfold ic_decls in Hm; cbn [td_atts] in Hm; rewrite HsP, Ha in Hm;
      injection Hm as _ E2; subst; reflexivity end. }
  subst s.
  pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Tyd Symd Fk1d Att1d
                rowd ygd Objd KP L) as Htbl.
  rewrite Proofs.declare_monotone.dm_pd_dec in Htbl.
  assert (Hi1 : incl (term_objs (t_att a (t_gen (en, x)) : term V Ty Sym Fk1 Att1
                   (delta_row En1) (talg_gen Sk Att2) Obj)) L).
  { intros p Hp. cbn in Hp. destruct Hp. }
  pose proof (Proofs.check_sort_to_sort_of.csso_complete obj_test Vd Tyd En1d Symd Fk1d
                Att1d rowd ygd Objd _ _ _ Htbl _ _ Hs1 Hi1) as Hk1.
  assert (Hi2 : incl (term_objs em) L).
  { intros p Hp. apply HL; [apply in_or_app; right; exact Hp|].
    apply (proj1 (Proofs.lit_bridge_b2.lb_lit_ok_acc java_tys obj_test Tyd KP p)).
    apply (Proofs.sigma_pointwise_types_lpa.lok_of_objP java_tys obj_test _
             (ic_decls java_tys KP) p eq_refl eq_refl).
    exact (Proofs.sigma_pointwise_types_lpa.hs_objs obj_test _ _ _ _ _ Hs2 p Hp). }
  pose proof (Proofs.check_sort_to_sort_of.csso_complete obj_test Vd Tyd En1d Symd Fk1d
                Att1d rowd ygd Objd _ _ _ Htbl _ _ Hs2 Hi2) as Hk2.
  cbn [Proofs.check_sort_to_sort_of.csso_osw] in Hk1, Hk2.
  assert (Hlift : provable Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d
                    (col_theory (pi_declare (inst_collage KP) L)) [] w0 (t_gen (en, x))).
  { apply (Proofs.declare_monotone.declare_monotone_provable_proof _ _ _ _ _ _ _ _ _
             Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d (inst_collage KP) [] L [] w0
             (t_gen (en, x))).
    - intros p Hp. destruct Hp.
    - rewrite Proofs.declare_monotone.dm_pd_nil. exact Hpv0. }
  assert (Hc : provable Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d
                 (col_theory (pi_declare (inst_collage KP) L)) []
                 (t_att a w0) (t_att a (t_gen (en, x)))).
  { apply pv_symm.
    apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (col_theory (pi_declare (inst_collage KP) L))
             (t_att a (t_gen (en, x))) (t_att a w0) (inl ty) Hk1).
    + reflexivity.
    + eexists. reflexivity.
    + cbn [term_args]. apply pa_cons; [apply pv_symm; exact Hlift|apply pa_nil]. }
  assert (Hax : provable Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d
                  (col_theory (pi_declare (inst_collage KP) L)) []
                  (t_att a (t_gen (en, x))) em).
  { apply pv_ax with (s := inl ty).
    + unfold col_theory, col_to_kb. cbn [kb_eqs]. apply in_map_iff.
      exists (inst_eq_to_col (Build_inst_eq (t_att a (t_gen (en, x))) em)).
      split; [reflexivity|]. unfold pi_declare. cbn [col_eqs]. apply in_or_app. left.
      unfold inst_collage. cbn [col_eqs]. apply in_or_app. right.
      apply in_map. exact (Hsub _ Hq).
    + intros x0 s1 Hx0. destruct Hx0.
    + exact Hk1.
    + exact Hk2. }
  assert (Hp : provable Vd Tyd Symd Fk1d Att1d rowd ygd Objd En1d
                 (col_theory (pi_declare (inst_collage KP) L)) [] (t_att a w0) em)
    by (eapply pv_trans; [exact Hc|exact Hax]).
  destruct (prov_ws rowd ygd _ _ _ _ Hp) as [s' [E1 E2]].
  assert (E3 : Some s' = Some (inl ty)) by (rewrite <- E2; exact Hk2).
  injection E3 as ->.
  split; [exact E1|exact Hp].
Qed.

Lemma g5B_final ty t :
  Spec.pi_universal.pu_sort_with java_tys obj_test Vd Tyd Symd Fk1d Att1d Gend Skd
    Objd En1d I [] t = Some (inl ty) ->
  exists w t' v,
    tf_apply Gend Skd (sdu_out_trans u) t = inl w /\
    map_trans_term Vd Fk1d Att1d M t = tr_ok t' /\
    delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d Att2d Gend
      Skd JA JT t' = dl_ok v /\
    Spec.pi_universal.pu_eq_with java_tys obj_test Vd Tyd Symd Fk1d Att1d rowd ygd
      Objd En1d KP [] w (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v).
Proof.
  intro Hsort. unfold Spec.pi_universal.pu_sort_with in Hsort.
  rewrite Proofs.declare_monotone.dm_pu_th in Hsort.
  pose proof Hinst as [HsI Hiwf].
  destruct (Proofs.sd_nat_lits_gaps.sdng4_delta_pres Vd Tyd Symd En1d Fk1d Att1d
              En2d Fk2d Att2d Gend Skd Objd M _ _ _ (proj2 g5B_st)) as (HsP & _ & _).
  assert (Hsch : inst_sch KP = inst_sch I) by (rewrite HsP, HsI; reflexivity).
  assert (Hsig : col_sig (inst_collage KP) = col_sig (inst_collage I))
    by (unfold inst_collage; cbn [col_sig]; rewrite Hsch; reflexivity).
  assert (HLI : forall p, In p (Spec.declare_monotone.dm_declared java_tys obj_test Tyd I [] [t]) ->
            pu_obj_accepted java_tys obj_test Tyd (sig_sorts (col_sig (inst_collage KP))) p
            = true).
  { intros p Hp. unfold Spec.declare_monotone.dm_declared, pu_term_values in Hp.
    cbn [app] in Hp. apply filter_In in Hp. rewrite Hsig. exact (proj2 Hp). }
  pose proof Hiwf as (_ & _ & _ & _ & H_Ieq).
  destruct (g5_main Vd Tyd Symd En1d Fk1d Att1d Fk2d Att2d Gend Skd Objd java_tys obj_test
              M I KP (sdu_out_trans u) JA JT _ Hsch HLI H_Ieq g5B_sk g5B_att t ty Hsort)
    as (w & t' & v & H1 & H2 & H3 & H4).
  exists w, t', v. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
  unfold Spec.pi_universal.pu_eq_with. rewrite Proofs.declare_monotone.dm_pu_th.
  destruct (H4 (Spec.declare_monotone.dm_declared java_tys obj_test Tyd KP []
                  [w; Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 Sk Obj v]))
    as [_ Hpv].
  { intros p Hp Hacc. unfold Spec.declare_monotone.dm_declared, pu_term_values.
    cbn [app]. apply filter_In. split; [|exact Hacc].
    cbn [flat_map]. rewrite app_nil_r. exact Hp. }
  exact Hpv.
Qed.

End G5B.
