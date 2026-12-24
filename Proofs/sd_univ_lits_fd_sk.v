(* sd-universal-lits: the (sk) step of sdul_gap_fd_tail.

   Port of Proofs/sd_univ_gap_fds_sk.v (plain sdu_fds_sk_from) to the
   lits statements of Proofs/sd_univ_lits_fd_iface.v.  The induction on
   f(s) runs in the declared theory (with_vals of the literals of f(s)),
   where reflexivity at a literal is available; the entity cases go back
   to the plain collage by sdule_ent_sort; the attribute case takes the
   plain named gap sdul_sdus_att and lifts its plain conclusion. *)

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
From CqlCoq Require Proofs.sd_univ_gap_fd_same Proofs.sd_nat_gap_unit_en
  Proofs.delta_inst_valid Proofs.sd_base Proofs.sd_counit Proofs.sigma_trans
  Proofs.base_transform_id_comp Proofs.base_saturate_roundtrip
  Proofs.sd_natural Proofs.sigma_pointwise Proofs.base_decide_sound
  Proofs.base_saturate_correct Proofs.base_talg Proofs.base_saturate
  Proofs.sd_univ_gap_fds_eval_sk Proofs.sd_nat_gap_counit_ty.

Set Warnings "-register-all".
From CqlCoq Require Spec.sigma_types_iff Spec.pi_universal Spec.pi_inst
  Spec.declare_monotone Spec.map_respects_lits Spec.sd_natural_lits
  Proofs.sd_univ_lits_entity Proofs.declare_monotone
  Proofs.sd_nat_gap_dt_finishes Proofs.sd_univ_lits_fd_iface.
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
(* A labelled null's entry in a collage's symbol table.                *)
(* ------------------------------------------------------------------ *)

Lemma sdulk_sk_entry {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : collage V Ty En Sym Fk Att Gen Sk Obj) (y : Sk) ss r :
  In (h_sk Ty Sym Fk Att Gen Sk Obj y, (ss, r)) (kb_syms_of C) ->
  exists ty, r = inl ty /\ In (y, ty) (col_sks C).
Proof.
  unfold kb_syms_of. intro H. repeat rewrite in_app_iff in H.
  destruct H as [H|[H|[H|[H|[H|H]]]]];
    unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
           kb_gen_entries, kb_sk_entries in H;
    apply in_map_iff in H as [p [Hp Hin]]; try discriminate Hp.
  destruct p as [y' ty]. cbn in Hp. injection Hp as -> <- <-.
  exists ty. split; [reflexivity|exact Hin].
Qed.

(* ------------------------------------------------------------------ *)
(* The induction.                                                      *)
(* ------------------------------------------------------------------ *)

Section Core.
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
  Context {JA : talg V Ty Sym SkJ Att2 Obj}.
  Context {P : inst_pres V Ty En1 Sym Fk1 Att1 (delta_row En1)
                 (talg_gen SkJ Att2) Obj}.
  Context {kk : transform V Ty En2 Sym Fk2 Att2 (delta_row En1)
                  (talg_gen SkJ Att2) GenJ SkJ Obj}.
  Context {rows : list (delta_row En1 * En1)}.
  Variable lv : list (Obj * Ty).

  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation tmD2 := (term V Ty Sym Fk2 Att2 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation ksPl :=
    (kb_sort Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d
       (kb_syms (col_to_kb (inst_collage P))) []).
  Local Abbreviation ksP :=
    (kb_sort Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d
       (kb_syms (col_to_kb (Spec.sigma_types_iff.with_vals (inst_collage P) lv))) []).
  Local Abbreviation PV :=
    (pres_provable Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d P).
  Local Abbreviation TH := (col_theory (Spec.sigma_types_iff.with_vals (inst_collage P) lv)).
  Local Abbreviation PP :=
    (Spec.base_decide_sound.provable Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d TH []).
  Local Abbreviation KA :=
    (tf_apply (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) kk).
  Local Abbreviation MT := (map_trans_term Vd Fk1d Att1d M).
  Local Abbreviation IY :=
    (delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj
       Fk2d Att2d GenJd SkJd JA JT).
  Local Abbreviation DC :=
    (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj).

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
  (* every labelled null of D has as image J's representative of it *)
  Variable Himg : forall y ty, In (y, ty) (inst_sks P) ->
    exists t,
      delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT
        (t_sk y) = dl_ok t /\
      tf_sk_img (talg_gen_eq_dec Att2d SkJd) kk y = Some t.
  (* J's representative of a row has that row as normal form *)
  Variable Hrt : forall x r, sat_repr JT x = Some r ->
    talg_nf Fk2d GenJd JT r = Some x.
  (* the attribute case *)
  Variable Hatt : forall a u s t2 bt v,
    ksPl (t_att a u) = Some s ->
    MT (t_att a u) = tr_ok t2 -> KA t2 = inl bt -> IY bt = dl_ok v ->
    PV (t_att a u) (DC v).

  Lemma sdulk_lift u w : PV u w -> PP u w.
  Proof.
    intro H.
    apply (Proofs.declare_monotone.declare_monotone_provable_proof
             V Ty En1 Sym Fk1 Att1 (delta_row En1) (talg_gen SkJ Att2) Obj
             Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
             (talg_gen_eq_dec Att2d SkJd) Objd En1d
             (inst_collage P) [] lv [] u w).
    - intros x Hx. destruct Hx.
    - rewrite Proofs.declare_monotone.dm_pd_nil. exact H.
  Qed.

  (* An attribute term sorted with literals declared is sorted plainly. *)
  Lemma sdulk_att_plain a u s : ksP (t_att a u) = Some s ->
    ksPl (t_att a u) = Some s.
  Proof.
    intro Hs.
    destruct (Proofs.map_trans_respects_tables.ksort_att_inv _ _ _ _ _ Hs)
      as [s0 [Hl Hu]].
    assert (Hl' := Hl).
    apply Proofs.map_trans_respects_tables.lk_in in Hl'.
    destruct (Proofs.sd_nat_gap_dt_finishes.sdng1_att_shape
                (Spec.sigma_types_iff.with_vals (inst_collage P) lv) a [s0] s Hl')
      as [en [ty [E1 [E2 _]]]].
    injection E1 as E1. subst s0.
    apply (Proofs.map_trans_respects_tables.ksort_att_intro _ _ _ _ (inr en)).
    - rewrite <- (Proofs.map_trans_respects_tables.lk_nonobj_wv
                    (inst_collage P) lv) by (intros; reflexivity).
      exact Hl.
    - exact (Proofs.sd_univ_lits_entity.sdule_ent_sort Vd Tyd Symd Fk1d Att1d
               (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) Objd En1d
               (inst_collage P) lv [] u en Hu).
  Qed.

  (* List versions of the inner fixpoints. *)
  Fixpoint sdulk_mt_list (l : list tmD) : sum (list tmD2) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match MT x with
        | tr_err e => inr e
        | tr_ok r =>
            match sdulk_mt_list l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Fixpoint sdulk_tf_list (xs : list tmD2)
      : sum (list tm2) (tf_missing (delta_row En1) (talg_gen SkJ Att2)) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match KA x with
        | inr e => inr e
        | inl y =>
            match sdulk_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Fixpoint sdulk_iy_list (ts : list tm2)
      : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj (list ttm) :=
    match ts with
    | [] => dl_ok []
    | u :: us =>
        dl_bind (IY u) (fun u' =>
          dl_bind (sdulk_iy_list us) (fun us' => dl_ok (u' :: us')))
    end.

  Lemma sdulk_mt_sym f (args : list tmD) t2 :
    MT (t_sym f args) = tr_ok t2 ->
    exists rs, sdulk_mt_list args = inl rs /\ t2 = t_sym f rs.
  Proof.
    intro H. cbn [map_trans_term] in H.
    lazymatch type of H with context [match ?X with _ => _ end] =>
      replace X with (sdulk_mt_list args) in H end.
    - destruct (sdulk_mt_list args) as [rs|e]; [|discriminate H].
      injection H as <-. exists rs. split; reflexivity.
    - clear H. first [reflexivity
          | induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdulk_tf_sym f (us : list tmD2) bt :
    KA (t_sym f us) = inl bt ->
    exists bs, sdulk_tf_list us = inl bs /\ bt = t_sym f bs.
  Proof.
    intro H. cbn [tf_apply] in H.
    lazymatch type of H with context [match ?X with _ => _ end] =>
      replace X with (sdulk_tf_list us) in H end.
    - destruct (sdulk_tf_list us) as [bs|e]; [|discriminate H].
      injection H as <-. exists bs. split; reflexivity.
    - clear H. first [reflexivity
          | induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdulk_iy_sym f (bs : list tm2) v :
    IY (t_sym f bs) = dl_ok v ->
    exists vs, sdulk_iy_list bs = dl_ok vs /\ v = t_sym f vs.
  Proof.
    intro H.
    assert (E : IY (t_sym f bs) =
                dl_bind (sdulk_iy_list bs) (fun a => dl_ok (t_sym f a))).
    { cbn [delta_intoY].
      first [reflexivity
            | f_equal; induction bs as [|a bs IH];
              [reflexivity|cbn; rewrite IH; reflexivity]]. }
    rewrite E in H. clear E.
    destruct (sdulk_iy_list bs) as [vs|w]; cbn [dl_bind] in H; [|discriminate H].
    injection H as <-. exists vs. split; reflexivity.
  Qed.

  Lemma sdulk_dc_sym f (args : list ttm) :
    DC (t_sym f args) = t_sym f (map DC args).
  Proof.
    cbn [Spec.delta_trans.dt_convert].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  (* Entity-sorted terms have no value in J's type algebra. *)
  Lemma sdulk_no_entity w e t2 bt v :
    ksPl w = Some (inr e) -> MT w = tr_ok t2 -> KA t2 = inl bt ->
    IY bt = dl_ok v -> False.
  Proof.
    intros Hs Ht Hb Hv.
    destruct (Proofs.sd_univ_gap_fds_eval_sk.sdue_main
                (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
                (Fk1d := Fk1d) (Att1d := Att1d) (Fk2d := Fk2d)
                (Att2d := Att2d) (GenJd := GenJd) (SkJd := SkJd)
                (Objd := Objd) (kk := kk)
                HsP HgP Hfst Hgen Hfk w e Hs)
      as (t' & w' & x & Ht' & Hw' & Hnf & _ & _).
    rewrite Ht in Ht'. injection Ht' as <-.
    rewrite Hb in Hw'. injection Hw' as <-.
    destruct bt as [x0|f args|a u|k0 u|g|s0|o ty];
      cbn [talg_nf] in Hnf; try discriminate Hnf;
      cbn [delta_intoY] in Hv; discriminate Hv.
  Qed.

  Definition sdulk_P (w : tmD) : Prop :=
    forall s t2 bt v, ksP w = Some s -> MT w = tr_ok t2 -> KA t2 = inl bt ->
      IY bt = dl_ok v -> PP w (DC v).

  Lemma sdulk_list (args : list tmD) : forall rs bs vs,
    Forall sdulk_P args ->
    (forall a, In a args -> exists s', ksP a = Some s') ->
    sdulk_mt_list args = inl rs -> sdulk_tf_list rs = inl bs ->
    sdulk_iy_list bs = dl_ok vs ->
    provable_args Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
      (talg_gen_eq_dec Att2d SkJd) Objd En1d TH [] args (map DC vs).
  Proof.
    induction args as [|a args IH]; intros rs bs vs HF Hsa Hr Hb Hv.
    - cbn in Hr. injection Hr as <-. cbn in Hb. injection Hb as <-.
      cbn in Hv. injection Hv as <-. apply pa_nil.
    - cbn [sdulk_mt_list] in Hr.
      destruct (MT a) as [ra|ea] eqn:Ea; [|discriminate Hr].
      destruct (sdulk_mt_list args) as [rs'|ea] eqn:Eas; [|discriminate Hr].
      injection Hr as <-.
      cbn [sdulk_tf_list] in Hb.
      destruct (KA ra) as [ba|ea] eqn:Eb; [|discriminate Hb].
      destruct (sdulk_tf_list rs') as [bs'|ea] eqn:Ebs; [|discriminate Hb].
      injection Hb as <-.
      cbn [sdulk_iy_list] in Hv.
      destruct (IY ba) as [va|wa] eqn:Ev; cbn [dl_bind] in Hv; [|discriminate Hv].
      destruct (sdulk_iy_list bs') as [vs'|wa] eqn:Evs;
        cbn [dl_bind] in Hv; [|discriminate Hv].
      injection Hv as <-.
      pose proof (Forall_inv HF) as Pa. pose proof (Forall_inv_tail HF) as HFs.
      destruct (Hsa a (or_introl eq_refl)) as [sa Hsa'].
      cbn [map]. apply pa_cons.
      + exact (Pa sa ra ba va Hsa' Ea Eb Ev).
      + exact (IH rs' bs' vs' HFs (fun a' H => Hsa a' (or_intror H)) eq_refl Ebs Evs).
  Qed.

  Lemma sdulk_core : forall w, sdulk_P w.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - (* variable: no sort in the empty context *)
      intros x. unfold sdulk_P. intros s t2 bt v Hs _ _ _.
      cbn in Hs. discriminate Hs.
    - (* function symbol *)
      intros f args IHs. unfold sdulk_P. intros s t2 bt v Hs Ht Hb Hv.
      destruct (sdulk_mt_sym f args t2 Ht) as [rs [Hrs ->]].
      destruct (sdulk_tf_sym f rs bt Hb) as [bs [Hbs ->]].
      destruct (sdulk_iy_sym f bs v Hv) as [vs [Hvs ->]].
      assert (Hsa : forall a, In a args -> exists s', ksP a = Some s').
      { intros a Ha.
        exact (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ (t_sym f args) s Hs a Ha). }
      pose proof (sdulk_list args rs bs vs IHs Hsa Hrs Hbs Hvs) as Hpa.
      rewrite sdulk_dc_sym.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_sym f args) (t_sym f (map DC vs)) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + exact Hpa.
    - (* attribute: the named gap *)
      intros a u _. unfold sdulk_P. intros s t2 bt v Hs Ht Hb Hv.
      apply sdulk_lift.
      exact (Hatt a u s t2 bt v (sdulk_att_plain a u s Hs) Ht Hb Hv).
    - (* foreign key: entity sorted *)
      intros k0 u _. unfold sdulk_P. intros s t2 bt v Hs Ht Hb Hv.
      exfalso.
      pose proof Hs as Hs0.
      cbn [kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e1 [e2 [-> ->]]].
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L; [|discriminate Hs] end.
      lazymatch type of Hs with context [if ?c then _ else _] =>
        destruct c; [|discriminate Hs] end.
      injection Hs as <-.
      exact (sdulk_no_entity _ e2 t2 bt v
               (Proofs.sd_univ_lits_entity.sdule_ent_sort Vd Tyd Symd Fk1d Att1d
                  (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) Objd En1d
                  (inst_collage P) lv [] _ e2 Hs0) Ht Hb Hv).
    - (* generator: entity sorted *)
      intros g. unfold sdulk_P. intros s t2 bt v Hs Ht Hb Hv.
      exfalso.
      pose proof Hs as Hs0.
      cbn [kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e [-> ->]].
      injection Hs as <-.
      exact (sdulk_no_entity _ e t2 bt v
               (Proofs.sd_univ_lits_entity.sdule_ent_sort Vd Tyd Symd Fk1d Att1d
                  (delta_row_eq_dec En1d) (talg_gen_eq_dec Att2d SkJd) Objd En1d
                  (inst_collage P) lv [] _ e Hs0) Ht Hb Hv).
    - (* labelled null *)
      intros y. unfold sdulk_P. intros s t2 bt v Hs Ht Hb Hv.
      cbn [map_trans_term] in Ht. injection Ht as <-.
      pose proof Hs as Hs0.
      cbn [kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      destruct ss; [|discriminate Hs]. injection Hs as ->.
      apply lk_in in E.
      destruct (sdulk_sk_entry (Spec.sigma_types_iff.with_vals (inst_collage P) lv) y [] s E) as [ty [-> Hin]].
      change (In (y, ty) ([] ++ inst_sks P)) in Hin. cbn [app] in Hin.
      destruct (Himg y ty Hin) as [t [Hrep Himy]].
      cbn [tf_apply] in Hb. rewrite Himy in Hb. injection Hb as <-.
      assert (Hvy : v = t_sk y).
      { destruct y as [s0|[x a]].
        - cbn [delta_reprT] in Hrep. injection Hrep as <-.
          cbn [delta_intoY] in Hv. unfold talg_sk_value in Hv.
          destruct (talg_gen_mem Att2d SkJd (inl s0) (talg_sks JA));
            cbn [dl_of_option] in Hv; [|discriminate Hv].
          injection Hv as <-. reflexivity.
        - cbn [delta_reprT] in Hrep.
          destruct (sat_repr JT x) as [r|] eqn:Er;
            cbn [dl_of_option dl_bind] in Hrep; [|discriminate Hrep].
          injection Hrep as <-.
          cbn [delta_intoY] in Hv. rewrite (Hrt x r Er) in Hv.
          cbn [dl_of_option dl_bind] in Hv.
          unfold talg_att_value in Hv.
          destruct (talg_gen_mem Att2d SkJd (inr (x, a)) (talg_sks JA));
            cbn [dl_of_option] in Hv; [|discriminate Hv].
          injection Hv as <-. reflexivity. }
      subst v. cbn [Spec.delta_trans.dt_convert].
      eapply pv_refl; [|exact Hs0].
      intros x0 s1 Hx0. destruct Hx0.
    - (* external value *)
      intros o ty0. unfold sdulk_P. intros s t2 bt v Hs Ht Hb Hv.
      cbn [map_trans_term] in Ht. injection Ht as <-.
      cbn [tf_apply] in Hb. injection Hb as <-.
      cbn [delta_intoY] in Hv. injection Hv as <-.
      cbn [Spec.delta_trans.dt_convert].
      eapply pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
  Qed.
End Core.

Lemma sdul_fds_sk_from : Proofs.sd_univ_lits_fd_iface.sdul_sdus_att ->
  Proofs.sd_univ_lits_fd_iface.sdul_fds_sk.
Proof.
  intro Hgap.
  unfold Proofs.sd_univ_lits_fd_iface.sdul_fds_sk.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg s ty0 bt v Hmt Hb Hv.
  pose proof (Hgap V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg) as Hatt.
  clear Hgap.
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
  assert (Hrt : forall x r, sat_repr JT x = Some r ->
                  talg_nf Fk2_eq_dec GenJ_eq_dec JT r = Some x).
  { intros x r Hrep. unfold sat_repr in Hrep.
    destruct (key_lookup Nat.eq_dec x (sat_rows JT)) as [[e t1]|] eqn:EL;
      [|discriminate].
    injection Hrep as <-.
    apply Proofs.base_saturate.key_lookup_in in EL.
    exact (Proofs.base_saturate_roundtrip.sat_roundtrip _ _ _ _ _ _ _ _ HS _ _ _ EL). }
  (* ---- the counit ---- *)
  destruct (Proofs.sd_counit.sd_counit_ends_proof _ _ _ _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oB dB fuelB M _ _ _ k Hk) as [E1 [Q1 _]].
  rewrite HD in E1. injection E1 as E1.
  rewrite <- E1 in Q1.
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ Q1)) as [HnK HsK].
  assert (Himg : forall y ty, In (y, ty) (inst_sks (dlo_pres D)) ->
    exists t,
      delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj JT
        (t_sk y) = dl_ok t /\
      tf_sk_img (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) (sdo_trans k) y
        = Some t).
  { intros y ty Hy. rewrite <- HsK in Hy.
    exact (Proofs.sd_counit.sd_counit_sk_img_proof _ _ _ _ _ _ _ _ _ _ _ _
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
             En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
             oB dB fuelB M J JT JA k y ty Hk Hy). }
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
                oB dB fuelB M _ _ _ k r e2 Hk Hr2) as [t [Hrep Himg']].
    exists t. split; [exact Himg'|]. exact (Hrt _ _ Hrep). }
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
    destruct (fk_step' (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec)
                java_tys obj_test fk_var M Hwf k0 a0 b0 E)
      as (st' & path' & t2 & Himg' & Ha & Hb2 & Hs).
    rewrite Hm in Himg'. injection Himg' as <- <-.
    destruct (proj1 (Hrows (a0, x) a0 HD) Hr)
      as [_ (en2 & x' & Hen2 & Hx & Er)].
    injection Er as <-.
    rewrite Ha in Hen2. injection Hen2 as <-.
    destruct (pathA obj_test _ path (t_var fk_var) [(fk_var, st)] t2 Hs)
      as [e1 [Hv0 Hpt]].
    destruct (my_hs_var1 obj_test _ fk_var st fk_var (s_en e1) Hv0) as [_ Ee].
    injection Ee as ->.
    pose proof (Proofs.sd_univ_gap_fds_eval_sk.sdue_path_end En2_eq_dec
                  Fk2_eq_dec (map_dst M) path st t2 Hpt) as Hpe.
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
  (* ---- f(s), sigma_M(f)(s), g(s) ---- *)
  pose proof Hsf as Hsf'.
  apply Proofs.sigma_trans.sigma_trans_ok_iff_proof in Hsf'.
  destruct Hsf' as [S1 [_ [Ets _]]].
  destruct (Proofs.sigma_trans.sgtr_pres_names V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec M _ _
              (Proofs.sigma_trans.sgtr_pres_of_ok _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ S1)) as [_ Hs1k].
  assert (HsI : In s (map fst (inst_sks (tf_src f)))).
  { rewrite Efs. apply in_map_iff. exists (s, ty0). split; [reflexivity|].
    exact (maps_to_in _ _ _ Hmt). }
  destruct (Proofs.sigma_trans.sigma_trans_sk_img_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
              Obj_eq_dec oA dA fuelA oB dB fuelB M f sf s Hsf HsI)
    as [w [w1 [Hfw [Htrw Hsfs]]]].
  destruct (Proofs.base_transform_id_comp.tf_comp_images_proof
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hg)
    as [_ [_ [_ Hcs]]].
  assert (Hks : Spec.base_term_type.has_key
                  (inst_sks (tf_src (sto_trans sf))) s).
  { rewrite Ets, Hs1k, Efs. exists ty0. exact (maps_to_in _ _ _ Hmt). }
  destruct (Hcs s Hks) as [v1 [w2 [Hv1 [Hw2 Hgs]]]].
  rewrite Hsfs in Hv1. injection Hv1 as <-.
  rewrite Hb in Hgs. injection Hgs as <-.
  (* ---- the sort of f(s) ---- *)
  destruct Hf as (_ & _ & _ & Hfs & _).
  assert (Hsw0 : Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec
                   Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                   (delta_row_eq_dec En1_eq_dec)
                   (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                   Obj_eq_dec En1_eq_dec (dlo_pres D) [] w
                 = Some (inl ty0)).
  { pose proof (Hfs s ty0 w) as H0. rewrite Efs, Efd in H0.
    exact (H0 Hmt Hfw). }
  unfold Spec.pi_universal.pu_sort_with in Hsw0.
  rewrite Proofs.declare_monotone.dm_pu_th in Hsw0.
  set (lv := Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
               (dlo_pres D) [] [w]) in *.
  assert (Hsw : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  Obj_eq_dec En1_eq_dec
                  (kb_syms (col_to_kb (Spec.sigma_types_iff.with_vals
                     (inst_collage (dlo_pres D)) lv))) [] w
                = Some (inl ty0)) by exact Hsw0.
  pose proof (sdulk_core (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              (JA := JA)
              lv HsP HgP Hfst Hgen Hfk Himg Hrt Hatt w) as Hc.
  unfold sdulk_P in Hc.
  pose proof (Hc (inl ty0) w1 bt v Hsw Htrw Hw2 Hv) as Hpv.
  exists w. split; [exact Hfw|].
  unfold Spec.pi_universal.pu_eq_with.
  rewrite Proofs.declare_monotone.dm_pu_th.
  apply (Proofs.declare_monotone.declare_monotone_provable_proof
           V Ty En1 Sym Fk1 Att1 (delta_row En1) (talg_gen SkJ Att2) Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
           (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
           Obj_eq_dec En1_eq_dec
           (inst_collage (dlo_pres D)) lv
           (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec
              (dlo_pres D) []
              [Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v;
               w]) [] _ w).
  - subst lv. unfold Spec.declare_monotone.dm_declared. rewrite !app_nil_l.
    intros x Hx. unfold Spec.pi_universal.pu_term_values in *.
    apply filter_In in Hx. destruct Hx as [Hx Hf'].
    apply filter_In. split; [|exact Hf'].
    apply in_flat_map in Hx. destruct Hx as [t [Ht Hx]].
    apply in_flat_map. exists t. split; [|exact Hx].
    destruct Ht as [<-|[]]. right. left. reflexivity.
  - apply pv_symm. exact Hpv.
Qed.

Print Assumptions sdul_fds_sk_from.
