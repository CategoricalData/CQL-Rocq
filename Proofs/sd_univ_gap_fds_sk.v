(* Gap sdu_fds_sk of Proofs/sd_univ_gap_fd_same.v (piece sd-universal).

   g = sigma_M(f); counit(J).  For a labelled null s of I with
   f(s) = w, g(s) = counit(sigma_M(w)).  If J's type algebra reads g(s)
   as v, then v (cast to a D-term) is provably w in D = delta_M(J).
   By induction on the D-term w:
   - entity-sorted subterms cannot occur (sd_univ_gap_fds_eval_sk's
     sdue_main: their images have a row as normal form, so intoY stops
     on them);
   - an external value and a typeside symbol go through unchanged
     (congruence);
   - a labelled null y of D (a generator of J's type algebra) goes to
     J's representative of y, which intoY reads back as y;
   - an attribute a applied to an entity term u: the named gap
     sdus_att below.
   Helpers carry the prefix sdus_. *)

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

Lemma sdus_sk_entry {V Ty En Sym Fk Att Gen Sk Obj : Type}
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

  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation tmD2 := (term V Ty Sym Fk2 Att2 (delta_row En1)
                               (talg_gen SkJ Att2) Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation ksP :=
    (kb_sort Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d
       (kb_syms (col_to_kb (inst_collage P))) []).
  Local Abbreviation PV :=
    (pres_provable Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d SkJd) Objd En1d P).
  Local Abbreviation TH := (col_theory (inst_collage P)).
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
    ksP (t_att a u) = Some s ->
    MT (t_att a u) = tr_ok t2 -> KA t2 = inl bt -> IY bt = dl_ok v ->
    PV (t_att a u) (DC v).

  (* List versions of the inner fixpoints. *)
  Fixpoint sdus_mt_list (l : list tmD) : sum (list tmD2) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match MT x with
        | tr_err e => inr e
        | tr_ok r =>
            match sdus_mt_list l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Fixpoint sdus_tf_list (xs : list tmD2)
      : sum (list tm2) (tf_missing (delta_row En1) (talg_gen SkJ Att2)) :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match KA x with
        | inr e => inr e
        | inl y =>
            match sdus_tf_list xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Fixpoint sdus_iy_list (ts : list tm2)
      : delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj (list ttm) :=
    match ts with
    | [] => dl_ok []
    | u :: us =>
        dl_bind (IY u) (fun u' =>
          dl_bind (sdus_iy_list us) (fun us' => dl_ok (u' :: us')))
    end.

  Lemma sdus_mt_sym f (args : list tmD) t2 :
    MT (t_sym f args) = tr_ok t2 ->
    exists rs, sdus_mt_list args = inl rs /\ t2 = t_sym f rs.
  Proof.
    intro H. cbn [map_trans_term] in H.
    lazymatch type of H with context [match ?X with _ => _ end] =>
      replace X with (sdus_mt_list args) in H end.
    - destruct (sdus_mt_list args) as [rs|e]; [|discriminate H].
      injection H as <-. exists rs. split; reflexivity.
    - clear H. first [reflexivity
          | induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdus_tf_sym f (us : list tmD2) bt :
    KA (t_sym f us) = inl bt ->
    exists bs, sdus_tf_list us = inl bs /\ bt = t_sym f bs.
  Proof.
    intro H. cbn [tf_apply] in H.
    lazymatch type of H with context [match ?X with _ => _ end] =>
      replace X with (sdus_tf_list us) in H end.
    - destruct (sdus_tf_list us) as [bs|e]; [|discriminate H].
      injection H as <-. exists bs. split; reflexivity.
    - clear H. first [reflexivity
          | induction us as [|a us IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  Lemma sdus_iy_sym f (bs : list tm2) v :
    IY (t_sym f bs) = dl_ok v ->
    exists vs, sdus_iy_list bs = dl_ok vs /\ v = t_sym f vs.
  Proof.
    intro H.
    assert (E : IY (t_sym f bs) =
                dl_bind (sdus_iy_list bs) (fun a => dl_ok (t_sym f a))).
    { cbn [delta_intoY].
      first [reflexivity
            | f_equal; induction bs as [|a bs IH];
              [reflexivity|cbn; rewrite IH; reflexivity]]. }
    rewrite E in H. clear E.
    destruct (sdus_iy_list bs) as [vs|w]; cbn [dl_bind] in H; [|discriminate H].
    injection H as <-. exists vs. split; reflexivity.
  Qed.

  Lemma sdus_dc_sym f (args : list ttm) :
    DC (t_sym f args) = t_sym f (map DC args).
  Proof.
    cbn [Spec.delta_trans.dt_convert].
    first [reflexivity
          | f_equal; induction args as [|a args IH];
            [reflexivity|cbn; rewrite IH; reflexivity]].
  Qed.

  (* Entity-sorted terms have no value in J's type algebra. *)
  Lemma sdus_no_entity w e t2 bt v :
    ksP w = Some (inr e) -> MT w = tr_ok t2 -> KA t2 = inl bt ->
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

  Definition sdus_P (w : tmD) : Prop :=
    forall s t2 bt v, ksP w = Some s -> MT w = tr_ok t2 -> KA t2 = inl bt ->
      IY bt = dl_ok v -> PV w (DC v).

  Lemma sdus_list (args : list tmD) : forall rs bs vs,
    Forall sdus_P args ->
    (forall a, In a args -> exists s', ksP a = Some s') ->
    sdus_mt_list args = inl rs -> sdus_tf_list rs = inl bs ->
    sdus_iy_list bs = dl_ok vs ->
    provable_args Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
      (talg_gen_eq_dec Att2d SkJd) Objd En1d TH [] args (map DC vs).
  Proof.
    induction args as [|a args IH]; intros rs bs vs HF Hsa Hr Hb Hv.
    - cbn in Hr. injection Hr as <-. cbn in Hb. injection Hb as <-.
      cbn in Hv. injection Hv as <-. apply pa_nil.
    - cbn [sdus_mt_list] in Hr.
      destruct (MT a) as [ra|ea] eqn:Ea; [|discriminate Hr].
      destruct (sdus_mt_list args) as [rs'|ea] eqn:Eas; [|discriminate Hr].
      injection Hr as <-.
      cbn [sdus_tf_list] in Hb.
      destruct (KA ra) as [ba|ea] eqn:Eb; [|discriminate Hb].
      destruct (sdus_tf_list rs') as [bs'|ea] eqn:Ebs; [|discriminate Hb].
      injection Hb as <-.
      cbn [sdus_iy_list] in Hv.
      destruct (IY ba) as [va|wa] eqn:Ev; cbn [dl_bind] in Hv; [|discriminate Hv].
      destruct (sdus_iy_list bs') as [vs'|wa] eqn:Evs;
        cbn [dl_bind] in Hv; [|discriminate Hv].
      injection Hv as <-.
      pose proof (Forall_inv HF) as Pa. pose proof (Forall_inv_tail HF) as HFs.
      destruct (Hsa a (or_introl eq_refl)) as [sa Hsa'].
      cbn [map]. apply pa_cons.
      + exact (Pa sa ra ba va Hsa' Ea Eb Ev).
      + exact (IH rs' bs' vs' HFs (fun a' H => Hsa a' (or_intror H)) eq_refl Ebs Evs).
  Qed.

  Lemma sdus_core : forall w, sdus_P w.
  Proof.
    apply Proofs.sd_nat_gap_counit_ty.sdng8_term_ind.
    - (* variable: no sort in the empty context *)
      intros x. unfold sdus_P. intros s t2 bt v Hs _ _ _.
      cbn in Hs. discriminate Hs.
    - (* function symbol *)
      intros f args IHs. unfold sdus_P. intros s t2 bt v Hs Ht Hb Hv.
      destruct (sdus_mt_sym f args t2 Ht) as [rs [Hrs ->]].
      destruct (sdus_tf_sym f rs bt Hb) as [bs [Hbs ->]].
      destruct (sdus_iy_sym f bs v Hv) as [vs [Hvs ->]].
      assert (Hsa : forall a, In a args -> exists s', ksP a = Some s').
      { intros a Ha.
        exact (Proofs.base_decide_sound.ksort_args _ _ _ _ _ _ _ _ _ _ _ _ _ _
                 _ _ _ _ _ _ (t_sym f args) s Hs a Ha). }
      pose proof (sdus_list args rs bs vs IHs Hsa Hrs Hbs Hvs) as Hpa.
      rewrite sdus_dc_sym.
      unfold pres_provable.
      apply (Proofs.base_decide_sound.pv_head_cong _ _ _ _ _ _ _ _ _
               _ _ _ _ _ _ _ _ _ TH (t_sym f args) (t_sym f (map DC vs)) s Hs).
      + reflexivity.
      + eexists. reflexivity.
      + exact Hpa.
    - (* attribute: the named gap *)
      intros a u _. unfold sdus_P. intros s t2 bt v Hs Ht Hb Hv.
      exact (Hatt a u s t2 bt v Hs Ht Hb Hv).
    - (* foreign key: entity sorted *)
      intros k0 u _. unfold sdus_P. intros s t2 bt v Hs Ht Hb Hv.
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
      exact (sdus_no_entity _ e2 t2 bt v Hs0 Ht Hb Hv).
    - (* generator: entity sorted *)
      intros g. unfold sdus_P. intros s t2 bt v Hs Ht Hb Hv.
      exfalso.
      pose proof Hs as Hs0.
      cbn [kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      apply Proofs.base_saturate_correct.sl_shape in E.
      destruct E as [e [-> ->]].
      injection Hs as <-.
      exact (sdus_no_entity _ e t2 bt v Hs0 Ht Hb Hv).
    - (* labelled null *)
      intros y. unfold sdus_P. intros s t2 bt v Hs Ht Hb Hv.
      cbn [map_trans_term] in Ht. injection Ht as <-.
      pose proof Hs as Hs0.
      cbn [kb_sort] in Hs.
      lazymatch type of Hs with context [match ?L with _ => _ end] =>
        destruct L as [[ss r]|] eqn:E; [|discriminate Hs] end.
      destruct ss; [|discriminate Hs]. injection Hs as ->.
      apply lk_in in E.
      destruct (sdus_sk_entry (inst_collage P) y [] s E) as [ty [-> Hin]].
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
      unfold pres_provable.
      eapply pv_refl; [|exact Hs0].
      intros x0 s1 Hx0. destruct Hx0.
    - (* external value *)
      intros o ty0. unfold sdus_P. intros s t2 bt v Hs Ht Hb Hv.
      cbn [map_trans_term] in Ht. injection Ht as <-.
      cbn [tf_apply] in Hb. injection Hb as <-.
      cbn [delta_intoY] in Hv. injection Hv as <-.
      cbn [Spec.delta_trans.dt_convert].
      unfold pres_provable.
      eapply pv_refl; [|exact Hs].
      intros x0 s1 Hx0. destruct Hx0.
  Qed.
End Core.

(* ------------------------------------------------------------------ *)
(* The named gap: the attribute case.  Same binders and premises as    *)
(* Proofs.sd_univ_gap_fd_same.sdu_fds_sk.  For an attribute a of S      *)
(* applied to a D-term u (of D = delta_M(J)): when M's image of a at    *)
(* u, sent through the counit, has value v in J's type algebra, then    *)
(* a(u) is provably v (cast to a D-term) in D.                          *)
(* ------------------------------------------------------------------ *)

Definition sdus_att : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentation of unit(I); delta_M(g):
            delta_M(sigma_M(I)) *)
         (PresDS_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (* equality of the middle presentation of sigma_M(f); counit(J):
            sigma_M(delta_M(J)) *)
         (PresSD_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen SkJ Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ
                    Obj))
         (fuelJ : nat)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(J)) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ
                 Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj)
         (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen Sk
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen SkJ Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S, J one on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* K = delta_M(sigma_M(I)), on the tables and type algebra s1 built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(J)) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
    (* f is a transform I -> delta_M(J) *)
    Spec.base_transform.tf_src f = I ->
    Spec.base_transform.tf_dst f = Spec.delta_inst.dlo_pres D ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec f ->
    forall u k,
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u ->
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k ->
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall a u s t2 bt v,
        Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk1_eq_dec Att1_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
          Obj_eq_dec En1_eq_dec
          (Spec.base_decide_free.kb_syms
             (Spec.base_collage.col_to_kb
                (Spec.base_collage.inst_collage (Spec.delta_inst.dlo_pres D))))
          [] (t_att a u) = Some s ->
        Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M
          (t_att a u) = Spec.base_translate.tr_ok t2 ->
        Spec.base_transform.tf_apply (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
          (Spec.sd_counit.sdo_trans k) t2 = inl bt ->
        Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ
          SkJ Obj Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec JA JT bt
        = Spec.delta_inst.dl_ok v ->
        Spec.base_saturate_correct.pres_provable V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
          Obj_eq_dec En1_eq_dec (Spec.delta_inst.dlo_pres D)
          (t_att a u)
          (Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1 Att2 SkJ Obj v).

(* ------------------------------------------------------------------ *)
(* The reduction.                                                      *)
(* ------------------------------------------------------------------ *)

Lemma sdu_fds_sk_from : sdus_att -> Proofs.sd_univ_gap_fd_same.sdu_fds_sk.
Proof.
  intro Hgap.
  unfold Proofs.sd_univ_gap_fd_same.sdu_fds_sk.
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
  assert (Hsw : kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                  (delta_row_eq_dec En1_eq_dec) (talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
                  Obj_eq_dec En1_eq_dec
                  (kb_syms (col_to_kb (inst_collage (dlo_pres D)))) [] w
                = Some (inl ty0)).
  { pose proof (Hfs s ty0 w) as H0. rewrite Efs, Efd in H0.
    exact (H0 Hmt Hfw). }
  pose proof (sdus_core (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
              (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
              (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec) (GenJd := GenJ_eq_dec)
              (SkJd := SkJ_eq_dec) (Objd := Obj_eq_dec) (kk := sdo_trans k)
              (JA := JA)
              HsP HgP Hfst Hgen Hfk Himg Hrt Hatt w) as Hc.
  unfold sdus_P in Hc.
  pose proof (Hc (inl ty0) w1 bt v Hsw Htrw Hw2 Hv) as Hpv.
  exists w. split; [exact Hfw|].
  unfold pres_provable in *. apply pv_symm. exact Hpv.
Qed.
