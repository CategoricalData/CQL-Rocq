(* Gap G4 of sd-natural: Proofs.sd_gaps.sdg_unit_en.
   For a term t of entity e of I, the unit sends t to a term w that is
   provably equal, in delta_M(sigma_M(I)), to the generator (e, x), x
   the row that sigma_M(I)'s tables give to t translated along M.
   Proof: induction on t (only generators and foreign keys have entity
   sorts in the empty context).  A generator goes to (e, x) itself; a
   foreign key k: a -> b applied to u goes to k(w_u), equal to
   k((a, x_u)) by the induction, which is equal to (b, y) by the
   equation delta_inst wrote for the row (a, x_u) and k.
   Helpers copied from other files carry the prefix sdng4_. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_diverge_guard Spec.sigma_pres
  Spec.sigma_tables Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sd_unit Spec.base_instance_check Spec.sd_natural.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.sigma_pw_trans_sort.
From CqlCoq Require Proofs.sd_gaps Proofs.sigma_sat_presents Proofs.sd_unit
  Proofs.delta_inst_valid Proofs.sd_base.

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
(* List facts.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma sdng4_key_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k :
  key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma sdng4_lk_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  assoc_lookup dec k l = Some v -> In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k' v'] l IH]; cbn; intro H; [discriminate|].
  destruct (dec k k') as [<-|N].
  - injection H as <-. left. reflexivity.
  - right. apply filter_In. split; [exact (IH H)|]. cbn.
    destruct (dec k k') as [E|_]; [contradiction|reflexivity].
Qed.

Lemma sdng4_lk_fst {En X : Type} (dec : forall x y : En * X, {x = y} + {x <> y})
    (l : list ((En * X) * En)) r en :
  (forall r' en', In (r', en') l -> fst r' = en') ->
  In (r, en) l -> assoc_lookup dec r l = Some en.
Proof.
  induction l as [|[r0 e0] l IH]; intros Hf H; [destruct H|].
  cbn. destruct (dec r r0) as [<-|N].
  - rewrite <- (Hf r e0 (or_introl eq_refl)).
    rewrite <- (Hf r en H). reflexivity.
  - destruct H as [E|H]; [injection E as -> ->; contradiction N; reflexivity|].
    apply IH; [intros r' en' H'; apply Hf; right; exact H'|exact H].
Qed.

Lemma sdng4_in_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en r :
  In (x, (en, r)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en, rows_of. apply in_map_iff. exists (x, r).
  split; [reflexivity|]. apply in_map_iff. exists (x, (en, r)).
  split; [reflexivity|]. apply filter_In. split; [exact H|]. cbn.
  destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction N; reflexivity].
Qed.

(* Copied (renamed) from Proofs.delta_pres_obs_eqs.dpo_dl_map_in. *)
Lemma sdng4_dl_map_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) (bs : list B) (x : A) :
  dl_map f l = dl_ok bs -> In x l ->
  exists b, f x = dl_ok b /\ In b bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H Hx; [destruct Hx|].
  simpl in H. destruct (f a) as [b|w] eqn:Ef; [|discriminate].
  destruct (dl_map f l) as [bs'|w] eqn:Em; [|discriminate].
  injection H as <-. destruct Hx as [<-|Hx].
  - exists b. split; [exact Ef|left; reflexivity].
  - destruct (IH bs' eq_refl Hx) as (b' & E & Hb).
    exists b'. split; [exact E|right; exact Hb].
Qed.

(* ------------------------------------------------------------------ *)
(* Following a path in the tables.                                     *)
(* ------------------------------------------------------------------ *)

Lemma sdng4_path_nf {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2d : forall x y : Fk2, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj) (path : list Fk2) :
  forall (t : term V Ty Sym Fk2 Att2 Gen Sk Obj) x y,
    talg_nf Fk2d Gend J t = Some x ->
    delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d J path x
      = dl_ok y ->
    talg_nf Fk2d Gend J (apply_path path t) = Some y.
Proof.
  induction path as [|k p IH]; intros t x y H1 H2; cbn in H2.
  - injection H2 as <-. exact H1.
  - destruct (sat_fk Fk2d J k x) as [z|] eqn:E; [|discriminate].
    change (apply_path (k :: p) t) with (apply_path p (t_fk k t)).
    apply (IH (t_fk k t) z y); [cbn [talg_nf]; rewrite H1; exact E|exact H2].
Qed.

(* ------------------------------------------------------------------ *)
(* What a finished delta_inst gives: its presentation, and for each    *)
(* row and each foreign key out of its entity, the equation written.   *)
(* ------------------------------------------------------------------ *)

Section Delta.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1d : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1d : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1d : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2d : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd : forall x y : Sk, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att2 Obj.

  Lemma sdng4_row_fk r en dd k b :
    delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Vd Tyd Symd En1d Fk1d Att1d Fk2d Att2d Gend Skd Objd M J A r en
      = dl_ok dd ->
    In (k, b) (fks_from En1d Fk1d (map_src M) en) ->
    exists y,
      delta_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk1d Fk2d M J k r
        = dl_ok y
      /\ In (Build_inst_eq (t_fk k (t_gen r)) (t_gen y)) (snd dd).
  Proof.
    intros H Hin. unfold delta_row_data, dl_bind in H.
    destruct (dl_map _ (fks_from _ _ _ _)) as [fks|w] eqn:Hf; [|discriminate].
    destruct (dl_map _ (atts_from _ _ _ _)) as [atts|w] eqn:Ha; [|discriminate].
    injection H as <-. cbn [snd].
    destruct (sdng4_dl_map_in _ _ _ (k, b) Hf Hin) as [p [Hp Hpin]].
    cbn beta in Hp.
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hp) as [y [Hy H1]].
    cbn beta in H1. injection H1 as <-.
    exists y. split; [exact Hy|].
    apply in_or_app. left. apply in_flat_map. exists (k, y).
    split; [exact Hpin|].
    cbn [fst snd]. unfold delta_eq_if, delta_term_eqb. cbn [term_eqb].
    left. reflexivity.
  Qed.

  Lemma sdng4_delta_pres out :
    delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M J A
      = dl_ok out ->
    inst_sch (dlo_pres out) = map_src M
    /\ inst_gens (dlo_pres out) = dlo_rows out
    /\ (forall r en, In (r, en) (dlo_rows out) ->
          exists dd,
            delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd Tyd Symd En1d Fk1d Att1d Fk2d Att2d Gend Skd Objd M J A r en
              = dl_ok dd
            /\ (forall q, In q (snd dd) -> In q (inst_eqs (dlo_pres out)))).
  Proof.
    intro H0.
    unfold Spec.delta_inst.delta_inst, dl_bind in H0.
    unfold Spec.delta_inst.delta_rows, dl_bind in H0.
    destruct (dl_map _ (Spec.base_schema.sch_ens _)) as [ls|w]; [|discriminate].
    destruct (dl_map _ (concat ls)) as [data|w] eqn:Hd; [|discriminate].
    destruct (dl_map _ (talg_eqs A)) as [e1|w] eqn:He; [|discriminate].
    destruct (dl_map _ (talg_sks A)) as [e2|w] eqn:Hs; [|discriminate].
    cbv zeta in H0. injection H0 as <-.
    cbn [dlo_pres dlo_rows inst_sch inst_gens inst_eqs].
    split; [reflexivity|]. split; [reflexivity|].
    intros r en Hr.
    destruct (sdng4_dl_map_in _ _ _ (r, en) Hd Hr) as [dd [Hdd Hin]].
    exists dd. split; [exact Hdd|].
    intros q Hq. apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. exists dd. split; assumption.
  Qed.
End Delta.

(* ------------------------------------------------------------------ *)
(* The induction on the term, from the facts it needs.                 *)
(* ------------------------------------------------------------------ *)

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.
  Context {Tyd : forall x y : Ty, {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd : forall x y : Sk, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj}.
  Context {J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj}.
  Context {P : inst_pres V Ty En1 Sym Fk1 Att1 (delta_row En1)
                 (talg_gen Sk Att2) Obj}.
  Context {T : transform V Ty En1 Sym Fk1 Att1 Gen Sk (delta_row En1)
                 (talg_gen Sk Att2) Obj}.
  Context {rows : list (delta_row En1 * En1)}.

  Local Abbreviation ksI :=
    (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
       (kb_syms (col_to_kb (inst_collage I))) []).
  Local Abbreviation ksP :=
    (kb_sort Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d Skd) Objd En1d
       (kb_syms (col_to_kb (inst_collage P))) []).
  Local Abbreviation PV :=
    (pres_provable Vd Tyd Symd Fk1d Att1d (delta_row_eq_dec En1d)
       (talg_gen_eq_dec Att2d Skd) Objd En1d P).
  Local Abbreviation ens := (sch_ens (map_src M)).

  Variable HsI : inst_sch I = map_src M.
  Variable HsP : inst_sch P = map_src M.
  Variable HgP : inst_gens P = rows.
  Variable Hfst : forall r en, In (r, en) rows -> fst r = en.
  Variable Hgen_ens : forall g e,
    assoc_lookup Gend g (inst_gens I) = Some e -> In e ens.
  Variable Hfkt : forall k a b,
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) -> In b ens.
  Variable Hgen : forall g e,
    assoc_lookup Gend g (inst_gens I) = Some e ->
    exists x, sat_gen Fk2d Gend J g = Some x
      /\ tf_gen_img Gend T g = Some (t_gen (e, x)).
  Variable Hrow : forall u s t',
    ksI u = Some (inr s) -> In s ens ->
    map_trans_term Vd Fk1d Att1d M u = tr_ok t' ->
    exists x, talg_nf Fk2d Gend J t' = Some x /\ In ((s, x), s) rows.
  Variable Hfk : forall a x k b,
    In ((a, x), a) rows ->
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
    exists st path y, map_fk_img Fk1d M k = Some (st, path)
      /\ delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d J
           path x = dl_ok y
      /\ In (Build_inst_eq (t_fk k (t_gen (a, x))) (t_gen (b, y)))
            (inst_eqs P).

  Lemma sdng4_gen_sort r en : In (r, en) rows -> ksP (t_gen r) = Some (inr en).
  Proof.
    intro H. cbn [kb_sort]. rewrite ks_gen.
    assert (E : assoc_lookup (delta_row_eq_dec En1d) r
                  (col_gens (inst_collage P)) = Some en).
    { change (assoc_lookup (delta_row_eq_dec En1d) r (inst_gens P) = Some en).
      rewrite HgP. exact (sdng4_lk_fst _ rows r en Hfst H). }
    rewrite E. reflexivity.
  Qed.

  Lemma sdng4_fk_sort k a b w :
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
    ksP w = Some (inr a) -> ksP (t_fk k w) = Some (inr b).
  Proof.
    intros E H. eapply ksort_fk_intro; [|exact H].
    rewrite ks_fk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite HsP, E. reflexivity.
  Qed.

  Lemma sdng4_main : forall u s,
    ksI u = Some (inr s) ->
    In s ens /\
    exists w t' x,
      tf_apply Gend Skd T u = inl w
      /\ map_trans_term Vd Fk1d Att1d M u = tr_ok t'
      /\ talg_nf Fk2d Gend J t' = Some x
      /\ ksP w = Some (inr s)
      /\ PV w (t_gen (s, x)).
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
      destruct (assoc_lookup Fk1d k (col_fks (inst_collage I))) as [[a b]|] eqn:E;
        [|discriminate].
      assert (Ha : s0 = inr a) by (inversion H1; reflexivity).
      assert (Hb : b = s) by (inversion H1; reflexivity).
      subst s0. subst s.
      change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)) in E.
      rewrite HsI in E.
      destruct (IH a H2) as [Ha' (w0 & t0 & x0 & Htf0 & Htr0 & Hnf0 & Hks0 & Hpv0)].
      destruct (Hrow arg a t0 H2 Ha' Htr0) as [x1 [Hnf1 Hr1]].
      rewrite Hnf0 in Hnf1. injection Hnf1 as <-.
      destruct (Hfk a x0 k b Hr1 E) as (st & path & y & Himg & Hpath & Heq).
      assert (Htr : map_trans_term Vd Fk1d Att1d M (t_fk k arg)
                    = tr_ok (apply_path path t0)).
      { cbn [map_trans_term]. rewrite Htr0, Himg. reflexivity. }
      assert (Hy : talg_nf Fk2d Gend J (apply_path path t0) = Some y)
        by exact (sdng4_path_nf Fk2d Gend J path t0 x0 y Hnf0 Hpath).
      pose proof (Hfkt k a b E) as Hs.
      destruct (Hrow (t_fk k arg) b _ H0 Hs Htr) as [y' [Hy' Hrb]].
      rewrite Hy in Hy'. injection Hy' as <-.
      split; [exact Hs|].
      exists (t_fk k w0), (apply_path path t0), y.
      split; [cbn [tf_apply]; rewrite Htf0; reflexivity|].
      split; [exact Htr|]. split; [exact Hy|].
      split; [exact (sdng4_fk_sort k a b w0 E Hks0)|].
      unfold pres_provable.
      apply pv_trans with (t' := t_fk k (t_gen (a, x0))).
      + apply pv_fk with (s := inr b).
        * exact Hpv0.
        * exact (sdng4_fk_sort k a b w0 E Hks0).
        * exact (sdng4_fk_sort k a b _ E (sdng4_gen_sort _ _ Hr1)).
      + apply pv_ax with (s := inr b).
        * unfold col_theory, col_to_kb. cbn [kb_eqs].
          apply in_map_iff.
          exists (inst_eq_to_col (Build_inst_eq (t_fk k (t_gen (a, x0)))
                                                (t_gen (b, y)))).
          split; [reflexivity|].
          unfold inst_collage. cbn zeta. cbn [col_eqs].
          apply in_or_app. right. apply in_map. exact Heq.
        * intros ? ? [].
        * exact (sdng4_fk_sort k a b _ E (sdng4_gen_sort _ _ Hr1)).
        * exact (sdng4_gen_sort _ _ Hrb).
    - pose proof H as H0.
      cbn [kb_sort] in H. rewrite ks_gen in H.
      destruct (assoc_lookup Gend g (col_gens (inst_collage I))) as [e|] eqn:E;
        [|discriminate].
      assert (Hes : e = s) by (cbn in H; inversion H; reflexivity). subst e.
      assert (E' : assoc_lookup Gend g (inst_gens I) = Some s) by exact E.
      pose proof (Hgen_ens g s E') as Hs.
      destruct (Hgen g s E') as [x [Hsg Himg]].
      destruct (Hrow (t_gen g) s (t_gen g) H0 Hs eq_refl) as [x' [Hnf Hr]].
      cbn [talg_nf] in Hnf. rewrite Hsg in Hnf. injection Hnf as <-.
      split; [exact Hs|].
      exists (t_gen (s, x)), (t_gen g), x.
      split; [cbn [tf_apply]; rewrite Himg; reflexivity|].
      split; [reflexivity|].
      split; [cbn [talg_nf]; exact Hsg|].
      split; [exact (sdng4_gen_sort _ _ Hr)|].
      unfold pres_provable. apply pv_refl with (s := inr s).
      + intros ? ? [].
      + exact (sdng4_gen_sort _ _ Hr).
    - exfalso. cbn [kb_sort] in H.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_sk Ty Sym Fk1 Att1 Gen Sk Obj sk)
        (kb_syms (col_to_kb (inst_collage I)))) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as H.
      apply lk_in in E. subst r.
      destruct (mem_inr _ _ _ _ E) as [[g E1]|[k E1]]; discriminate.
    - exfalso. apply ksort_obj_inv in H. apply lk_in in H.
      destruct (mem_inr _ _ _ _ H) as [[g E]|[k E]]; discriminate.
  Qed.
End Main.

(* ------------------------------------------------------------------ *)
(* The gap.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma sdg_unit_en_proof : Proofs.sd_gaps.sdg_unit_en.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
    java_tys obj_test fk_var dv d fuel M I u e t Hmok Hresp Hinst Hdec Hsdu Hpe.
  destruct Hmok as (_ & _ & _ & Hwf).
  destruct Hinst as [HsI Hiwf].
  (* What sd_unit ran. *)
  assert (Hst :
    sigma_tables Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
      dv d fuel M I = sgt_ok (sdu_out_sigma u)
    /\ delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
         Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd M
         (sgt_out_tables (sdu_out_sigma u)) (sgt_out_talg (sdu_out_sigma u))
       = dl_ok (sdu_out_delta u)).
  { clear - Hsdu. unfold sd_unit in Hsdu.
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
    split; [first [reflexivity|exact E1]|exact E2]. }
  destruct Hst as [Hsgt Hdi].
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I
                = Spec.sigma_pres.sp_ok (sgt_out_pres (sdu_out_sigma u))).
  { clear - Hsgt. unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd En1d Fk1d Att1d M I) as [J|w];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (Proofs.sigma_sat_presents.sigma_sat_presents_proof
              V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
              dv d fuel M I (sdu_out_sigma u) Hdec Hsgt)
    as (_ & _ & EvJ & _).
  destruct (sdng4_delta_pres Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d
              Gend Skd Objd M _ _ _ Hdi) as (HsP & HgP & Hdata).
  pose proof (Proofs.delta_inst_valid.delta_inst_rows_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                M (sgt_out_tables (sdu_out_sigma u))
                (sgt_out_talg (sdu_out_sigma u)) (sdu_out_delta u)) as Hrows.
  (* The facts sdng4_main needs. *)
  assert (Hfst : forall r en, In (r, en) (dlo_rows (sdu_out_delta u)) ->
                   fst r = en).
  { intros r en Hr. apply (proj1 (Hrows r en Hdi)) in Hr.
    destruct Hr as [_ (en2 & x & _ & _ & ->)]. reflexivity. }
  assert (Hgen_ens : forall g e0,
            assoc_lookup Gend g (inst_gens I) = Some e0 ->
            In e0 (sch_ens (map_src M))).
  { intros g e0 E. apply (lk_some Gend) in E. apply maps_to_in in E.
    rewrite <- HsI. exact (proj1 (proj2 (proj2 Hiwf)) g e0 E). }
  assert (Hfkt : forall k a b,
            assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
            In b (sch_ens (map_src M))).
  { intros k a b E.
    destruct (fk_step' (En1d := En1d) (Fk1d := Fk1d)
                java_tys obj_test fk_var M Hwf k a b E)
      as (st & path & t2 & _ & _ & Hb & _).
    unfold map_en_img in Hb. apply (lk_some En1d) in Hb. apply maps_to_in in Hb.
    destruct Hwf as (_ & _ & _ & W4 & _).
    exact (proj2 (W4 b t2 Hb)). }
  assert (Hgen : forall g e0,
            assoc_lookup Gend g (inst_gens I) = Some e0 ->
            exists x, sat_gen Fk2d Gend (sgt_out_tables (sdu_out_sigma u)) g
                        = Some x
              /\ tf_gen_img Gend (sdu_out_trans u) g = Some (t_gen (e0, x))).
  { intros g e0 E.
    destruct (Proofs.sd_unit.sd_unit_gen_img_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd
                dv d fuel M I u g e0 Hsdu) as (_ & _ & Hg).
    exact (Hg (sdng4_lk_first Gend _ g e0 E)). }
  assert (Hrow : forall u0 s t',
            kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d
              (kb_syms (col_to_kb (inst_collage I))) [] u0 = Some (inr s) ->
            In s (sch_ens (map_src M)) ->
            map_trans_term Vd Fk1d Att1d M u0 = tr_ok t' ->
            exists x, talg_nf Fk2d Gend (sgt_out_tables (sdu_out_sigma u)) t'
                        = Some x
              /\ In ((s, x), s) (dlo_rows (sdu_out_delta u))).
  { intros u0 s t' Hk Hs Htr.
    pose proof Hwf as (_ & _ & _ & _ & _ & _ & W7 & _).
    destruct (has_key_lookup En1d _ _ (W7 s Hs)) as [s2 Hs2].
    destruct (sigma_pw_trans_sort_pres_proof
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Vd En1d Fk1d Att1d Tyd Symd En2d Fk2d Att2d Gend Skd Objd
                java_tys obj_test fk_var M I (sgt_out_pres (sdu_out_sigma u))
                Hwf HsI Hsp s s2 u0 Hs2 Hk) as [u' [Htr' Hpe']].
    rewrite Htr in Htr'. injection Htr' as <-.
    destruct (EvJ s2 t' Hpe') as (x & r & Hnf & Hin & _).
    exists x. split.
    - rewrite Proofs.sd_base.sdb_talg_nf_sat_nf. exact Hnf.
    - apply (proj2 (Hrows (s, x) s Hdi)). split; [exact Hs|].
      exists s2, x. split; [exact Hs2|].
      split; [exact (sdng4_in_sat_en En2d _ _ _ _ Hin)|reflexivity]. }
  assert (Hfk : forall a x k b,
            In ((a, x), a) (dlo_rows (sdu_out_delta u)) ->
            assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
            exists st path y, map_fk_img Fk1d M k = Some (st, path)
              /\ delta_path V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2d
                   (sgt_out_tables (sdu_out_sigma u)) path x = dl_ok y
              /\ In (Build_inst_eq (t_fk k (t_gen (a, x))) (t_gen (b, y)))
                    (inst_eqs (dlo_pres (sdu_out_delta u)))).
  { intros a x k b Hr E.
    destruct (Hdata (a, x) a Hr) as (dd & Hdd & Hsub).
    assert (Hkin : In (k, b) (fks_from En1d Fk1d (map_src M) a)).
    { unfold fks_from. apply in_map_iff. exists (k, (a, b)).
      split; [reflexivity|]. apply filter_In.
      split; [exact (sdng4_lk_first Fk1d _ k (a, b) E)|]. cbn.
      destruct (En1d a a) as [_|N]; [reflexivity|contradiction N; reflexivity]. }
    destruct (sdng4_row_fk Vd Tyd Symd En1d Fk1d Att1d Fk2d Att2d Gend Skd Objd
                M _ _ (a, x) a dd k b Hdd Hkin) as [y0 [Hy0 Hin]].
    unfold delta_fk in Hy0.
    destruct (map_fk_img Fk1d M k) as [[st path]|] eqn:Hm; [|discriminate].
    destruct (Proofs.delta_inst_valid.dl_bind_ok _ _ _ Hy0) as [y [Hp H1]].
    rewrite sdng4_key_assoc, E in H1. injection H1 as <-.
    exists st, path, y. split; [reflexivity|]. split; [exact Hp|].
    exact (Hsub _ Hin). }
  destruct (sdng4_main (Vd := Vd) (Tyd := Tyd) (Symd := Symd) (En1d := En1d)
              (Fk1d := Fk1d) (Att1d := Att1d) (Fk2d := Fk2d) (Att2d := Att2d)
              (Gend := Gend) (Skd := Skd) (Objd := Objd) HsI HsP HgP Hfst Hgen_ens Hfkt Hgen Hrow Hfk t e Hpe)
    as [_ (w & t' & x & H1 & H2 & H3 & _ & H5)].
  exists w, t', x. split; [exact H1|]. split; [exact H2|].
  split; [exact H3|]. exact H5.
Qed.
