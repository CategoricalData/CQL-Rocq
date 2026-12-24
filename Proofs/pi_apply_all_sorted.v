(* Proofs for piece pi-apply-all-sorted. Statement: Spec/pi_apply_all_sorted.v
  . Proves pi_apply_all_sorted_proof: pi_apply_all_sorted.
   Helper lemmas (prefix paas_) go above the proof. No axioms.
   Plan: kb_sort over kb_syms_of (inst_collage D) reads the first entry of
   each head (Proofs.sort_with_check_agree's swc_lk_ lemmas); pi_apply_all reads
   first_keys of the same lists, and first_keys entries are first entries;
   D's generators are ((en, x), en) (Proofs.delta_inst_valid.delta_rows_aux),
   so their keys agree; D's nulls' keys agree (delta_null_types_gen (5));
   pi_new keeps only members of its second list. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_collage Spec.base_instance
  Spec.base_saturate Spec.base_talg Spec.base_term_type Spec.pi_apply_all_sorted.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound Spec.base_sig Spec.base_typeside
  Spec.base_saturate_correct Spec.delta_inst Spec.pi_inst Spec.delta_null_types.
From CqlCoq Require Proofs.delta_null_types Proofs.sort_with_check_agree
  Proofs.delta_inst_valid.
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
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.

(* ------------------------------------------------------------------ *)
(* List facts.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma paas_al_agree {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) k v :
  keys_agree l -> In (k, v) l -> assoc_lookup dec k l = Some v.
Proof.
  intros HK Hin.
  assert (Hex : forall l', (forall p, In p l' -> In p l) -> In (k, v) l' ->
                 exists v', assoc_lookup dec k l' = Some v' /\ In (k, v') l).
  { induction l' as [|[k' v'] l' IH]; simpl; intros Hs Hi; [contradiction|].
    destruct (dec k k') as [E|E].
    - subst k'. exists v'. split; [reflexivity|]. apply Hs. left. reflexivity.
    - destruct Hi as [Hi|Hi]; [injection Hi as E1 _; congruence|].
      apply IH; [intros p Hp; apply Hs; right; exact Hp|exact Hi]. }
  destruct (Hex l (fun p H => H) Hin) as (v' & E & Hv').
  rewrite E. f_equal. exact (HK k v' v Hv' Hin).
Qed.

Lemma paas_fk_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) k v :
  In (k, v) (first_keys dec l) -> assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [contradiction|].
  destruct H as [H|H].
  - injection H as E1 E2. subst k' v'. destruct (dec k k) as [_|E]; [reflexivity|congruence].
  - apply filter_In in H. destruct H as [H1 H2]. simpl in H2.
    destruct (dec k k') as [E|E]; [discriminate|]. exact (IH H1).
Qed.

Lemma paas_fk_sl {Ty Sym : Type} (dec : forall x y : Sym, {x = y} + {x <> y})
  (l : list (Sym * (list Ty * Ty))) k v :
  In (k, v) (first_keys dec l) -> Spec.base_sig.sym_lookup Ty Sym dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [contradiction|].
  destruct H as [H|H].
  - injection H as E1 E2. subst k' v'. destruct (dec k k) as [_|E]; [reflexivity|congruence].
  - apply filter_In in H. destruct H as [H1 H2]. simpl in H2.
    destruct (dec k k') as [E|E]; [discriminate|]. exact (IH H1).
Qed.

(* ------------------------------------------------------------------ *)
(* Delta's generators are ((en, x), en).                                *)
(* ------------------------------------------------------------------ *)

Lemma paas_delta_gens {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  M J A DO :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
    = Spec.delta_inst.dl_ok DO ->
  forall r en, In (r, en) (inst_gens (Spec.delta_inst.dlo_pres DO)) -> fst r = en.
Proof.
  intro H.
  unfold Spec.delta_inst.delta_inst, Spec.delta_inst.dl_bind in H.
  destruct (Spec.delta_inst.delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M J)
    as [rows|w] eqn:HR; [|discriminate].
  destruct (Spec.delta_inst.dl_map _ rows) as [data|w]; [|discriminate].
  destruct (Spec.delta_inst.dl_map _ (talg_eqs A)) as [e1|w]; [|discriminate].
  destruct (Spec.delta_inst.dl_map _ (talg_sks A)) as [e2|w]; [|discriminate].
  injection H as <-. simpl. intros r en Hin.
  unfold Spec.delta_inst.delta_rows, Spec.delta_inst.dl_bind in HR.
  destruct (Spec.delta_inst.dl_map _ _) as [lss|w] eqn:HM; [|discriminate].
  injection HR as <-.
  apply (proj1 (Proofs.delta_inst_valid.delta_rows_aux V Ty Sym En1 Fk1 Att1 En2 Fk2
           Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
           Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec M J _ lss HM r en)) in Hin.
  destruct Hin as [_ (en2 & x & _ & _ & ->)]. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* One step of the search, on any presentation D whose generators'     *)
(* keys agree.                                                          *)
(* ------------------------------------------------------------------ *)

Section Step.
  Variables V Ty Sym En1 Fk1 Att1 Att2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation yg := (talg_gen Empty_set Att2).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 row yg Obj).
  Local Abbreviation srt := (Ty + En1)%type.
  Local Abbreviation Rd := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
  Local Abbreviation Yd := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk1_eq_dec Att1_eq_dec Rd Yd Obj_eq_dec En1_eq_dec).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1
     row yg Obj Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Rd Yd Obj_eq_dec).
  Local Abbreviation seqb := (Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec).

  Variable D : inst_pres V Ty En1 Sym Fk1 Att1 row yg Obj.
  Local Abbreviation syms := (kb_syms_of (inst_collage D)).

  Definition paas_ok (l : list (tm * srt)) : Prop :=
    forall p, In p l -> ks syms [] (fst p) = Some (snd p).

  Lemma paas_seqb_true (a b : srt) : seqb a b = true -> a = b.
  Proof.
    destruct a, b; simpl; try discriminate;
      repeat match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  Lemma paas_srt_refl (a : srt) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec a a = true.
  Proof.
    destruct a as [x|x]; simpl;
      [destruct (Ty_eq_dec x x)|destruct (En1_eq_dec x x)]; congruence.
  Qed.

  Lemma paas_args (l : list (tm * srt)) tys us :
    In us (Spec.pi_inst.pi_args V Ty Sym En1 Fk1 Att1 Att2 Obj Ty_eq_dec En1_eq_dec
             l tys) ->
    Forall2 (fun u ty => In (u, inl ty) l) us tys.
  Proof.
    revert us. induction tys as [|ty tys IH]; simpl; intros us H.
    - destruct H as [<-|[]]. constructor.
    - apply in_flat_map in H. destruct H as (p & Hp & H).
      destruct (seqb (snd p) (inl ty)) eqn:E; [|contradiction].
      apply paas_seqb_true in E.
      apply in_map_iff in H. destruct H as (r & <- & Hr).
      constructor; [|exact (IH r Hr)].
      destruct p as [u so]. simpl in E |- *. subst so. exact Hp.
  Qed.

  Lemma paas_args_ok (l : list (tm * srt)) us tys :
    paas_ok l ->
    Forall2 (fun u ty => In (u, inl ty) l) us tys ->
    Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec En1_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Rd Yd Obj_eq_dec syms [] us (map inl tys)
    = true.
  Proof.
    intros Hl HF. induction HF as [|u ty us tys Hu HF IH]; [reflexivity|].
    cbn [Proofs.sort_with_check_agree.swc_args_ok map].
    pose proof (Hl _ Hu) as EU; simpl in EU; rewrite EU. cbv beta iota.
    rewrite paas_srt_refl. exact IH.
  Qed.

  Lemma paas_step (l : list (tm * srt)) :
    keys_agree (inst_gens D) ->
    paas_ok l ->
    paas_ok (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj
               Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec D l).
  Proof.
    intros HG Hl p Hp.
    unfold Spec.pi_inst.pi_apply_all in Hp.
    repeat rewrite in_app_iff in Hp.
    destruct Hp as [Hp|[Hp|[Hp|Hp]]].
    - (* generators *)
      apply in_map_iff in Hp. destruct Hp as ([g en] & <- & Hq). simpl.
      change (match lk (h_gen g) syms with
              | Some ([], r) => Some r | _ => None end = Some (inr en)).
      rewrite Proofs.sort_with_check_agree.swc_lk_gen.
      change (col_gens (inst_collage D)) with ([] ++ inst_gens D).
      simpl app. rewrite (paas_al_agree Rd _ g en HG Hq). reflexivity.
    - (* foreign keys *)
      apply in_flat_map in Hp. destruct Hp as ([fk [src dst]] & Hk & Hp).
      apply in_flat_map in Hp. destruct Hp as ([u so] & Hu & Hp).
      simpl in Hp. destruct (seqb so (inr src)) eqn:E; [|contradiction].
      apply paas_seqb_true in E. subst so.
      destruct Hp as [<-|[]]. simpl.
      change (match lk (h_fk fk) syms with
              | Some ([s], r) =>
                  match ks syms [] u with
                  | Some s' => if Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec s s'
                               then Some r else None
                  | None => None
                  end
              | _ => None end = Some (inr dst)).
      rewrite Proofs.sort_with_check_agree.swc_lk_fk.
      change (col_fks (inst_collage D)) with (sch_fks (inst_sch D)).
      rewrite (paas_fk_al Fk1_eq_dec _ fk (src, dst) Hk). cbn [option_map fst snd].
      pose proof (Hl _ Hu) as EU; simpl in EU; rewrite EU. cbv beta iota. rewrite paas_srt_refl. reflexivity.
    - (* attributes *)
      apply in_flat_map in Hp. destruct Hp as ([att [src ty]] & Hk & Hp).
      apply in_flat_map in Hp. destruct Hp as ([u so] & Hu & Hp).
      simpl in Hp. destruct (seqb so (inr src)) eqn:E; [|contradiction].
      apply paas_seqb_true in E. subst so.
      destruct Hp as [<-|[]]. simpl.
      change (match lk (h_att att) syms with
              | Some ([s], r) =>
                  match ks syms [] u with
                  | Some s' => if Spec.base_decide_cong.srt_eqb Ty_eq_dec En1_eq_dec s s'
                               then Some r else None
                  | None => None
                  end
              | _ => None end = Some (inl ty)).
      rewrite Proofs.sort_with_check_agree.swc_lk_att.
      change (col_atts (inst_collage D)) with (sch_atts (inst_sch D)).
      rewrite (paas_fk_al Att1_eq_dec _ att (src, ty) Hk). cbn [option_map fst snd].
      pose proof (Hl _ Hu) as EU; simpl in EU; rewrite EU. cbv beta iota. rewrite paas_srt_refl. reflexivity.
    - (* typeside symbols *)
      apply in_flat_map in Hp. destruct Hp as ([f [args ty]] & Hk & Hp).
      simpl in Hp. apply in_map_iff in Hp. destruct Hp as (us & <- & Hus). cbn [fst snd].
      rewrite Proofs.sort_with_check_agree.swc_ks_sym.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym.
      change (col_sig (inst_collage D))
        with (Spec.base_typeside.ts_sig (sch_ts (inst_sch D))).
      rewrite (paas_fk_sl Sym_eq_dec _ f (args, ty) Hk). simpl.
      rewrite (paas_args_ok l us args Hl (paas_args l args us Hus)). reflexivity.
  Qed.

  Lemma paas_new (l ts : list (tm * srt)) p :
    In p (Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec l ts) ->
    In p ts.
  Proof.
    revert l. induction ts as [|q ts IH]; simpl; intros l H; [contradiction|].
    destruct (Spec.pi_inst.pi_tm_mem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fst q) l).
    - right. exact (IH l H).
    - destruct H as [H|H]; [left; exact H|right; exact (IH _ H)].
  Qed.

  Lemma paas_level n :
    keys_agree (inst_gens D) ->
    paas_ok (pas_level V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
               Att1_eq_dec Att2_eq_dec Obj_eq_dec D n).
  Proof.
    intro HG. induction n as [|n IH]; simpl.
    - intros p [].
    - intros p Hp. apply in_app_iff in Hp. destruct Hp as [Hp|Hp]; [exact (IH p Hp)|].
      apply paas_new in Hp. exact (paas_step _ HG IH p Hp).
  Qed.

End Step.

Theorem pi_apply_all_sorted_proof : pi_apply_all_sorted.
Proof.
  unfold pi_apply_all_sorted.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    dY fuel M t YT YA DO HR HA HD.
  set (D := Spec.delta_inst.dlo_pres DO).
  set (th := Spec.base_saturate_correct.col_theory (inst_collage D)).
  assert (HG : keys_agree (inst_gens D)).
  { intros k v1 v2 H1 H2.
    pose proof (paas_delta_gens V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      empty_set_eq_dec Obj_eq_dec M YT YA DO HD) as G.
    rewrite <- (G k v1 H1). exact (G k v2 H2). }
  assert (HS : keys_agree (inst_sks D)).
  { destruct (Proofs.delta_null_types.delta_null_types_gen_proof V Ty Sym En1 Fk1
      Att1 En2 Fk2 Att2 unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec M
      (Spec.base_mapping.map_dst M)
      (inst_collage (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))
      YT YA DO HA HD) as (_ & _ & _ & _ & HK).
    exact HK. }
  assert (P1 : forall g ty, In (g, ty) (inst_sks D) ->
     Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
       (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec En1_eq_dec
       th [] (t_sk g) = Some (inl ty)).
  { intros g ty Hin.
    change (match Spec.base_decide_cong.sym_lookup Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (talg_gen Empty_set Att2) Obj
                 Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                 (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) Obj_eq_dec
                 (h_sk g) (kb_syms_of (inst_collage D)) with
            | Some ([], r) => Some r | _ => None end = Some (inl ty)).
    rewrite Proofs.sort_with_check_agree.swc_lk_sk.
    change (col_sks (inst_collage D)) with ([] ++ inst_sks D).
    simpl app. rewrite (paas_al_agree _ _ g ty HS Hin). reflexivity. }
  split; [exact P1|split].
  - intros l Hl.
    exact (paas_step V Ty Sym En1 Fk1 Att1 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec D l HG Hl).
  - intros n g ty s so Hin Hs Heq.
    apply paas_new in Hs.
    pose proof (paas_step V Ty Sym En1 Fk1 Att1 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec D _ HG
             (paas_level V Ty Sym En1 Fk1 Att1 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec D n HG)
             _ Hs) as Hso.
    simpl in Hso.
    apply paas_seqb_true in Heq. subst so.
    split.
    + intros x s' [].
    + exists (inl ty). split; [exact (P1 g ty Hin)|exact Hso].
Qed.
