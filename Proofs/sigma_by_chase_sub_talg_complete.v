(* Sub-step sbc2_talg_complete (piece sigma-by-chase):
   an equality of readings in the type algebra of saturated tables is a
   provable value equality of the presentation Q (with literals).

   Route (a read-back argument, as in
   Proofs/sigma_talg_presents_repr_fbwd.v): a type-algebra term is read
   back into Q's terms (tc_bk): a labelled null inl s is the null s, a
   cell inr (x, a) is the attribute a of the representative of row x.
   Every derivation of the type algebra's theory (with literals L) reads
   back to a derivation of Q's collage theory (with the same L), and
   each value term t is provably equal in Q to the read-back of its
   translation.  No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_typeside
  Spec.sigma_tables Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Import Proofs.base_term Proofs.base_decide_sound
  Proofs.map_trans_respects_tables
  Proofs.sigma_talg_presents_repr_tot Proofs.sigma_talg_presents_repr_back.
From CqlCoq Require Spec.base_saturate_correct Spec.sigma_pointwise
  Spec.base_schema_check Spec.base_instance_check
  Proofs.base_schema_check Proofs.base_instance_check
  Proofs.sigma_types_iff_base Proofs.sigma_types_commute_rows.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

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
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1. Symbol tables of a collage theory with literals.            *)
(* ------------------------------------------------------------------ *)

Section TcLk.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation WL := Spec.sigma_pointwise.with_lits.
  Local Abbreviation colth := Spec.base_saturate_correct.col_theory.

  Lemma tc_lk_unique : forall h (l : list (hd * (list srt * srt))) v,
    In (h, v) l -> (forall e, In (h, e) l -> e = v) -> symlook h l = Some v.
  Proof.
    intros h l v; induction l as [|[h' e'] l IH]; intros Hin Hu; [destruct Hin|].
    cbn [sym_lookup]. destruct (heqb h h') eqn:E.
    - apply heqb_eq in E. subst h'. f_equal. apply Hu. left. reflexivity.
    - destruct Hin as [Hin|Hin].
      + injection Hin as E1 _. subst h'. rewrite heqb_refl in E. discriminate.
      + apply IH; [exact Hin|]. intros e0 He0. apply Hu. right. exact He0.
  Qed.

  Lemma tc_in_syms (C : col) (L : list (Obj * Ty)) h e :
    In (h, e) (kb_syms (WL (colth C) L)) ->
    match h with
    | h_obj o ty => e = ([], inl ty) /\ (In (o, ty) (col_objs C) \/ In (o, ty) L)
    | h_sym f => exists d r, e = (map inl d, inl r) /\
                   In (f, (d, r)) (sig_syms (col_sig C))
    | h_fk k => exists a b, e = ([inr a], inr b) /\ In (k, (a, b)) (col_fks C)
    | h_att a => exists en ty, e = ([inr en], inl ty) /\
                   In (a, (en, ty)) (col_atts C)
    | h_gen g => exists en, e = ([], inr en) /\ In (g, en) (col_gens C)
    | h_sk s => exists ty, e = ([], inl ty) /\ In (s, ty) (col_sks C)
    end.
  Proof.
    intros H. unfold Spec.sigma_pointwise.with_lits,
      Spec.base_saturate_correct.col_theory in H.
    cbn [kb_syms col_to_kb] in H.
    unfold kb_syms_of in H. rewrite !in_app_iff in H.
    destruct H as [[H|[H|[H|[H|[H|H]]]]]|H];
      apply in_map_iff in H; destruct H as [p [Ep Hp]];
      injection Ep as Eh Ee; subst h e.
    - destruct p as [o ty]. split; [reflexivity|]. left. exact Hp.
    - destruct p as [f [d r]]. exists d, r. split; [reflexivity|exact Hp].
    - destruct p as [k [a b]]. exists a, b. split; [reflexivity|exact Hp].
    - destruct p as [a [en ty]]. exists en, ty. split; [reflexivity|exact Hp].
    - destruct p as [g en]. exists en. split; [reflexivity|exact Hp].
    - destruct p as [s ty]. exists ty. split; [reflexivity|exact Hp].
    - destruct p as [o ty]. split; [reflexivity|]. right. exact Hp.
  Qed.

  Lemma tc_lk_att (C : col) L a en ty :
    keys_agree (col_atts C) -> In (a, (en, ty)) (col_atts C) ->
    symlook (h_att a) (kb_syms (WL (colth C) L)) = Some ([inr en], inl ty).
  Proof.
    intros Hk H. apply tc_lk_unique.
    - unfold Spec.sigma_pointwise.with_lits,
        Spec.base_saturate_correct.col_theory.
      cbn [kb_syms col_to_kb]. unfold kb_syms_of.
      apply in_or_app. left.
      do 3 (apply in_or_app; right). apply in_or_app. left.
      unfold kb_att_entries. apply in_map_iff. exists (a, (en, ty)).
      split; [reflexivity|exact H].
    - intros e He. apply tc_in_syms in He. destruct He as [en' [ty' [-> H']]].
      pose proof (Hk _ _ _ H' H) as E. injection E as -> ->. reflexivity.
  Qed.

  Lemma tc_lk_fk (C : col) L k a b :
    keys_agree (col_fks C) -> In (k, (a, b)) (col_fks C) ->
    symlook (h_fk k) (kb_syms (WL (colth C) L)) = Some ([inr a], inr b).
  Proof.
    intros Hk H. apply tc_lk_unique.
    - unfold Spec.sigma_pointwise.with_lits,
        Spec.base_saturate_correct.col_theory.
      cbn [kb_syms col_to_kb]. unfold kb_syms_of.
      apply in_or_app. left.
      do 2 (apply in_or_app; right). apply in_or_app. left.
      unfold kb_fk_entries. apply in_map_iff. exists (k, (a, b)).
      split; [reflexivity|exact H].
    - intros e He. apply tc_in_syms in He. destruct He as [a' [b' [-> H']]].
      pose proof (Hk _ _ _ H' H) as E. injection E as -> ->. reflexivity.
  Qed.

  Lemma tc_lk_gen (C : col) L g en :
    keys_agree (col_gens C) -> In (g, en) (col_gens C) ->
    symlook (h_gen g) (kb_syms (WL (colth C) L)) = Some ([], inr en).
  Proof.
    intros Hk H. apply tc_lk_unique.
    - unfold Spec.sigma_pointwise.with_lits,
        Spec.base_saturate_correct.col_theory.
      cbn [kb_syms col_to_kb]. unfold kb_syms_of.
      apply in_or_app. left.
      do 4 (apply in_or_app; right). apply in_or_app. left.
      unfold kb_gen_entries. apply in_map_iff. exists (g, en).
      split; [reflexivity|exact H].
    - intros e He. apply tc_in_syms in He. destruct He as [en' [-> H']].
      rewrite (Hk _ _ _ H' H). reflexivity.
  Qed.

  Lemma tc_lk_obj (C : col) L o ty :
    In (o, ty) (col_objs C) \/ In (o, ty) L ->
    symlook (h_obj o ty) (kb_syms (WL (colth C) L)) = Some ([], inl ty).
  Proof.
    intros H. apply tc_lk_unique.
    - unfold Spec.sigma_pointwise.with_lits,
        Spec.base_saturate_correct.col_theory.
      cbn [kb_syms col_to_kb]. unfold kb_syms_of.
      destruct H as [H|H].
      + apply in_or_app. left. apply in_or_app. left.
        unfold kb_obj_entries. apply in_map_iff. exists (o, ty).
        split; [reflexivity|exact H].
      + apply in_or_app. right. apply in_map_iff. exists (o, ty).
        split; [reflexivity|exact H].
    - intros e He. apply tc_in_syms in He. destruct He as [-> _]. reflexivity.
  Qed.

  Lemma tc_lk_sym (C : col) L f :
    symlook (h_sym f) (kb_syms (WL (colth C) L)) =
    match assoc_lookup Symd f (sig_syms (col_sig C)) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    unfold Spec.sigma_pointwise.with_lits. cbn [kb_syms]. rewrite lk_app.
    unfold Spec.base_saturate_correct.col_theory. rewrite str_lk_sym_full.
    destruct (assoc_lookup Symd f _) as [[d c]|]; [reflexivity|].
    apply lk_none. intros e He. apply in_map_iff in He.
    destruct He as [p [<- _]]. reflexivity.
  Qed.

  Lemma tc_lk_sk (C : col) L s :
    symlook (h_sk s) (kb_syms (WL (colth C) L)) =
    match assoc_lookup Skd s (col_sks C) with
    | Some ty => Some ([], inl ty)
    | None => None
    end.
  Proof.
    unfold Spec.sigma_pointwise.with_lits. cbn [kb_syms]. rewrite lk_app.
    unfold Spec.base_saturate_correct.col_theory. rewrite str_ks_sk.
    destruct (assoc_lookup Skd s _) as [ty|]; [reflexivity|].
    apply lk_none. intros e He. apply in_map_iff in He.
    destruct He as [p [<- _]]. reflexivity.
  Qed.

  Lemma tc_ks_wl (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L c t s :
    ksort (kb_syms th) c t = Some s -> ksort (kb_syms (WL th L)) c t = Some s.
  Proof.
    apply ksort_mono. intros h e H. unfold Spec.sigma_pointwise.with_lits.
    cbn [kb_syms]. rewrite lk_app, H. reflexivity.
  Qed.

  Lemma tc_nodup_fun {X : Type} (l : list (nat * X)) x a b :
    NoDup (map fst l) -> In (x, a) l -> In (x, b) l -> a = b.
  Proof.
    induction l as [|[y c] l IH]; intros Hn Ha Hb; [destruct Ha|].
    cbn [map fst] in Hn. inversion Hn as [|? ? Hy Hn']; subst.
    destruct Ha as [Ea|Ha]; destruct Hb as [Eb|Hb].
    - injection Ea as -> ->. injection Eb as ->. reflexivity.
    - injection Ea as -> ->. exfalso. apply Hy. apply in_map_iff.
      exists (x, b). split; [reflexivity|exact Hb].
    - injection Eb as -> ->. exfalso. apply Hy. apply in_map_iff.
      exists (x, a). split; [reflexivity|exact Ha].
    - exact (IH Hn' Ha Hb).
  Qed.

  Lemma tc_wl_nil (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
    kb_syms (WL th []) = kb_syms th.
  Proof.
    unfold Spec.sigma_pointwise.with_lits. cbn [kb_syms map]. apply app_nil_r.
  Qed.

  Lemma tc_lk_skk (C : col) L s ty :
    keys_agree (col_sks C) -> In (s, ty) (col_sks C) ->
    symlook (h_sk s) (kb_syms (WL (colth C) L)) = Some ([], inl ty).
  Proof.
    intros Hk H. apply tc_lk_unique.
    - unfold Spec.sigma_pointwise.with_lits,
        Spec.base_saturate_correct.col_theory.
      cbn [kb_syms col_to_kb]. unfold kb_syms_of.
      apply in_or_app. left.
      do 5 (apply in_or_app; right).
      unfold kb_sk_entries. apply in_map_iff. exists (s, ty).
      split; [reflexivity|exact H].
    - intros e He. apply tc_in_syms in He. destruct He as [ty' [-> H']].
      rewrite (Hk _ _ _ H' H). reflexivity.
  Qed.

  Lemma tc_ks_sk_inv syms c s r :
    ksort syms c (t_sk s) = Some r -> symlook (h_sk s) syms = Some ([], r).
  Proof.
    intros H. cbn in H.
    destruct (symlook _ syms) as [[[|s0 ss] r0]|]; try discriminate.
    injection H as <-. reflexivity.
  Qed.

  Lemma tc_ks_sk_intro syms c s r :
    symlook (h_sk s) syms = Some ([], r) -> ksort syms c (t_sk s) = Some r.
  Proof. intros H. cbn. rewrite H. reflexivity. Qed.

  Lemma tc_ks_gen_intro syms c g r :
    symlook (h_gen g) syms = Some ([], r) -> ksort syms c (t_gen g) = Some r.
  Proof. intros H. cbn. rewrite H. reflexivity. Qed.

  Lemma tc_pv_wl (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L :
    forall c t u, provable Vd Tyd Symd Fkd Attd Gend Skd Objd End th c t u ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End (WL th L) c t u.
  Proof.
    intros c t u H.
    induction H as [c0 t s Hd Hs | c0 t t' _ IH | c0 t t' t'' _ IH1 _ IH2
                   | c0 l0 r0 s Hin Hd H1 H2 | c0 f ts us s Hd _ IH H1 H2
                   | c0 a x x' s _ IH H1 H2 | c0 k x x' s _ IH H1 H2
                   | gamma theta x x' sg _ IH Hd Hm | c0
                   | c0 x y xs ys _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End (WL th L) c ts us).
    - apply pv_refl with (s := s); [exact Hd|]. unfold sort_of in *.
      apply tc_ks_wl. exact Hs.
    - apply pv_symm. exact IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s); [exact Hin|exact Hd| |];
        unfold sort_of in *; apply tc_ks_wl; assumption.
    - apply pv_sym with (s := s); [exact Hd|exact IH| |];
        unfold sort_of in *; apply tc_ks_wl; assumption.
    - apply pv_att with (s := s); [exact IH| |];
        unfold sort_of in *; apply tc_ks_wl; assumption.
    - apply pv_fk with (s := s); [exact IH| |];
        unfold sort_of in *; apply tc_ks_wl; assumption.
    - apply pv_subst with (theta := theta); [exact IH|exact Hd|].
      intros y s0 Hy. unfold sort_of in *. apply tc_ks_wl. apply Hm.
      exact Hy.
    - constructor.
    - constructor; assumption.
  Qed.
End TcLk.

(* ------------------------------------------------------------------ *)
(* Part 2. Reading the type algebra back into Q.                       *)
(* ------------------------------------------------------------------ *)

Section TC.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Variable Q : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable A : talg V Ty Sym Sk Att Obj.
  Variable Cq : collage V Ty En Sym Fk Att Gen Sk Obj.
  Variable d0 : term V Ty Sym Fk Att Gen Sk Obj.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation tT := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation esd := sbc_empty_eq_dec.
  Local Abbreviation tgd := (sbc_tgen_eq_dec Skd Attd).
  Local Abbreviation WL := Spec.sigma_pointwise.with_lits.
  Local Abbreviation colth := Spec.base_saturate_correct.col_theory.
  Local Notation CA := (sbc_talg_col (sch_ts (inst_sch Q)) A).
  Local Notation CQ := (inst_collage Q).
  Local Notation thA L := (WL (colth CA) L).
  Local Notation thQ L := (WL (colth CQ) L).
  Local Notation ksA L c t :=
    (kb_sort Vd Tyd Symd esd esd esd tgd Objd esd (kb_syms (thA L)) c t).
  Local Notation ksQ L c t :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms (thQ L)) c t).
  Local Notation provA L :=
    (provable Vd Tyd Symd esd esd esd tgd Objd esd (thA L)).
  Local Notation provQ L :=
    (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End (thQ L)).
  Local Notation view := (sbc2_full_view End Fkd T A).

  Definition tc_lift (s : Ty + Empty_set) : Ty + En :=
    match s with inl ty => inl ty | inr e => match e with end end.

  Definition tc_nm (g : talg_gen Sk Att) : tm :=
    match g with
    | inl s => t_sk s
    | inr (x, a) =>
        match sat_repr T x with Some r => t_att a r | None => d0 end
    end.

  Fixpoint tc_bk (rho : V -> tm) (t : tT) {struct t} : tm :=
    match t with
    | t_var x => rho x
    | t_sym f args =>
        t_sym f
          ((fix go (ts : list tT) : list tm :=
              match ts with
              | [] => []
              | u :: ts' => tc_bk rho u :: go ts'
              end) args)
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    | t_sk g => tc_nm g
    | t_obj o ty => t_obj o ty
    end.

  Lemma tc_bk_sym rho f args :
    tc_bk rho (t_sym f args) = t_sym f (map (tc_bk rho) args).
  Proof. cbn [tc_bk]. f_equal. Qed.

  Lemma tc_bk_subst rho (sg : V -> tT) t :
    tc_bk rho (tm_subst sg t) = tc_bk (fun x => tc_bk rho (sg x)) t.
  Proof.
    revert t.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj P) end.
    - intros x. reflexivity.
    - intros f args IH.
      rewrite Proofs.base_decide_sound.tm_subst_sym.
      rewrite !tc_bk_sym. f_equal. rewrite map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma tc_bk_ts rho (e : ts_term V Ty Sym Obj) :
    tc_bk rho (sbc_sk_map (fun z : Empty_set => match z with end) e)
    = tm_subst rho (col_ts_lift e).
  Proof.
    revert e.
    match goal with |- forall e, @?P e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj P) end.
    - intros x. reflexivity.
    - intros f args IH. cbn [col_ts_lift sbc_sk_map].
      rewrite Proofs.base_decide_sound.tm_subst_sym, tc_bk_sym. f_equal.
      rewrite !map_map.
      induction IH as [|a l Ha _ IH']; [reflexivity|]. cbn. rewrite Ha. f_equal. exact IH'.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma tc_ev : forall e : tm,
    sbc_ev view (sat_gen Fkd Gend T) e = talg_nf Fkd Gend T e.
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end;
      intros; try reflexivity.
    cbn [sbc_ev talg_nf]. match goal with H : _ = _ |- _ => rewrite H end.
    reflexivity.
  Qed.

  Fixpoint tc_trs (l : list tm) : option (list tT) :=
    match l with
    | [] => Some []
    | a :: l' =>
        match sbc_tr view (sat_gen Fkd Gend T) (@Some Sk) a, tc_trs l' with
        | Some a', Some r => Some (a' :: r)
        | _, _ => None
        end
    end.

  Lemma tc_tr_sym f args :
    sbc_tr view (sat_gen Fkd Gend T) (@Some Sk) (t_sym f args)
    = option_map (t_sym f) (tc_trs args).
  Proof. reflexivity. Qed.

  Lemma tc_tr : forall (t : tm) t',
    sbc_tr view (sat_gen Fkd Gend T) (@Some Sk) t = Some t' ->
    trans_x Fkd Gend T t = ta_ok t'.
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end.
    - intros x t' H. cbn in H. injection H as <-. reflexivity.
    - intros f args IH t' H. rewrite tc_tr_sym in H.
      rewrite Proofs.sigma_types_iff_base.trans_x_sym.
      destruct (tc_trs args) as [l|] eqn:E; [|discriminate].
      cbn in H. injection H as <-.
      enough (Hl : Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args = ta_ok l)
        by (rewrite Hl; reflexivity).
      revert l E. induction IH as [|a args Ha _ IHl]; intros l E.
      + cbn in E. injection E as <-. reflexivity.
      + cbn [tc_trs] in E.
        destruct (sbc_tr view (sat_gen Fkd Gend T) (@Some Sk) a) as [a'|] eqn:Ea;
          [|discriminate].
        destruct (tc_trs args) as [r|] eqn:Er; [|discriminate].
        injection E as <-. cbn [Proofs.sigma_types_iff_base.trans_xs].
        rewrite (Ha _ eq_refl), (IHl r eq_refl). reflexivity.
    - intros a e _ t' H. cbn [sbc_tr] in H. rewrite tc_ev in H.
      cbn [trans_x]. destruct (talg_nf Fkd Gend T e); [|discriminate].
      injection H as <-. reflexivity.
    - intros k e _ t' H. discriminate H.
    - intros g t' H. discriminate H.
    - intros s t' H. cbn in H. injection H as <-. reflexivity.
    - intros o ty t' H. cbn in H. injection H as <-. reflexivity.
  Qed.

  (* ---------------- Hypotheses: what sbc2_saturated gives. -------- *)
  Local Notation symQ L h :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd h
       (kb_syms (thQ L))).
  Local Notation ksQ0 c t :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms (colth CQ)) c t).
  Local Notation provQ0 :=
    (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End (colth CQ)).
  Local Notation rows := (sat_rows T).

  Hypothesis HND : NoDup (map fst rows).
  Hypothesis HRep : forall x en r, In (x, (en, r)) rows -> ksQ0 [] r = Some (inr en).
  Hypothesis HFkC : forall x en e2 r k, In (x, (en, r)) rows ->
    ksQ0 [] (t_fk k r) = Some (inr e2) ->
    exists y r', sat_fk Fkd T k x = Some y /\ In (y, (e2, r')) rows /\
                 provQ0 [] (t_fk k r) r'.
  Hypothesis HGenC : forall g en, ksQ0 [] (t_gen g) = Some (inr en) ->
    exists x r, sat_gen Fkd Gend T g = Some x /\ In (x, (en, r)) rows /\
                provQ0 [] (t_gen g) r.
  Hypothesis HTyG : forall g y, sat_gen Fkd Gend T g = Some y ->
    exists en r, In (y, (en, r)) rows /\ In (g, en) (inst_gens Q).
  Hypothesis HTyF : forall k y z, sat_fk Fkd T k y = Some z ->
    exists e1 e2 r r', In (y, (e1, r)) rows /\ In (z, (e2, r')) rows /\
      In (k, (e1, e2)) (sch_fks (inst_sch Q)).
  Hypothesis HA : talg_of Vd Tyd End Symd Fkd Attd Gend Skd Objd (inst_sch Q) Cq T
                  = ta_ok A.
  Hypothesis HC : Cq = inst_collage Q \/ Cq = sigma_collage Q.
  Hypothesis HKF : keys_agree (sch_fks (inst_sch Q)).
  Hypothesis HKA : keys_agree (sch_atts (inst_sch Q)).
  Hypothesis HKG : keys_agree (inst_gens Q).
  Hypothesis HKS : keys_agree (inst_sks Q).
  Hypothesis HEqEn : forall e, In e (sch_eqs (inst_sch Q)) ->
    In (sch_eq_en e) (sch_ens (inst_sch Q)).

  Lemma lkQ_att L a en ty : In (a, (en, ty)) (sch_atts (inst_sch Q)) ->
    symQ L (h_att a) = Some ([inr en], inl ty).
  Proof. intros H. apply tc_lk_att; [exact HKA|exact H]. Qed.

  Lemma lkQ_fk L k a b : In (k, (a, b)) (sch_fks (inst_sch Q)) ->
    symQ L (h_fk k) = Some ([inr a], inr b).
  Proof. intros H. apply tc_lk_fk; [exact HKF|exact H]. Qed.

  Lemma lkQ_gen L g en : In (g, en) (inst_gens Q) ->
    symQ L (h_gen g) = Some ([], inr en).
  Proof. intros H. apply tc_lk_gen; [exact HKG|exact H]. Qed.

  Lemma lkQ_sk L s ty : In (s, ty) (inst_sks Q) ->
    symQ L (h_sk s) = Some ([], inl ty).
  Proof. intros H. apply tc_lk_skk; [exact HKS|exact H]. Qed.

  Lemma ksQ0_wl L c t s : ksQ0 c t = Some s -> ksQ L c t = Some s.
  Proof. apply tc_ks_wl. Qed.

  Lemma provQ0_wl L c t u : provQ0 c t u -> provQ L c t u.
  Proof. apply tc_pv_wl. Qed.

  Lemma tc_row_fun x en r en' r' :
    In (x, (en, r)) rows -> In (x, (en', r')) rows -> en = en' /\ r = r'.
  Proof.
    intros H1 H2. pose proof (tc_nodup_fun _ _ _ _ HND H1 H2) as E.
    injection E as -> ->. split; reflexivity.
  Qed.

  Lemma tc_nf : forall (e : tm) x, talg_nf Fkd Gend T e = Some x ->
    exists en r, In (x, (en, r)) rows /\ ksQ0 [] e = Some (inr en) /\
                 provQ0 [] e r.
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end;
      try (intros; discriminate).
    - intros k e IH x H. cbn [talg_nf] in H.
      destruct (talg_nf Fkd Gend T e) as [y|] eqn:Ey; [|discriminate].
      destruct (IH y eq_refl) as [en1 [r1 [Hr1 [Hs1 Hp1]]]].
      destruct (HTyF k y x H) as [e1 [e2 [rr [rr' [Hy [Hx Hk]]]]]].
      destruct (tc_row_fun _ _ _ _ _ Hr1 Hy) as [<- <-].
      assert (Hks : forall L, symQ L (h_fk k) = Some ([inr en1], inr e2))
        by (intros; apply lkQ_fk; exact Hk).
      assert (Hs2 : ksQ0 [] (t_fk k e) = Some (inr e2)).
      { apply ksort_fk_intro with (s0 := inr en1); [|exact Hs1].
        rewrite <- (tc_wl_nil (colth CQ)). apply Hks. }
      assert (Hs3 : ksQ0 [] (t_fk k r1) = Some (inr e2)).
      { apply ksort_fk_intro with (s0 := inr en1); [|exact (HRep _ _ _ Hr1)].
        rewrite <- (tc_wl_nil (colth CQ)). apply Hks. }
      destruct (HFkC _ _ _ _ _ Hr1 Hs3) as [y' [r' [Hy' [Hx' Hp']]]].
      rewrite H in Hy'. injection Hy' as <-.
      exists e2, r'. split; [exact Hx'|]. split; [exact Hs2|].
      apply pv_trans with (t' := t_fk k r1); [|exact Hp'].
      apply pv_fk with (s := inr e2); [exact Hp1|exact Hs2|exact Hs3].
    - intros g x H. cbn [talg_nf] in H.
      destruct (HTyG g x H) as [en [r [Hx Hg]]].
      assert (Hs : ksQ0 [] (t_gen g) = Some (inr en)).
      { apply tc_ks_gen_intro. rewrite <- (tc_wl_nil (colth CQ)).
        apply lkQ_gen. exact Hg. }
      destruct (HGenC g en Hs) as [x' [r' [Hx1 [Hx2 Hp]]]].
      rewrite H in Hx1. injection Hx1 as <-.
      destruct (tc_row_fun _ _ _ _ _ Hx Hx2) as [_ <-].
      exists en, r. split; [exact Hx|]. split; [exact Hs|exact Hp].
  Qed.

  Lemma tc_A : exists e1 e2,
    talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T (col_eqs Cq) = ta_ok e1 /\
    talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T (sch_eqs (inst_sch Q))
      = ta_ok e2 /\
    A = mk_talg (talg_gens End Attd Skd (inst_sch Q) Cq T) (e1 ++ e2).
  Proof.
    pose proof HA as H. unfold talg_of in H.
    destruct (talg_col_eqs _ _ _ _ _ _ _ _ T (col_eqs Cq)) as [e1|w]; [|discriminate].
    destruct (talg_sch_eqs _ _ _ _ _ _ _ _ _ T _) as [e2|w]; [|discriminate].
    injection H as <-. exists e1, e2. auto.
  Qed.

  Lemma tc_sks_in g ty : In (g, ty) (talg_sks A) ->
    match g with
    | inl s => In (s, ty) (inst_sks Q)
    | inr (x, a) => exists en r, In (x, (en, r)) rows /\
                      In (a, (en, ty)) (sch_atts (inst_sch Q))
    end.
  Proof.
    destruct tc_A as [e1 [e2 [_ [_ EA]]]]. rewrite EA. cbn [talg_sks].
    unfold talg_gens. intros H. apply in_app_iff in H. destruct H as [H|H].
    - apply in_map_iff in H. destruct H as [[s ty'] [E Hp]].
      cbn in E. injection E as <- <-.
      apply str_first_keys_in in Hp.
      destruct HC as [EC|EC]; rewrite EC in Hp; exact Hp.
    - apply in_flat_map in H. destruct H as [en [Hen H]].
      apply in_flat_map in H. destruct H as [x [Hx H]].
      apply in_map_iff in H. destruct H as [[a ty'] [E Hp]].
      cbn in E. injection E as <- <-.
      unfold atts_from in Hp. apply in_map_iff in Hp.
      destruct Hp as [[a' [en' ty'']] [E Hp]]. cbn in E. injection E as <- <-.
      apply filter_In in Hp. destruct Hp as [Hp Hf]. cbn in Hf.
      destruct (End en' en) as [<-|]; [|discriminate].
      apply str_first_keys_in in Hp.
      apply str_sat_en_row in Hx. destruct Hx as [r Hr].
      exists en', r. split; assumption.
  Qed.

  (* The read-back of every generator of A is a term of its type. *)
  Lemma tc_nm_sort L g ty : In (g, ty) (talg_sks A) ->
    ksQ L [] (tc_nm g) = Some (inl ty).
  Proof.
    intros H. apply tc_sks_in in H. destruct g as [s|[x a]]; cbn [tc_nm].
    - apply tc_ks_sk_intro. apply lkQ_sk. exact H.
    - destruct H as [en [r [Hr Ha]]].
      rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in _ _ _ _ HND Hr).
      apply ksort_att_intro with (s0 := inr en).
      + apply lkQ_att. exact Ha.
      + apply ksQ0_wl. exact (HRep _ _ _ Hr).
  Qed.

  (* ---------------- Where A's equations come from. ---------------- *)
  Definition tc_go (e : sch_eq V Ty En Sym Fk Att Obj)
      : list nat -> ta_run V Ty En Sym Fk Att Gen Sk Obj (list (tT * tT)) :=
    fix go (xs : list nat) :=
      match xs with
      | [] => ta_ok []
      | x :: xs' =>
          match sat_repr T x with
          | None => ta_stop (ta_no_repr x)
          | Some q =>
              match trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T
                      (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
                      (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e))) with
              | ta_stop w => ta_stop w
              | ta_ok k =>
                  match go xs' with
                  | ta_stop w => ta_stop w
                  | ta_ok r => ta_ok (k ++ r)
                  end
              end
          end
      end.

  Lemma tc_go_eq e :
    talg_sch_eq Vd Tyd End Symd Fkd Attd Gend Skd Objd T e
    = tc_go e (sat_en End T (sch_eq_en e)).
  Proof. reflexivity. Qed.

  Lemma tc_trans_eq_in l r k p :
    trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T l r = ta_ok k -> In p k ->
    trans_x Fkd Gend T l = ta_ok (fst p) /\ trans_x Fkd Gend T r = ta_ok (snd p).
  Proof.
    unfold trans_eq. intros H Hp.
    destruct (trans_x Fkd Gend T l) as [l'|w]; [|discriminate].
    destruct (trans_x Fkd Gend T r) as [r'|w]; [|discriminate].
    destruct (talg_term_eqb _ _ _ _ _ _ l' r'); injection H as <-;
      [destruct Hp|].
    destruct Hp as [<-|[]]. split; reflexivity.
  Qed.

  Lemma tc_go_in e : forall xs k p, tc_go e xs = ta_ok k -> In p k ->
    exists x q, In x xs /\ sat_repr T x = Some q /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
        = ta_ok (fst p) /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e)))
        = ta_ok (snd p).
  Proof.
    induction xs as [|x xs IH]; intros k p H Hp.
    - cbn in H. injection H as <-. destruct Hp.
    - cbn [tc_go] in H. fold (tc_go e) in H.
      destruct (sat_repr T x) as [q|] eqn:Eq; [|discriminate].
      destruct (trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T _ _) as [k1|w] eqn:E1;
        [|discriminate].
      destruct (tc_go e xs) as [k2|w] eqn:E2; [|discriminate].
      injection H as <-. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
      + destruct (tc_trans_eq_in _ _ _ _ E1 Hp) as [H1 H2].
        exists x, q. split; [left; reflexivity|]. auto.
      + destruct (IH k2 p eq_refl Hp) as [x' [q' [Hx H']]].
        exists x', q'. split; [right; exact Hx|exact H'].
  Qed.

  Lemma tc_sch_eqs_in : forall es k p,
    talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T es = ta_ok k -> In p k ->
    exists e x q, In e es /\ In x (sat_en End T (sch_eq_en e)) /\
      sat_repr T x = Some q /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
        = ta_ok (fst p) /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e)))
        = ta_ok (snd p).
  Proof.
    induction es as [|e es IH]; intros k p H Hp.
    - cbn in H. injection H as <-. destruct Hp.
    - cbn [talg_sch_eqs] in H.
      destruct (sch_side_is_entity (sch_eq_lhs e)).
      + destruct (IH k p H Hp) as [e' [x [q [He H']]]].
        exists e', x, q. split; [right; exact He|exact H'].
      + destruct (talg_sch_eq Vd Tyd End Symd Fkd Attd Gend Skd Objd T e)
          as [k1|w] eqn:E1; [|discriminate].
        destruct (talg_sch_eqs Vd Tyd End Symd Fkd Attd Gend Skd Objd T es)
          as [k2|w] eqn:E2; [|discriminate].
        injection H as <-. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        * rewrite tc_go_eq in E1.
          destruct (tc_go_in e _ _ _ E1 Hp) as [x [q [Hx H']]].
          exists e, x, q. split; [left; reflexivity|]. split; [exact Hx|exact H'].
        * destruct (IH k2 p eq_refl Hp) as [e' [x [q [He H']]]].
          exists e', x, q. split; [right; exact He|exact H'].
  Qed.

  Lemma tc_col_eqs_in : forall es k p,
    talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es = ta_ok k -> In p k ->
    exists e, In e es /\ ceq_ctx e = [] /\
      trans_x Fkd Gend T (ceq_lhs e) = ta_ok (fst p) /\
      trans_x Fkd Gend T (ceq_rhs e) = ta_ok (snd p).
  Proof.
    induction es as [|e es IH]; intros k p H Hp.
    - cbn in H. injection H as <-. destruct Hp.
    - cbn [talg_col_eqs] in H. destruct e as [c l r]. cbn [ceq_ctx ceq_lhs ceq_rhs] in H.
      destruct c as [|v0 c].
      + destruct (has_type_type l) as [[|]|]; [| |discriminate].
        * destruct (trans_eq Vd Tyd Symd Fkd Attd Gend Skd Objd T l r)
            as [k1|w] eqn:E1; [|discriminate].
          destruct (talg_col_eqs Vd Tyd Symd Fkd Attd Gend Skd Objd T es)
            as [k2|w] eqn:E2; [|discriminate].
          injection H as <-. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
          -- destruct (tc_trans_eq_in _ _ _ _ E1 Hp) as [H1 H2].
             exists (Build_col_eq [] l r). split; [left; reflexivity|].
             split; [reflexivity|]. split; assumption.
          -- destruct (IH k2 p eq_refl Hp) as [e' [He H']].
             exists e'. split; [right; exact He|exact H'].
        * destruct (IH k p H Hp) as [e' [He H']].
          exists e'. split; [right; exact He|exact H'].
      + destruct (IH k p H Hp) as [e' [He H']].
        exists e'. split; [right; exact He|exact H'].
  Qed.

  Lemma tc_talg_eqs_in p : In p (talg_eqs A) ->
    (exists e, In e (col_eqs Cq) /\ ceq_ctx e = [] /\
      trans_x Fkd Gend T (ceq_lhs e) = ta_ok (fst p) /\
      trans_x Fkd Gend T (ceq_rhs e) = ta_ok (snd p)) \/
    (exists e x q, In e (sch_eqs (inst_sch Q)) /\
      In x (sat_en End T (sch_eq_en e)) /\ sat_repr T x = Some q /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e)))
        = ta_ok (fst p) /\
      trans_x Fkd Gend T (subst1 Vd (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e)))
        = ta_ok (snd p)).
  Proof.
    destruct tc_A as [e1 [e2 [E1 [E2 EA]]]]. rewrite EA. cbn [talg_eqs].
    intros H. apply in_app_iff in H. destruct H as [H|H].
    - left. exact (tc_col_eqs_in _ _ _ E1 H).
    - right. exact (tc_sch_eqs_in _ _ _ E2 H).
  Qed.

  Lemma tc_cq_eqs e : In e (col_eqs Cq) -> In e (col_eqs CQ).
  Proof.
    intros H. destruct HC as [EC|EC]; rewrite EC in H; [exact H|].
    unfold inst_collage. cbn [col_eqs]. apply in_or_app. right. exact H.
  Qed.

  Lemma tc_ts_eqs e : In e (ts_eqs (sch_ts (inst_sch Q))) ->
    In (ts_eq_to_col e) (col_eqs CQ).
  Proof.
    intros H. unfold inst_collage, sch_collage. cbn [col_eqs].
    apply in_or_app. left. apply in_or_app. right. apply in_map. exact H.
  Qed.

  Lemma tc_sch_eqs e : In e (sch_eqs (inst_sch Q)) ->
    In (sch_eq_to_col e) (col_eqs CQ).
  Proof.
    intros H. unfold inst_collage, sch_collage. cbn [col_eqs].
    apply in_or_app. left. apply in_or_app. left. apply in_map. exact H.
  Qed.

  Lemma tc_repr x en q : In x (sat_en End T en) -> sat_repr T x = Some q ->
    In (x, (en, q)) rows /\ ksQ0 [] q = Some (inr en).
  Proof.
    intros Hx Hq. apply str_sat_en_row in Hx. destruct Hx as [r Hr].
    rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in _ _ _ _ HND Hr) in Hq.
    injection Hq as <-. split; [exact Hr|exact (HRep _ _ _ Hr)].
  Qed.

  (* ---------------- External values of A's equations. ------------- *)
  Lemma tc_objs_skmap {Fk0 Att0 Gen0 SkA SkB : Type} (h : SkA -> SkB) :
    forall t : term V Ty Sym Fk0 Att0 Gen0 SkA Obj,
    term_objs (sbc_sk_map h t) = term_objs t.
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk0 Att0 Gen0 SkA Obj P) end;
      intros; cbn [sbc_sk_map term_objs]; try reflexivity; try assumption.
    induction H as [|a l Ha _ IH]; [reflexivity|].
    cbn [map flat_map]. rewrite Ha. f_equal. exact IH.
  Qed.

  Lemma tc_objs_tslift : forall t : ts_term V Ty Sym Obj,
    term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
    = term_objs t.
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj P) end;
      intros; cbn [col_ts_lift term_objs]; try reflexivity;
      try match goal with x : Empty_set |- _ => destruct x end.
    induction H as [|a l Ha _ IH]; [reflexivity|].
    cbn [map flat_map]. rewrite Ha. f_equal. exact IH.
  Qed.

  Lemma tc_objs_tx : forall (t : tm) t', trans_x Fkd Gend T t = ta_ok t' ->
    incl (term_objs t') (term_objs t).
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end.
    - intros x t' H. cbn in H. injection H as <-. apply incl_refl.
    - intros f args IH t' H.
      rewrite Proofs.sigma_types_iff_base.trans_x_sym in H.
      destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args) as [l|w] eqn:E;
        [|discriminate].
      injection H as <-. cbn [term_objs].
      revert l E. induction IH as [|a args Ha _ IHl]; intros l E.
      + cbn in E. injection E as <-. apply incl_refl.
      + cbn [Proofs.sigma_types_iff_base.trans_xs] in E.
        destruct (trans_x Fkd Gend T a) as [a'|w] eqn:Ea; [|discriminate].
        destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args) as [r|w];
          [|discriminate].
        injection E as <-. cbn [flat_map]. apply incl_app.
        * apply incl_appl. exact (Ha _ eq_refl).
        * apply incl_appr. exact (IHl r eq_refl).
    - intros a e _ t' H. cbn [trans_x] in H.
      destruct (talg_nf Fkd Gend T e); [|discriminate].
      injection H as <-. intros p [].
    - intros k e _ t' H. discriminate H.
    - intros g t' H. discriminate H.
    - intros s t' H. cbn in H. injection H as <-. intros p [].
    - intros o ty t' H. cbn in H. injection H as <-. apply incl_refl.
  Qed.

  Lemma tc_objs_subst1 v (q : tm) : term_objs q = [] ->
    forall t : tm, term_objs (subst1 Vd v q t) = term_objs t.
  Proof.
    intros Hq.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end;
      intros; cbn [subst1 term_objs]; try reflexivity; try assumption.
    - destruct (Vd x v); [exact Hq|reflexivity].
    - induction H as [|a l Ha _ IH]; [reflexivity|].
      cbn [map flat_map]. rewrite Ha. f_equal. exact IH.
  Qed.

  Lemma tc_ent_objs L : forall (t : tm) en, ksQ L [] t = Some (inr en) ->
    term_objs t = [].
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end.
    - intros x en H. discriminate H.
    - intros f args _ en H. apply ksort_sym_inv in H.
      destruct H as [ss [H _]]. apply lk_in, tc_in_syms in H.
      destruct H as [d [r [E _]]]. discriminate E.
    - intros a e _ en H. apply ksort_att_inv in H.
      destruct H as [s0 [H _]]. apply lk_in, tc_in_syms in H.
      destruct H as [en' [ty [E _]]]. discriminate E.
    - intros k e IH en H. apply ksort_fk_inv in H.
      destruct H as [s0 [H1 H2]]. apply lk_in, tc_in_syms in H1.
      destruct H1 as [a [b [E _]]]. injection E as -> _.
      exact (IH _ H2).
    - intros; reflexivity.
    - intros; reflexivity.
    - intros o ty en H. apply ksort_obj_inv in H.
      apply lk_in, tc_in_syms in H. destruct H as [E _]. discriminate E.
  Qed.

  Lemma tc_hobj p : In p (col_objs CA) -> In p (col_objs CQ).
  Proof.
    unfold col_objs. intros H. apply in_flat_map in H.
    destruct H as [e [He Hp]]. cbn [sbc_talg_col col_eqs] in He.
    apply in_app_iff in He. destruct He as [He|He].
    - apply in_map_iff in He. destruct He as [e0 [<- He0]].
      cbn [ceq_lhs ceq_rhs] in Hp. rewrite !tc_objs_skmap in Hp.
      apply in_flat_map. exists (ts_eq_to_col e0). split; [apply tc_ts_eqs, He0|].
      cbn [ts_eq_to_col ceq_lhs ceq_rhs]. rewrite !tc_objs_tslift. exact Hp.
    - apply in_map_iff in He. destruct He as [[l' r'] [<- He0]].
      cbn [ceq_lhs ceq_rhs] in Hp.
      destruct (tc_talg_eqs_in _ He0) as [[e0 [Hin [_ [H1 H2]]]]
                                         |[e0 [x [q [Hin [Hx [Hq [H1 H2]]]]]]]];
        cbn [fst snd] in H1, H2.
      + apply in_flat_map. exists e0. split; [apply tc_cq_eqs, Hin|].
        apply in_app_iff in Hp. apply in_app_iff.
        destruct Hp as [Hp|Hp]; [left; exact (tc_objs_tx _ _ H1 _ Hp)
                                |right; exact (tc_objs_tx _ _ H2 _ Hp)].
      + destruct (tc_repr _ _ _ Hx Hq) as [_ Hs].
        assert (Hq0 : term_objs q = []).
        { apply (tc_ent_objs [] q (sch_eq_en e0)). apply ksQ0_wl. exact Hs. }
        apply in_flat_map. exists (sch_eq_to_col e0). split; [apply tc_sch_eqs, Hin|].
        cbn [sch_eq_to_col ceq_lhs ceq_rhs].
        apply in_app_iff in Hp. apply in_app_iff.
        destruct Hp as [Hp|Hp]; [left|right];
          [apply (tc_objs_tx _ _ H1) in Hp|apply (tc_objs_tx _ _ H2) in Hp];
          rewrite tc_objs_subst1 in Hp by exact Hq0; exact Hp.
  Qed.

  (* ---------------- Sorts along the read-back. -------------------- *)
  Lemma tc_ksA_sk L c g s : ksA L c (t_sk g) = Some s ->
    exists ty, s = inl ty /\ In (g, ty) (talg_sks A).
  Proof.
    intros H. apply tc_ks_sk_inv in H. rewrite tc_lk_sk in H.
    destruct (assoc_lookup tgd g (col_sks CA)) as [ty|] eqn:E; [|discriminate].
    injection H as <-. exists ty. split; [reflexivity|].
    apply Proofs.sigma_types_iff_base.assoc_lookup_in in E. exact E.
  Qed.

  Lemma tc_ksA_obj L c o ty s : ksA L c (t_obj o ty) = Some s ->
    s = inl ty /\ forall L', (exists L0, L' = L0 /\ L0 = L) ->
    ksQ L' [] (t_obj o ty) = Some (inl ty).
  Proof.
    intros H. apply ksort_obj_inv in H. apply lk_in, tc_in_syms in H.
    destruct H as [E Hin]. injection E as <-. split; [reflexivity|].
    intros L' [L0 [-> ->]]. apply ksort_obj_intro. apply tc_lk_obj.
    destruct Hin as [Hin|Hin]; [left; apply tc_hobj, Hin|right; exact Hin].
  Qed.

  Lemma tc_sig : col_sig CQ = col_sig CA.
  Proof. reflexivity. Qed.

  Lemma tc_sort L c rho :
    (forall x s', ksA L c (t_var x) = Some s' ->
                  ksQ L [] (rho x) = Some (tc_lift s')) ->
    forall t s, ksA L c t = Some s -> ksQ L [] (tc_bk rho t) = Some (tc_lift s).
  Proof.
    intros Hr.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj P) end.
    - intros x s H. exact (Hr x s H).
    - intros f args IH s H.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      rewrite tc_lk_sym in Hlk.
      destruct (assoc_lookup Symd f (sig_syms (col_sig CA))) as [[d r]|] eqn:Ef;
        [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      rewrite tc_bk_sym. apply ksort_sym_intro with (ss := map inl d).
      + rewrite tc_lk_sym, tc_sig, Ef. reflexivity.
      + clear Ef. revert Hargs. generalize d. clear d.
        induction IH as [|a l0 Ha _ IH']; intros d H2;
          destruct d as [|x d]; cbn [map] in H2; inversion H2; subst.
        * constructor.
        * cbn [map]. constructor.
          -- match goal with H3 : ksA L c a = Some (inl x) |- _ =>
               exact (Ha _ H3) end.
          -- apply IH'. assumption.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g s H. apply tc_ksA_sk in H. destruct H as [ty [-> Hg]].
      cbn [tc_bk tc_lift]. apply tc_nm_sort. exact Hg.
    - intros o ty s H. apply tc_ksA_obj in H. destruct H as [-> H].
      cbn [tc_bk tc_lift]. apply H. exists L. split; reflexivity.
  Qed.

  Lemma tc_ctx_ts (cx : ts_ctx V Ty) x L :
    ksQ L (ts_ctx_to_col cx) (t_var x)
    = option_map tc_lift
        (ksA L (map (fun p => (fst p, @inl Ty Empty_set (snd p))) cx) (t_var x)).
  Proof.
    induction cx as [|[y ty] cx IH]; [reflexivity|].
    cbn [ts_ctx_to_col map kb_sort ctx_lookup fst snd] in *.
    destruct (Vd x y); [reflexivity|exact IH].
  Qed.

  Lemma tc_sort_ts L (cx : ts_ctx V Ty) : forall (e : ts_term V Ty Sym Obj) s,
    ksA L (map (fun p => (fst p, @inl Ty Empty_set (snd p))) cx)
      (sbc_sk_map (fun z : Empty_set => match z with end) e) = Some s ->
    ksQ L (ts_ctx_to_col cx) (col_ts_lift e) = Some (tc_lift s).
  Proof.
    match goal with |- forall e, @?P e =>
      apply (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
               Empty_set Obj P) end.
    - intros x s H. cbn [col_ts_lift sbc_sk_map] in *.
      rewrite tc_ctx_ts, H. reflexivity.
    - intros f args IH s H. cbn [col_ts_lift sbc_sk_map] in *.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      rewrite tc_lk_sym in Hlk.
      destruct (assoc_lookup Symd f (sig_syms (col_sig CA))) as [[d r]|] eqn:Ef;
        [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      apply ksort_sym_intro with (ss := map inl d).
      + rewrite tc_lk_sym, tc_sig, Ef. reflexivity.
      + clear Ef. revert Hargs. generalize d. clear d.
        induction IH as [|a l0 Ha _ IH']; intros d H2;
          destruct d as [|x d]; cbn [map] in H2; inversion H2; subst.
        * constructor.
        * cbn [map]. constructor.
          -- match goal with H3 : ksA L _ (sbc_sk_map _ a) = Some (inl x) |- _ =>
               exact (Ha _ H3) end.
          -- apply IH'. assumption.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty s H. cbn [col_ts_lift sbc_sk_map] in *.
      apply ksort_obj_inv in H. apply lk_in, tc_in_syms in H.
      destruct H as [E Hin]. injection E as E; subst s. cbn [tc_lift].
      apply ksort_obj_intro. apply tc_lk_obj.
      destruct Hin as [Hin|Hin]; [left; apply tc_hobj, Hin|right; exact Hin].
  Qed.

  Lemma tc_ctx_nil L : ctx_declared (thQ L) [].
  Proof. intros x s []. Qed.

  (* A value term is provably equal in Q to the read-back of its
     translation. *)
  Lemma tc_bk_tr L rho : forall (u : tm) u' s,
    trans_x Fkd Gend T u = ta_ok u' -> ksA L [] u' = Some s ->
    ksQ L [] u = Some (tc_lift s) /\ provQ L [] u (tc_bk rho u').
  Proof.
    assert (Hr0 : forall x s', ksA L [] (t_var x) = Some s' ->
                  ksQ L [] (rho x) = Some (tc_lift s'))
      by (intros x s' H; discriminate H).
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end.
    - intros x u' s H Hs. cbn in H. injection H as <-. discriminate Hs.
    - intros f args IH u' s H Hs.
      rewrite Proofs.sigma_types_iff_base.trans_x_sym in H.
      destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args) as [l|w] eqn:El;
        [|discriminate].
      injection H as <-.
      pose proof (tc_sort L [] rho Hr0 _ _ Hs) as Hsb.
      apply ksort_sym_inv in Hs. destruct Hs as [ss [Hlk Hargs]].
      rewrite tc_lk_sym in Hlk.
      destruct (assoc_lookup Symd f (sig_syms (col_sig CA))) as [[d r]|] eqn:Ef;
        [|discriminate].
      injection Hlk as E1 E2. subst ss s.
      assert (HL : Forall2 (fun a x => ksQ L [] a = Some x) args (map inl d) /\
                   provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End (thQ L) []
                     args (map (tc_bk rho) l)).
      { clear Ef Hsb. revert l d El Hargs.
        induction IH as [|a args Ha _ IH']; intros l d El H2.
        - cbn in El. injection El as <-. inversion H2 as [E|]; subst.
          destruct d; [|discriminate]. split; constructor.
        - cbn [Proofs.sigma_types_iff_base.trans_xs] in El.
          destruct (trans_x Fkd Gend T a) as [a'|w] eqn:Ea; [|discriminate].
          destruct (Proofs.sigma_types_iff_base.trans_xs Fkd Gend T args) as [l'|w];
            [|discriminate].
          injection El as <-. destruct d as [|x d]; inversion H2; subst.
          destruct (Ha a' (inl x) eq_refl) as [Hs1 Hp1]; [assumption|].
          destruct (IH' l' d eq_refl) as [Hs2 Hp2]; [assumption|].
          split; [constructor; assumption|]. cbn [map]. constructor; assumption. }
      destruct HL as [HL1 HL2].
      assert (Hsu : ksQ L [] (t_sym f args) = Some (inl r)).
      { apply ksort_sym_intro with (ss := map inl d); [|exact HL1].
        rewrite tc_lk_sym, tc_sig, Ef. reflexivity. }
      split; [exact Hsu|].
      rewrite tc_bk_sym. rewrite tc_bk_sym in Hsb.
      apply pv_sym with (s := inl r); [apply tc_ctx_nil|exact HL2|exact Hsu|exact Hsb].
    - intros a e _ u' s H Hs. cbn [trans_x] in H.
      destruct (talg_nf Fkd Gend T e) as [x|] eqn:Ex; [|discriminate].
      injection H as <-. apply tc_ksA_sk in Hs. destruct Hs as [ty [-> Hg]].
      apply tc_sks_in in Hg. destruct Hg as [en [r [Hr Ha]]].
      destruct (tc_nf e x Ex) as [en' [r' [Hr' [Hse Hpe]]]].
      destruct (tc_row_fun _ _ _ _ _ Hr Hr') as [<- <-].
      cbn [tc_bk tc_nm tc_lift].
      rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in _ _ _ _ HND Hr).
      assert (Hs1 : ksQ L [] (t_att a e) = Some (inl ty)).
      { apply ksort_att_intro with (s0 := inr en); [apply lkQ_att, Ha|].
        apply ksQ0_wl. exact Hse. }
      assert (Hs2 : ksQ L [] (t_att a r) = Some (inl ty)).
      { apply ksort_att_intro with (s0 := inr en); [apply lkQ_att, Ha|].
        apply ksQ0_wl. exact (HRep _ _ _ Hr). }
      split; [exact Hs1|].
      apply pv_att with (s := inl ty); [apply provQ0_wl, Hpe|exact Hs1|exact Hs2].
    - intros k e _ u' s H. discriminate H.
    - intros g u' s H. discriminate H.
    - intros s0 u' s H Hs. cbn in H. injection H as <-.
      apply tc_ksA_sk in Hs. destruct Hs as [ty [-> Hg]].
      pose proof (tc_nm_sort L _ _ Hg) as Hs. cbn [tc_nm] in Hs.
      cbn [tc_bk tc_nm tc_lift]. split; [exact Hs|].
      apply pv_refl with (s := inl ty); [apply tc_ctx_nil|exact Hs].
    - intros o ty u' s H Hs. cbn in H. injection H as <-.
      apply tc_ksA_obj in Hs. destruct Hs as [-> Hs].
      assert (Hs' : ksQ L [] (t_obj o ty) = Some (inl ty))
        by (apply Hs; exists L; split; reflexivity).
      cbn [tc_bk tc_lift]. split; [exact Hs'|].
      apply pv_refl with (s := inl ty); [apply tc_ctx_nil|exact Hs'].
  Qed.

  (* ---------------- A's equations hold in Q. ---------------------- *)
  Lemma tc_sort_rev L v q en : ksQ L [] q = Some (inr en) ->
    forall (t : tm) s0, ksQ L [] (subst1 Vd v q t) = Some s0 ->
    ksQ L [(v, inr en)] t = Some s0.
  Proof.
    intros Hq.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end.
    - intros x s0 H. cbn [subst1] in H. destruct (Vd x v) as [->|n].
      + rewrite Hq in H. injection H as <-. cbn [kb_sort ctx_lookup].
        destruct (Vd v v) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
      + discriminate H.
    - intros f args IH s0 H. cbn [subst1] in H.
      apply ksort_sym_inv in H. destruct H as [ss [Hlk Hargs]].
      apply ksort_sym_intro with (ss := ss); [exact Hlk|].
      clear Hlk. revert ss Hargs.
      induction IH as [|a l Ha _ IH']; intros ss H2; cbn [map] in H2;
        inversion H2; subst; constructor.
      + apply Ha. assumption.
      + apply IH'. assumption.
    - intros a e IH s0 H. cbn [subst1] in H.
      apply ksort_att_inv in H. destruct H as [s1 [H1 H2]].
      apply ksort_att_intro with (s0 := s1); [exact H1|exact (IH _ H2)].
    - intros k e IH s0 H. cbn [subst1] in H.
      apply ksort_fk_inv in H. destruct H as [s1 [H1 H2]].
      apply ksort_fk_intro with (s0 := s1); [exact H1|exact (IH _ H2)].
    - intros g s0 H. exact H.
    - intros s s0 H. exact H.
    - intros o ty s0 H. exact H.
  Qed.

  Lemma tc_subst1 v (q : tm) : forall t : tm,
    tm_subst (fun y => if Vd y v then q else t_var y) t = subst1 Vd v q t.
  Proof.
    match goal with |- forall t, @?P t =>
      apply (term_induction_proof V Ty Sym Fk Att Gen Sk Obj P) end;
      intros; try reflexivity.
    - rewrite Proofs.base_decide_sound.tm_subst_sym. cbn [subst1]. f_equal.
      induction H as [|a l Ha _ IH]; [reflexivity|]. cbn [map]. rewrite Ha. f_equal.
      exact IH.
    - cbn [tm_subst subst1]. f_equal. assumption.
    - cbn [tm_subst subst1]. f_equal. assumption.
  Qed.

  Lemma tc_kb_eqsQ L c l r e : In e (col_eqs CQ) -> ceq_ctx e = c ->
    ceq_lhs e = l -> ceq_rhs e = r -> In (c, l, r) (kb_eqs (thQ L)).
  Proof.
    intros He <- <- <-.
    unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory.
    cbn [kb_eqs col_to_kb]. apply in_map_iff. exists e. split; [reflexivity|exact He].
  Qed.

  Lemma tc_heq L rho l' r' s : In (l', r') (talg_eqs A) ->
    ksA L [] l' = Some s -> ksA L [] r' = Some s ->
    provQ L [] (tc_bk rho l') (tc_bk rho r').
  Proof.
    intros He Hs1 Hs2.
    destruct (tc_talg_eqs_in _ He) as [[e0 [Hin [Hc [H1 H2]]]]
                                     |[e0 [x [q [Hin [Hx [Hq [H1 H2]]]]]]]];
      cbn [fst snd] in H1, H2.
    - destruct (tc_bk_tr L rho _ _ _ H1 Hs1) as [Hsl Hpl].
      destruct (tc_bk_tr L rho _ _ _ H2 Hs2) as [Hsr Hpr].
      apply pv_trans with (t' := ceq_lhs e0); [apply pv_symm, Hpl|].
      apply pv_trans with (t' := ceq_rhs e0); [|exact Hpr].
      apply pv_ax with (s := tc_lift s).
      + apply (tc_kb_eqsQ L _ _ _ e0); [apply tc_cq_eqs, Hin|exact Hc|reflexivity|reflexivity].
      + apply tc_ctx_nil.
      + exact Hsl.
      + exact Hsr.
    - destruct (tc_bk_tr L rho _ _ _ H1 Hs1) as [Hsl Hpl].
      destruct (tc_bk_tr L rho _ _ _ H2 Hs2) as [Hsr Hpr].
      destruct (tc_repr _ _ _ Hx Hq) as [_ Hsq].
      apply (ksQ0_wl L) in Hsq.
      set (v := sch_eq_var e0) in *. set (en := sch_eq_en e0) in *.
      apply pv_trans with (t' := subst1 Vd v q (col_sch_lift (sch_eq_lhs e0)));
        [apply pv_symm, Hpl|].
      apply pv_trans with (t' := subst1 Vd v q (col_sch_lift (sch_eq_rhs e0)));
        [|exact Hpr].
      rewrite <- (tc_subst1 v q (col_sch_lift (sch_eq_lhs e0))),
              <- (tc_subst1 v q (col_sch_lift (sch_eq_rhs e0))).
      apply pv_subst with (theta := [(v, @inr Ty En en)]).
      + apply pv_ax with (s := tc_lift s).
        * apply (tc_kb_eqsQ L _ _ _ (sch_eq_to_col e0)); [apply tc_sch_eqs, Hin
            |reflexivity|reflexivity|reflexivity].
        * intros y s0 [E|[]]. injection E as <- <-.
          unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory.
          cbn [kb_tys col_to_kb]. unfold kb_tys_of. apply in_or_app. right.
          apply in_map. exact (HEqEn _ Hin).
        * unfold sort_of. exact (tc_sort_rev L v q en Hsq _ _ Hsl).
        * unfold sort_of. exact (tc_sort_rev L v q en Hsq _ _ Hsr).
      + apply tc_ctx_nil.
      + intros y s0 Hy. unfold sort_of in *. cbn [kb_sort ctx_lookup] in Hy.
        destruct (Vd y v) as [_|n].
        * injection Hy as <-. exact Hsq.
        * discriminate Hy.
  Qed.

  (* ---------------- Soundness of the read-back. ------------------- *)
  Lemma tc_main L : forall c (t t' : tT), provA L c t t' ->
    forall rho,
      (forall x s', ksA L c (t_var x) = Some s' ->
                    ksQ L [] (rho x) = Some (tc_lift s')) ->
      provQ L [] (tc_bk rho t) (tc_bk rho t').
  Proof.
    intros c t t' H.
    induction H as [c0 t s Hd Hs | c0 t t' _ IH | c0 t t' t'' H1 IH1 H2 IH2
                   | c0 l0 r0 s Hin Hd H1 H2 | c0 f ts us s Hd _ IH H1 H2
                   | c0 a x x' s Hx IH H1 H2 | c0 k x x' s Hx IH H1 H2
                   | gamma theta x x' sg Hx IH Hd Hm | c0
                   | c0 x y xs ys _ IH _ IH2]
      using pv_mut with (P0 := fun c0 ts us _ => forall rho,
        (forall x s', ksA L c0 (t_var x) = Some s' ->
                      ksQ L [] (rho x) = Some (tc_lift s')) ->
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End (thQ L) []
          (map (tc_bk rho) ts) (map (tc_bk rho) us));
      intros rho Hr.
    - apply pv_refl with (s := tc_lift s); [apply tc_ctx_nil|].
      unfold sort_of in *. exact (tc_sort L c0 rho Hr t s Hs).
    - apply pv_symm. exact (IH rho Hr).
    - eapply pv_trans; [exact (IH1 rho Hr) | exact (IH2 rho Hr)].
    - unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory
        in Hin.
      cbn [kb_eqs col_to_kb sbc_talg_col col_eqs] in Hin.
      rewrite map_app, in_app_iff in Hin. destruct Hin as [Hin|Hin].
      + apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [e [<- He]].
        unfold col_eq_to_kb in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
        injection Eq as <- <- <-.
        rewrite !tc_bk_ts.
        apply pv_subst with (theta := ts_ctx_to_col (ts_eq_ctx e)).
        * apply pv_ax with (s := tc_lift s).
          -- apply (tc_kb_eqsQ L _ _ _ (ts_eq_to_col e));
               [apply tc_ts_eqs, He|reflexivity|reflexivity|reflexivity].
          -- intros x s0 Hx. unfold ts_ctx_to_col in Hx. apply in_map_iff in Hx.
             destruct Hx as [[y ty] [Ex Hx]]. cbn in Ex. injection Ex as <- <-.
             assert (Hd' := Hd y (inl ty)).
             specialize (Hd' (in_map (fun p => (fst p, @inl Ty Empty_set (snd p))) _ _ Hx)).
             unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory
               in Hd' |- *.
             cbn [col_to_kb kb_tys] in Hd' |- *. unfold kb_tys_of in Hd' |- *.
             apply in_app_iff in Hd'. destruct Hd' as [Hd'|Hd'].
             ++ apply in_or_app. left. apply in_map_iff in Hd'.
                destruct Hd' as [z [Ez Hz]]. injection Ez as <-.
                apply in_map. exact Hz.
             ++ apply in_map_iff in Hd'. destruct Hd' as [[] _].
          -- unfold sort_of in *. exact (tc_sort_ts L _ _ s H1).
          -- unfold sort_of in *. exact (tc_sort_ts L _ _ s H2).
        * apply tc_ctx_nil.
        * intros x s0 Hx. unfold sort_of in *.
          rewrite tc_ctx_ts in Hx.
          destruct (ksA L (map (fun p => (fst p, @inl Ty Empty_set (snd p)))
                      (ts_eq_ctx e)) (t_var x)) as [s1|] eqn:E1; [|discriminate].
          cbn in Hx. injection Hx as <-. exact (Hr x s1 E1).
      + apply in_map_iff in Hin. destruct Hin as [q [Eq Hin]].
        apply in_map_iff in Hin. destruct Hin as [[lt rt] [<- He]].
        unfold col_eq_to_kb in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs fst snd] in Eq.
        injection Eq as <- <- <-.
        unfold sort_of in *. exact (tc_heq L rho lt rt s He H1 H2).
    - rewrite !tc_bk_sym.
      apply pv_sym with (s := tc_lift s); [apply tc_ctx_nil|exact (IH rho Hr)| |].
      + rewrite <- tc_bk_sym. unfold sort_of in *. exact (tc_sort L c0 rho Hr _ s H1).
      + rewrite <- tc_bk_sym. unfold sort_of in *. exact (tc_sort L c0 rho Hr _ s H2).
    - destruct a.
    - destruct k.
    - rewrite !tc_bk_subst. apply IH.
      intros y s' Hy. apply (tc_sort L gamma rho Hr).
      unfold ctx_morphism, sort_of in Hm. exact (Hm y s' Hy).
    - constructor.
    - cbn [map]. constructor; [exact (IH rho Hr) | exact (IH2 rho Hr)].
  Qed.

  (* ---------------- The step, inside the section. ----------------- *)
  Lemma tc_complete (t u : tm) t' u' (lok : Obj * Ty -> Prop) :
    sbc_tr view (sat_gen Fkd Gend T) (@Some Sk) t = Some t' ->
    sbc_tr view (sat_gen Fkd Gend T) (@Some Sk) u = Some u' ->
    Spec.sigma_pointwise.lit_provable Vd Tyd Symd esd esd esd tgd Objd esd
      (colth CA) lok [] t' u' ->
    Spec.sigma_pointwise.lit_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (colth CQ) lok [] t u.
  Proof.
    intros Ht Hu [L [HL Hp]]. exists L. split; [exact HL|].
    destruct (Proofs.base_decide_sound.pv_sorted _ _ _ _ _ _ _ _ _
                _ _ _ _ _ _ _ _ _ _ _ _ _ Hp) as [s [Hs1 Hs2]].
    apply tc_tr in Ht. apply tc_tr in Hu.
    destruct (tc_bk_tr L (fun x => t_var x) _ _ _ Ht Hs1) as [_ Hpt].
    destruct (tc_bk_tr L (fun x => t_var x) _ _ _ Hu Hs2) as [_ Hpu].
    assert (Hm : provQ L [] (tc_bk (fun x => t_var x) t') (tc_bk (fun x => t_var x) u')).
    { apply (tc_main L [] t' u' Hp). intros x s' H. discriminate H. }
    eapply pv_trans; [exact Hpt|]. eapply pv_trans; [exact Hm|].
    apply pv_symm. exact Hpu.
  Qed.
End TC.

Theorem sbc2_talg_complete_proof : Proofs.sigma_by_chase_iface2.sbc2_talg_complete.
Proof.
  unfold sbc2_talg_complete.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd End Q T A Cq Hsat t u t' u' Ht Hu Hp.
  destruct Hsat as [Hsch [Hinst [Hpres [[HTyG HTyF] [HA HC]]]]].
  destruct Hpres as [HND [HRep [_ [_ [HFkC HGenC]]]]].
  apply Proofs.base_schema_check.sch_check_correct_proof in Hsch.
  apply Proofs.base_instance_check.inst_check_correct_proof in Hinst.
  destruct Hsch as [_ [HKF [HKA [_ [_ HEqs]]]]].
  destruct Hinst as [HKG [HKS _]].
  assert (HEqEn : forall e, In e (sch_eqs (inst_sch Q)) ->
            In (sch_eq_en e) (sch_ens (inst_sch Q)))
    by (intros e He; exact (proj1 (HEqs e He))).
  unfold sbc2_litp. unfold sbc_talg_eq in Hp.
  exact (tc_complete Vd Tyd Symd Fkd Attd Gend Skd Objd End Q T A Cq t
           HND HRep HFkC HGenC HTyG HTyF HA HC HKF HKA HKG HKS HEqEn
           t u t' u' _ Ht Hu Hp).
Qed.

Print Assumptions sbc2_talg_complete_proof.
