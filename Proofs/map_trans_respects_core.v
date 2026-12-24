(* Helpers for piece map-trans-respects (part 2): translation along a
   well-formed mapping keeps sorts (core) and provable equality (main).
   Statements: Spec/map_trans_respects.v. Used by
   Proofs/map_trans_respects.v. No axioms. *)

From Stdlib Require Import List PeanoNat Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_mapping_eqs
  Spec.base_talg Spec.sigma_types_iff Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.map_trans_respects.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.base_decide_sound Proofs.map_trans_respects_tables.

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
(* Generic facts on schema terms.                                      *)
(* ------------------------------------------------------------------ *)

Section Generic.
  Context {V Ty Sym Fk Att Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.

  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).

  Lemma col_sch_lift_id : forall t : stm,
    col_sch_lift (Gen := Empty_set) (Sk := Empty_set) t = t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => col_sch_lift (Gen := Empty_set) (Sk := Empty_set) t = t)
      _ _ _ _ _ _ _); intros; cbn; try reflexivity;
      try (rewrite H; reflexivity); try (destruct g); try (destruct s).
    f_equal. induction H as [|a l Ha _ IH]; [reflexivity|].
    cbn. rewrite Ha. f_equal. exact IH.
  Qed.

  Lemma sch_term_lift_id : forall t : stm,
    sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t = t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => sch_term_lift (Gen := Empty_set) (Sk := Empty_set) t = t)
      _ _ _ _ _ _ _); intros; cbn; try reflexivity;
      try (rewrite H; reflexivity); try (destruct g); try (destruct s).
    f_equal. induction H as [|a l Ha _ IH]; [reflexivity|].
    cbn. rewrite Ha. f_equal. exact IH.
  Qed.

  Lemma path_subst : forall x (r : stm) p (a : stm),
    term_subst1 Vd x r (fk_path_term p a) = apply_path p (term_subst1 Vd x r a).
  Proof.
    intros x r p; induction p as [|k p IH]; intros a; [reflexivity|].
    cbn [fk_path_term]. rewrite IH. reflexivity.
  Qed.

  Lemma path_objs : forall p (a : stm), term_objs (fk_path_term p a) = term_objs a.
  Proof.
    intros p; induction p as [|k p IH]; intros a; [reflexivity|].
    cbn [fk_path_term]. rewrite IH. reflexivity.
  Qed.

  Lemma tm_subst_sym : forall (sg : V -> stm) f args,
    tm_subst sg (t_sym f args) = t_sym f (map (tm_subst sg) args).
  Proof.
    intros sg f args. cbn [tm_subst]. f_equal;
    try (induction args as [|a l IH]; [reflexivity|]; cbn; f_equal; exact IH).
  Qed.

  Lemma apply_path_subst : forall (sg : V -> stm) p (t : stm),
    tm_subst sg (apply_path p t) = apply_path p (tm_subst sg t).
  Proof.
    intros sg p; induction p as [|k p IH]; intros t; [reflexivity|].
    unfold apply_path in *. cbn [fold_left]. rewrite IH. reflexivity.
  Qed.

  (* has_sort inversions, in the one-entity-variable context. *)
  Context {En Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls.

  Lemma hs_var1 : forall x en y srt,
    has_sort obj_test D [] [(x, en)] (t_var y : stm) srt -> y = x /\ srt = s_en en.
  Proof.
    intros x en y srt H. inversion H; subst;
    match goal with
    | Hm : maps_to [] _ _ |- _ => apply maps_to_in in Hm; destruct Hm
    | Hm : maps_to [(_, _)] _ _ |- _ =>
        apply maps_to_in in Hm; destruct Hm as [E|[]]; injection E as -> ->;
        split; reflexivity
    end.
  Qed.

  Lemma hs_sym_inv : forall ct ce f args srt,
    has_sort obj_test D ct ce (t_sym f args : stm) srt ->
    exists dom cod, srt = s_ty cod /\ maps_to (sig_syms (td_sig D)) f (dom, cod)
      /\ Forall2 (fun u d => has_sort obj_test D ct ce u (s_ty d)) args dom.
  Proof. intros ct ce f args srt H. inversion H; subst. eauto 6. Qed.

  Lemma hs_att_inv : forall ct ce a arg srt,
    has_sort obj_test D ct ce (t_att a arg : stm) srt ->
    exists en ty, srt = s_ty ty /\ maps_to (td_atts D) a (en, ty)
      /\ has_sort obj_test D ct ce arg (s_en en).
  Proof. intros ct ce a arg srt H. inversion H; subst. eauto 6. Qed.

  Lemma hs_fk_inv : forall ct ce k arg srt,
    has_sort obj_test D ct ce (t_fk k arg : stm) srt ->
    exists en1 en2, srt = s_en en2 /\ maps_to (td_fks D) k (en1, en2)
      /\ has_sort obj_test D ct ce arg (s_en en1).
  Proof. intros ct ce k arg srt H. inversion H; subst. eauto 6. Qed.

  Lemma hs_obj_inv : forall ct ce o ty srt,
    has_sort obj_test D ct ce (t_obj o ty : stm) srt -> srt = s_ty ty.
  Proof. intros ct ce o ty srt H. inversion H; subst. reflexivity. Qed.

  (* Substitution of one variable commutes with a simultaneous one when
     the term's only variable is that one. *)
  Lemma subst_comm : forall (sg : V -> stm) x en r t srt,
    has_sort obj_test D [] [(x, en)] t srt ->
    tm_subst sg (term_subst1 Vd x r t) = term_subst1 Vd x (tm_subst sg r) t.
  Proof.
    intros sg x en r.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D [] [(x, en)] t srt ->
        tm_subst sg (term_subst1 Vd x r t) = term_subst1 Vd x (tm_subst sg r) t)
      _ _ _ _ _ _ _).
    - intros y srt H. apply hs_var1 in H. destruct H as [-> _]. cbn.
      destruct (Vd x x) as [_|C]; [reflexivity | exfalso; apply C; reflexivity].
    - intros f args HF srt H.
      destruct (hs_sym_inv _ _ _ _ _ H) as [dom [cod [_ [_ H2]]]].
      cbn [term_subst1]. rewrite tm_subst_sym. f_equal. rewrite map_map.
      apply map_ext_in. intros a Ha.
      destruct (Forall2_in_l _ _ _ _ _ _ H2 Ha) as [d Hd].
      rewrite Forall_forall in HF. exact (HF a Ha _ Hd).
    - intros a arg IH srt H.
      destruct (hs_att_inv _ _ _ _ _ H) as [en' [ty [_ [_ H2]]]].
      cbn [term_subst1]. cbn [tm_subst]. rewrite (IH _ H2). reflexivity.
    - intros k arg IH srt H.
      destruct (hs_fk_inv _ _ _ _ _ H) as [e1 [e2 [_ [_ H2]]]].
      cbn [term_subst1]. cbn [tm_subst]. rewrite (IH _ H2). reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt _. reflexivity.
  Qed.

End Generic.

(* ------------------------------------------------------------------ *)
(* Lookups in the theory of a schema's collage with values.            *)
(* ------------------------------------------------------------------ *)

Section SchLk.
  Context {V Ty En Sym Fk Att Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Local Abbreviation Ed := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Empty_set Empty_set Obj Tyd Symd Fkd Attd Ed Ed Objd).
  Local Notation thx Sc l := (col_to_kb (with_vals (sch_col (V := V) Sc) l)).

  Lemma lk_sch_sym : forall (Sc : schema V Ty En Sym Fk Att Obj) l f,
    symlook (h_sym f) (kb_syms (thx Sc l)) =
    match assoc_lookup Symd f (sig_syms (ts_sig (sch_ts Sc))) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof. intros Sc l f. exact (lk_sym (with_vals (sch_col Sc) l) f eq_refl eq_refl). Qed.

  Lemma lk_sch_fk : forall (Sc : schema V Ty En Sym Fk Att Obj) l k,
    symlook (h_fk k) (kb_syms (thx Sc l)) =
    match assoc_lookup Fkd k (sch_fks Sc) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof. intros Sc l k. exact (lk_fk (with_vals (sch_col Sc) l) k eq_refl eq_refl). Qed.

  Lemma lk_sch_att : forall (Sc : schema V Ty En Sym Fk Att Obj) l a,
    symlook (h_att a) (kb_syms (thx Sc l)) =
    match assoc_lookup Attd a (sch_atts Sc) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof. intros Sc l a. exact (lk_att (with_vals (sch_col Sc) l) a eq_refl eq_refl). Qed.

  Lemma kbtys_sch : forall (Sc : schema V Ty En Sym Fk Att Obj) l,
    kb_tys (thx Sc l) = map inl (sig_sorts (ts_sig (sch_ts Sc))) ++ map inr (sch_ens Sc).
  Proof. reflexivity. Qed.

  Lemma kbeqs_sch : forall (Sc : schema V Ty En Sym Fk Att Obj) l,
    kb_eqs (thx Sc l) =
    map col_eq_to_kb ((map sch_eq_to_col (sch_eqs Sc)
                       ++ map ts_eq_to_col (ts_eqs (sch_ts Sc))) ++ map val_eq l).
  Proof. reflexivity. Qed.

End SchLk.

(* ------------------------------------------------------------------ *)
(* Translation along M.                                                *)
(* ------------------------------------------------------------------ *)

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}.
  Context {Vd   : forall x y : V,    {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1,  {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2,  {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj,  {x = y} + {x <> y}}.
  Context {java_tys : list (Ty * Cls)} {obj_test : Cls -> Obj -> obj_verdict}
          {fk_var : V} {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {Hwf : map_wf java_tys obj_test fk_var M}.
  Context {Hts : sch_ts (map_src M) = sch_ts (map_dst M)}.

  Local Abbreviation Ed := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Notation colS := (sch_col (map_src M)).
  Local Notation colT := (sch_col (map_dst M)).
  Local Notation thS l := (col_to_kb (with_vals colS l)).
  Local Notation thT l := (col_to_kb (with_vals colT l)).
  Local Notation ksS l c t :=
    (kb_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d (kb_syms (thS l)) c t).
  Local Notation ksT l c t :=
    (kb_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (kb_syms (thT l)) c t).
  Local Notation tr t :=
    (map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd Fk1d Att1d M t).
  Local Notation provT l :=
    (provable Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (thT l)).
  Local Notation provS l :=
    (provable Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d (thS l)).
  Local Notation simg := (sort_img En1d M).
  Local Notation cimg := (ctx_img En1d M).
  Local Notation D2 := (dst_decls java_tys M).

  Definition srt_conv (s : sort Ty En2) : Ty + En2 :=
    match s with s_ty ty => inl ty | s_en e => inr e end.

  (* The translation of an argument list (the inline fix). *)
  Fixpoint trl (l : list tm1) : sum (list tm2) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match tr x with
        | tr_err e => inr e
        | tr_ok r =>
            match trl l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Lemma tr_sym : forall f args,
    tr (t_sym f args) =
    match trl args with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end.
  Proof.
    intros f args. cbn [map_trans_term].
    assert (E : forall l : list tm1,
      (fix trans_args (l0 : list tm1) {struct l0}
         : sum (list tm2) (trans_error Fk1 Att1) :=
         match l0 with
         | [] => inl []
         | x :: l' =>
             match tr x with
             | tr_err e => inr e
             | tr_ok r =>
                 match trans_args l' with
                 | inr e => inr e
                 | inl rs => inl (r :: rs)
                 end
             end
         end) l = trl l).
    { induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite E. reflexivity.
  Qed.

  Lemma tr_att : forall a arg,
    tr (t_att a arg) =
    match tr arg with
    | tr_err e => tr_err e
    | tr_ok r =>
        match map_att_img Att1d M a with
        | None => tr_err (te_no_att_image a)
        | Some img => tr_ok (term_subst1 Vd (ai_var img) r (sch_term_lift (ai_term img)))
        end
    end.
  Proof. reflexivity. Qed.

  Lemma tr_fk : forall k arg,
    tr (t_fk k arg) =
    match tr arg with
    | tr_err e => tr_err e
    | tr_ok r =>
        match map_fk_img Fk1d M k with
        | None => tr_err (te_no_fk_image k)
        | Some (_, path) => tr_ok (apply_path path r)
        end
    end.
  Proof. reflexivity. Qed.

  Lemma tr_ts : forall t : ts_term V Ty Sym Obj,
    tr (col_ts_lift t) = tr_ok (col_ts_lift t).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun t => tr (col_ts_lift t) = tr_ok (col_ts_lift t)) _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [col_ts_lift]. rewrite tr_sym.
      assert (E : trl (map col_ts_lift args) = inl (map col_ts_lift args)).
      { induction HF as [|a l Ha _ IH]; [reflexivity|].
        cbn [map trl]. rewrite Ha, IH. reflexivity. }
      rewrite E. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  (* ---- contexts ---- *)

  Lemma ctx_img_var : forall (G : dp_ctx V Ty En1) G2, cimg G = Some G2 ->
    forall syms1 syms2 x,
    kb_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d syms2 G2 (t_var x) =
    match kb_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d syms1 G (t_var x) with
    | Some s => simg s
    | None => None
    end.
  Proof.
    induction G as [|[y s] G IH]; intros G2 H syms1 syms2 x; cbn in H.
    - injection H as <-. reflexivity.
    - destruct (simg s) as [s2|] eqn:E1; [|discriminate].
      destruct (cimg G) as [G2'|] eqn:E2; [|discriminate].
      injection H as <-. cbn. destruct (Vd x y) as [_|_]; [exact (eq_sym E1)|].
      specialize (IH G2' eq_refl syms1 syms2 x). cbn in IH. exact IH.
  Qed.

  Lemma ctx_img_in : forall (G : dp_ctx V Ty En1) G2, cimg G = Some G2 ->
    forall x s2, In (x, s2) G2 -> exists s, In (x, s) G /\ simg s = Some s2.
  Proof.
    induction G as [|[y s] G IH]; intros G2 H x s2 Hin; cbn in H.
    - injection H as <-. destruct Hin.
    - destruct (simg s) as [s2'|] eqn:E1; [|discriminate].
      destruct (cimg G) as [G2'|] eqn:E2; [|discriminate].
      injection H as <-. destruct Hin as [E|Hin].
      + injection E as -> ->. exists s. split; [left; reflexivity | exact E1].
      + destruct (IH G2' eq_refl x s2 Hin) as [s0 [A B]].
        exists s0. split; [right; exact A | exact B].
  Qed.

  Lemma ctx_img_total : forall (G : dp_ctx V Ty En1),
    (forall x s, In (x, s) G -> exists s2, simg s = Some s2) ->
    exists G2, cimg G = Some G2.
  Proof.
    induction G as [|[y s] G IH]; intros H; [exists []; reflexivity|].
    destruct (H y s (or_introl eq_refl)) as [s2 E1].
    destruct IH as [G2 E2]; [intros x s' Hin; apply (H x s'); right; exact Hin|].
    exists ((y, s2) :: G2). cbn. rewrite E1, E2. reflexivity.
  Qed.

  Lemma ctx_img_ts : forall c : ts_ctx V Ty,
    cimg (ts_ctx_to_col (En := En1) c) = Some (ts_ctx_to_col (En := En2) c).
  Proof.
    unfold ts_ctx_to_col.
    induction c as [|[x ty] c IH]; [reflexivity|]. cbn [map ctx_img fst snd].
    rewrite IH. reflexivity.
  Qed.

  Lemma simg_inr : forall e s2, simg (inr e) = Some s2 ->
    exists e2, s2 = inr e2 /\ map_en_img En1d M e = Some e2.
  Proof.
    intros e s2 H. cbn in H. destruct (map_en_img En1d M e) as [e2|]; [|discriminate].
    injection H as <-. exists e2. split; reflexivity.
  Qed.

  (* ---- shape of M (map_wf) ---- *)

  Lemma decl_img : forall l (G : dp_ctx V Ty En1),
    ctx_declared (thS l) G -> exists G2, cimg G = Some G2.
  Proof.
    intros l G Hd. apply ctx_img_total. intros x s Hin.
    specialize (Hd x s Hin). rewrite kbtys_sch in Hd.
    destruct s as [ty|e]; [exists (inl ty); reflexivity|].
    apply in_app_iff in Hd. destruct Hd as [Hd|Hd].
    - apply in_map_iff in Hd. destruct Hd as [z [Hz _]]. discriminate.
    - apply in_map_iff in Hd. destruct Hd as [z [Hz Hin2]]. injection Hz as Ez. subst e.
      destruct Hwf as [_ [_ [_ [_ [_ [_ [W7 _]]]]]]].
      destruct (has_key_lookup En1d _ _ (W7 z Hin2)) as [e2 He2].
      exists (inr e2). cbn. unfold map_en_img. rewrite He2. reflexivity.
  Qed.

  Lemma decl_img2 : forall l L (G : dp_ctx V Ty En1) G2,
    ctx_declared (thS l) G -> cimg G = Some G2 -> ctx_declared (thT L) G2.
  Proof.
    intros l L G G2 Hd Hc x s2 Hin.
    destruct (ctx_img_in G G2 Hc x s2 Hin) as [s [Hin1 Hs]].
    specialize (Hd x s Hin1). rewrite kbtys_sch in Hd. rewrite kbtys_sch.
    destruct s as [ty|e].
    - cbn in Hs. injection Hs as <-. apply in_app_iff in Hd. apply in_app_iff.
      left. destruct Hd as [Hd|Hd].
      + apply in_map_iff in Hd. destruct Hd as [z [Hz Hz']].
        injection Hz as Ez. subst ty. apply in_map. rewrite <- Hts. exact Hz'.
      + apply in_map_iff in Hd. destruct Hd as [z [Hz _]]. discriminate.
    - destruct (simg_inr e s2 Hs) as [e2 [-> He2]].
      apply in_app_iff. right. apply in_map.
      destruct Hwf as [_ [_ [_ [W4 _]]]].
      apply (W4 e e2). apply maps_to_in. apply (lk_some En1d). exact He2.
  Qed.

  Lemma att_step : forall a en ty,
    assoc_lookup Att1d a (sch_atts (map_src M)) = Some (en, ty) ->
    exists img, map_att_img Att1d M a = Some img
      /\ In (a, img) (map_atts M)
      /\ map_en_img En1d M en = Some (ai_en img)
      /\ has_sort obj_test D2 [] [(ai_var img, ai_en img)] (ai_term img) (s_ty ty).
  Proof.
    intros a en ty H.
    destruct Hwf as [_ [_ [_ [_ [_ [W6 [_ [W8 _]]]]]]]].
    apply (lk_some Att1d) in H.
    destruct (has_key_lookup Att1d _ _ (W8 a (maps_to_has_key _ _ _ H)))
      as [img Himg].
    exists img. split; [exact Himg|].
    assert (Hin : In (a, img) (map_atts M))
      by (apply maps_to_in; apply (lk_some Att1d); exact Himg).
    split; [exact Hin|].
    destruct (W6 a img Hin) as [en' [ty' [H1 [H2 H3]]]].
    pose proof (maps_to_fun _ _ _ _ H H1) as E. injection E as <- <-.
    split; [unfold map_en_img; apply (maps_to_lookup En1d); exact H2 | exact H3].
  Qed.

  Lemma fk_step : forall k a b,
    assoc_lookup Fk1d k (sch_fks (map_src M)) = Some (a, b) ->
    exists st path t2, map_fk_img Fk1d M k = Some (st, path)
      /\ map_en_img En1d M a = Some st
      /\ map_en_img En1d M b = Some t2
      /\ has_sort obj_test D2 [] [(fk_var, st)]
           (fk_path_term path (t_var fk_var)) (s_en t2).
  Proof.
    intros k a b H.
    destruct Hwf as [_ [_ [_ [_ [W5 [_ [_ [_ W9]]]]]]]].
    apply (lk_some Fk1d) in H.
    destruct (has_key_lookup Fk1d _ _ (W9 k (maps_to_has_key _ _ _ H)))
      as [[st path] Himg].
    assert (Hin : In (k, (st, path)) (map_fks M))
      by (apply maps_to_in; apply (lk_some Fk1d); exact Himg).
    destruct (W5 k st path Hin) as [s1 [t1 [t2 [H1 [H2 [H3 H4]]]]]].
    pose proof (maps_to_fun _ _ _ _ H H1) as E. injection E as <- <-.
    exists st, path, t2. split; [exact Himg|].
    split; [unfold map_en_img; apply (maps_to_lookup En1d); exact H2|].
    split; [unfold map_en_img; apply (maps_to_lookup En1d); exact H3|].
    exact H4.
  Qed.

  Lemma img_has_sort_att : forall a img,
    map_att_img Att1d M a = Some img ->
    exists ty, has_sort obj_test D2 [] [(ai_var img, ai_en img)] (ai_term img) (s_ty ty).
  Proof.
    intros a img H. destruct Hwf as [_ [_ [_ [_ [_ [W6 _]]]]]].
    assert (Hin : In (a, img) (map_atts M))
      by (apply maps_to_in; apply (lk_some Att1d); exact H).
    destruct (W6 a img Hin) as [en' [ty' [_ [_ H3]]]]. exists ty'. exact H3.
  Qed.

  (* ---- the sort of a substituted image in the target ---- *)

  Section WithL.
    Context {L : list (Obj * Ty)}.

    Lemma subst_sort : forall (c2 : dp_ctx V Ty En2) x en (r : tm2) t srt,
      has_sort obj_test D2 [] [(x, en)] t srt ->
      ksT L c2 r = Some (inr en) ->
      (forall p, In p (term_objs t) -> In p (col_objs colT) \/ In p L) ->
      ksT L c2 (term_subst1 Vd x r t) = Some (srt_conv srt).
    Proof.
      intros c2 x en r.
      refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
        (fun t => forall srt, has_sort obj_test D2 [] [(x, en)] t srt ->
          ksT L c2 r = Some (inr en) ->
          (forall p, In p (term_objs t) -> In p (col_objs colT) \/ In p L) ->
          ksT L c2 (term_subst1 Vd x r t) = Some (srt_conv srt))
        _ _ _ _ _ _ _).
      - intros y srt H Hr _. apply hs_var1 in H. destruct H as [-> ->]. cbn.
        destruct (Vd x x) as [_|C]; [exact Hr | exfalso; apply C; reflexivity].
      - intros f args HF srt H Hr Ho.
        destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [-> [H1 H2]]]].
        cbn [term_subst1]. cbn [srt_conv].
        apply (ksort_sym_intro _ _ _ _ (map inl dom)).
        + rewrite lk_sch_sym. cbn in H1.
          rewrite (maps_to_lookup Symd _ _ _ H1). reflexivity.
        + cbn [term_objs] in Ho. clear H1 H. revert HF Ho.
          induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; constructor.
          * inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had Hr).
            intros p Hp. apply Ho. apply in_or_app. left. exact Hp.
          * apply IH; [inversion HF; assumption|].
            intros p Hp. apply Ho. apply in_or_app. right. exact Hp.
      - intros a arg IH srt H Hr Ho.
        destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [-> [H1 H2]]]].
        cbn [term_subst1].
        apply (ksort_att_intro _ _ _ _ (inr en')).
        + rewrite lk_sch_att. cbn in H1.
          rewrite (maps_to_lookup Att2d _ _ _ H1). reflexivity.
        + exact (IH _ H2 Hr Ho).
      - intros k arg IH srt H Hr Ho.
        destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [-> [H1 H2]]]].
        cbn [term_subst1].
        apply (ksort_fk_intro _ _ _ _ (inr e1)).
        + rewrite lk_sch_fk. cbn in H1.
          rewrite (maps_to_lookup Fk2d _ _ _ H1). reflexivity.
        + exact (IH _ H2 Hr Ho).
      - intros g. destruct g.
      - intros g. destruct g.
      - intros o ty srt H _ Ho. apply hs_obj_inv in H. subst srt. cbn [term_subst1 srt_conv].
        apply ksort_obj_intro. apply lk_obj_in. apply colobjs_wv.
        apply Ho. left. reflexivity.
    Qed.

    Lemma path_noobjs : forall path p,
      In p (term_objs (fk_path_term path (t_var fk_var : tm2))) ->
      In p (col_objs colT) \/ In p L.
    Proof. intros path p Hp. rewrite path_objs in Hp. cbn in Hp. contradiction. Qed.

    Lemma cong : forall (G2 : dp_ctx V Ty En2) x en (r r' : tm2),
      ctx_declared (thT L) G2 ->
      ksT L G2 r = Some (inr en) -> ksT L G2 r' = Some (inr en) ->
      provT L G2 r r' ->
      forall t srt, has_sort obj_test D2 [] [(x, en)] t srt ->
      (forall p, In p (term_objs t) -> In p (col_objs colT) \/ In p L) ->
      provT L G2 (term_subst1 Vd x r t) (term_subst1 Vd x r' t).
    Proof.
      intros G2 x en r r' Hd Hr Hr' Hp.
      refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
        (fun t => forall srt, has_sort obj_test D2 [] [(x, en)] t srt ->
          (forall p, In p (term_objs t) -> In p (col_objs colT) \/ In p L) ->
          provT L G2 (term_subst1 Vd x r t) (term_subst1 Vd x r' t))
        _ _ _ _ _ _ _).
      - intros y srt H _. apply hs_var1 in H. destruct H as [-> _]. cbn [term_subst1].
        destruct (Vd x x) as [_|C]; [exact Hp | exfalso; apply C; reflexivity].
      - intros f args HF srt H Ho.
        pose proof (subst_sort G2 x en r _ _ H Hr Ho) as S1.
        pose proof (subst_sort G2 x en r' _ _ H Hr' Ho) as S2.
        destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [-> [_ H2]]]].
        cbn [term_subst1] in S1, S2 |- *.
        eapply pv_sym; [exact Hd | | exact S1 | exact S2].
        cbn [term_objs] in Ho. clear S1 S2 H. revert HF Ho.
        induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; cbn [map]; constructor.
        + inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had).
          intros p Hq. apply Ho. apply in_or_app. left. exact Hq.
        + apply IH; [inversion HF; assumption|].
          intros p Hq. apply Ho. apply in_or_app. right. exact Hq.
      - intros a arg IH srt H Ho.
        pose proof (subst_sort G2 x en r _ _ H Hr Ho) as S1.
        pose proof (subst_sort G2 x en r' _ _ H Hr' Ho) as S2.
        destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [-> [_ H2]]]].
        cbn [term_subst1] in S1, S2 |- *.
        eapply pv_att; [exact (IH _ H2 Ho) | exact S1 | exact S2].
      - intros k arg IH srt H Ho.
        pose proof (subst_sort G2 x en r _ _ H Hr Ho) as S1.
        pose proof (subst_sort G2 x en r' _ _ H Hr' Ho) as S2.
        destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [-> [_ H2]]]].
        cbn [term_subst1] in S1, S2 |- *.
        eapply pv_fk; [exact (IH _ H2 Ho) | exact S1 | exact S2].
      - intros g. destruct g.
      - intros g. destruct g.
      - intros o ty srt H Ho.
        pose proof (subst_sort G2 x en r _ _ H Hr Ho) as S1.
        cbn [term_subst1] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
    Qed.

  End WithL.

  (* ---- the core: translation keeps sorts ---- *)

  Section Core.
    Context {l L : list (Obj * Ty)}.
    Context {HLo : forall p, In p (col_objs colS) \/ In p l ->
                             In p (col_objs colT) \/ In p L}.
    Context {HLa : forall a img p, In (a, img) (map_atts M) ->
                   In p (term_objs (ai_term img)) -> In p (col_objs colT) \/ In p L}.

    Lemma core : forall (c : dp_ctx V Ty En1) c2, cimg c = Some c2 ->
      forall t s, ksS l c t = Some s ->
      exists u s2, tr t = tr_ok u /\ simg s = Some s2 /\ ksT L c2 u = Some s2.
    Proof.
      intros c c2 Hc.
      refine (term_induction_proof V Ty Sym Fk1 Att1 Empty_set Empty_set Obj
        (fun t => forall s, ksS l c t = Some s ->
          exists u s2, tr t = tr_ok u /\ simg s = Some s2 /\ ksT L c2 u = Some s2)
        _ _ _ _ _ _ _).
      - intros x s H. exists (t_var x).
        rewrite (ctx_img_var c c2 Hc (kb_syms (thS l)) (kb_syms (thT L)) x).
        rewrite H. destruct (simg s) as [s2|] eqn:E.
        + exists s2. split; [reflexivity | split; reflexivity].
        + destruct s as [ty|e]; [discriminate|].
          exfalso. clear -Hc H E.
          revert c2 Hc. induction c as [|[y s'] c IH]; intros c2 Hc;
            [discriminate|].
          cbn in H, Hc. destruct (Vd x y).
          * injection H as ->. rewrite E in Hc. discriminate.
          * destruct (simg s'); [|discriminate].
            destruct (cimg c) eqn:E2; [|discriminate]. exact (IH H _ eq_refl).
      - intros f args HF s H.
        destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
        rewrite lk_sch_sym in H1.
        destruct (assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_src M)))))
          as [[d cod]|] eqn:Ea; [|discriminate].
        injection H1 as <- <-.
        assert (A : exists us, trl args = inl us /\
                   Forall2 (fun u x => ksT L c2 u = Some x) us (map inl d)).
        { clear H Ea. revert d H2.
          induction HF as [|a0 l0 Ha _ IH]; intros d H2.
          - destruct d; inversion H2. exists []. split; constructor.
          - destruct d as [|ty d]; inversion H2; subst.
            destruct (Ha _ H3) as [u0 [s0 [Hu0 [Hs0 Hk0]]]].
            cbn in Hs0. injection Hs0 as <-.
            destruct (IH d H5) as [us [Hus Hf]].
            exists (u0 :: us). cbn [trl]. rewrite Hu0, Hus.
            split; [reflexivity | constructor; assumption]. }
        destruct A as [us [Hus Hf]].
        exists (t_sym f us), (inl cod). rewrite tr_sym, Hus.
        split; [reflexivity | split; [reflexivity|]].
        apply (ksort_sym_intro _ _ _ _ (map inl d)); [|exact Hf].
        rewrite lk_sch_sym. rewrite <- Hts, Ea. reflexivity.
      - intros a arg IH s H.
        destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
        rewrite lk_sch_att in H1.
        destruct (assoc_lookup Att1d a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
          [|discriminate].
        injection H1 as <- <-.
        destruct (att_step a en ty Ea) as [img [Himg [Hin [Hen Hhs]]]].
        destruct (IH _ H2) as [r [s2 [Hr [Hs2 Hk]]]].
        cbn in Hs2. rewrite Hen in Hs2. injection Hs2 as <-.
        exists (term_subst1 Vd (ai_var img) r (ai_term img)), (inl ty).
        rewrite tr_att, Hr, Himg, sch_term_lift_id.
        split; [reflexivity | split; [reflexivity|]].
        exact (subst_sort (L := L) c2 _ _ r _ _ Hhs Hk
                 (fun p Hp => HLa a img p Hin Hp)).
      - intros k arg IH s H.
        destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
        rewrite lk_sch_fk in H1.
        destruct (assoc_lookup Fk1d k (sch_fks (map_src M))) as [[a b]|] eqn:Ea;
          [|discriminate].
        injection H1 as <- <-.
        destruct (fk_step k a b Ea) as [st [path [t2 [Himg [Ha [Hb Hhs]]]]]].
        destruct (IH _ H2) as [r [s2 [Hr [Hs2 Hk]]]].
        cbn in Hs2. rewrite Ha in Hs2. injection Hs2 as <-.
        exists (apply_path path r), (inr t2).
        rewrite tr_fk, Hr, Himg.
        split; [reflexivity|]. split; [cbn; rewrite Hb; reflexivity|].
        assert (E : apply_path path r =
                    term_subst1 Vd fk_var r (fk_path_term path (t_var fk_var))).
        { rewrite path_subst. cbn. destruct (Vd fk_var fk_var) as [_|C];
            [reflexivity | exfalso; apply C; reflexivity]. }
        rewrite E.
        exact (subst_sort (L := L) c2 _ _ r _ _ Hhs Hk
                 (fun p Hp => match (eq_ind _ (fun z => In p z) Hp _
                                (path_objs (Fk := Fk2) (Att := Att2) path (t_var fk_var)))
                              with end)).
      - intros g. destruct g.
      - intros g. destruct g.
      - intros o ty s H.
        apply ksort_obj_inv in H. apply lk_obj_out in H. destruct H as [E Hin].
        injection E as Es. subst s. exists (t_obj o ty), (inl ty).
        split; [reflexivity | split; [reflexivity|]].
        apply ksort_obj_intro. apply lk_obj_in. apply colobjs_wv.
        apply HLo. apply colobjs_wv. exact Hin.
    Qed.

  End Core.

  (* ---- (a) and (c) ---- *)

  Lemma att_objs_in : forall a img p,
    In (a, img) (map_atts M) -> In p (term_objs (ai_term img)) ->
    In p (flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
  Proof.
    intros a img p H1 H2. apply in_flat_map. exists (a, img). split; assumption.
  Qed.

  Lemma sorted_main : forall (G : dp_ctx V Ty En1) G2 (t : tm1) s,
    cimg G = Some G2 ->
    vals_sort Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d colS G t = Some s ->
    exists (u : tm2) s2, tr t = tr_ok u /\ simg s = Some s2 /\
      vals_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d colT G2 u = Some s2.
  Proof.
    intros G G2 t s Hc H. unfold vals_sort, sort_of in *.
    set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
    set (L := col_objs colS ++ term_objs t ++ AO).
    assert (HLo : forall p, In p (col_objs colS) \/ In p (term_objs t) ->
                  In p (col_objs colT) \/ In p L).
    { intros p Hp. right. unfold L. apply in_or_app.
      destruct Hp as [Hp|Hp]; [left; exact Hp | right; apply in_or_app; left; exact Hp]. }
    assert (HLa : forall a img p, In (a, img) (map_atts M) ->
                  In p (term_objs (ai_term img)) -> In p (col_objs colT) \/ In p L).
    { intros a img p H1 H2. right. unfold L. apply in_or_app. right.
      apply in_or_app. right. exact (att_objs_in a img p H1 H2). }
    destruct (core (l := term_objs t) (L := L)
                (HLo := HLo) (HLa := HLa) G G2 Hc t s H)
      as [u [s2 [Hu [Hs Hk]]]].
    exists u, s2. split; [exact Hu|]. split; [exact Hs|].
    eapply ks_wv_restrict; [exact Hk|]. intros p Hp. right. exact Hp.
  Qed.

  Lemma sorted_obs_main : forall (c : En1) (c2 : En2) (v : V) (tau : Ty) (t : tm1),
    map_en_img En1d M c = Some c2 ->
    obs_sort Vd Tyd Symd Fk1d Att1d Objd En1d (map_src M) v c t = Some (inl tau) ->
    exists u : tm2, tr t = tr_ok u /\
      obs_sort Vd Tyd Symd Fk2d Att2d Objd En2d (map_dst M) v c2 u = Some (inl tau).
  Proof.
    intros c c2 v tau t Hc H. unfold obs_sort in *.
    assert (Hci : cimg [(v, inr c)] = Some [(v, inr c2)]).
    { cbn. rewrite Hc. reflexivity. }
    destruct (sorted_main _ _ t _ Hci H) as [u [s2 [Hu [Hs Hk]]]].
    cbn in Hs. injection Hs as <-. exists u. split; assumption.
  Qed.

  (* ---- (b) and (d): provable equality ---- *)

  Lemma ws : forall l c (t t' : tm1), provS l c t t' ->
    ctx_declared (thS l) c /\ exists s, ksS l c t = Some s /\ ksS l c t' = Some s.
  Proof.
    intros l c t t' H.
    exact (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
             Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d _ c t t' H).
  Qed.

  Lemma fk_as_subst : forall path (r : tm2),
    apply_path path r = term_subst1 Vd fk_var r (fk_path_term path (t_var fk_var)).
  Proof.
    intros path r. rewrite path_subst. cbn [term_subst1].
    destruct (Vd fk_var fk_var) as [_|C]; [reflexivity | exfalso; apply C; reflexivity].
  Qed.

  Lemma src_att : forall l c a (x : tm1) s, ksS l c (t_att a x) = Some s ->
    exists en ty img, s = inl ty /\ ksS l c x = Some (inr en)
      /\ map_att_img Att1d M a = Some img /\ In (a, img) (map_atts M)
      /\ map_en_img En1d M en = Some (ai_en img)
      /\ has_sort obj_test D2 [] [(ai_var img, ai_en img)] (ai_term img) (s_ty ty).
  Proof.
    intros l c a x s H.
    destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
    rewrite lk_sch_att in H1.
    destruct (assoc_lookup Att1d a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
      [|discriminate].
    injection H1 as <- <-.
    destruct (att_step a en ty Ea) as [img [Himg [Hin [Hen Hhs]]]].
    exists en, ty, img. split; [reflexivity|]. split; [exact H2|].
    split; [exact Himg|]. split; [exact Hin|]. split; [exact Hen | exact Hhs].
  Qed.

  Lemma src_fk : forall l c k (x : tm1) s, ksS l c (t_fk k x) = Some s ->
    exists a st path t2, ksS l c x = Some (inr a)
      /\ map_fk_img Fk1d M k = Some (st, path)
      /\ map_en_img En1d M a = Some st
      /\ has_sort obj_test D2 [] [(fk_var, st)]
           (fk_path_term path (t_var fk_var)) (s_en t2).
  Proof.
    intros l c k x s H.
    destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
    rewrite lk_sch_fk in H1.
    destruct (assoc_lookup Fk1d k (sch_fks (map_src M))) as [[a b]|] eqn:Ea;
      [|discriminate].
    injection H1 as <- <-.
    destruct (fk_step k a b Ea) as [st [path [t2 [Himg [Ha [_ Hhs]]]]]].
    exists a, st, path, t2. split; [exact H2|]. split; [exact Himg|].
    split; [exact Ha | exact Hhs].
  Qed.

  Definition sg2 (sg : V -> tm1) : V -> tm2 :=
    fun y => match tr (sg y) with tr_ok v => v | tr_err _ => t_var y end.

  Lemma tr_subst : forall (sg : V -> tm1) (t : tm1) u ut,
    tr (tm_subst sg t) = tr_ok u -> tr t = tr_ok ut -> u = tm_subst (sg2 sg) ut.
  Proof.
    intros sg.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Empty_set Empty_set Obj
      (fun t => forall u ut, tr (tm_subst sg t) = tr_ok u -> tr t = tr_ok ut ->
         u = tm_subst (sg2 sg) ut) _ _ _ _ _ _ _).
    - intros y u ut H1 H2. cbn [tm_subst] in H1. cbn [map_trans_term] in H2.
      injection H2 as <-. cbn [tm_subst]. unfold sg2. rewrite H1. reflexivity.
    - intros f args HF u ut H1 H2. rewrite tm_subst_sym in H1.
      rewrite tr_sym in H1, H2.
      destruct (trl (map (tm_subst sg) args)) as [us|] eqn:E1; [|discriminate].
      injection H1 as <-.
      destruct (trl args) as [uts|] eqn:E2; [|discriminate].
      injection H2 as <-.
      rewrite tm_subst_sym. f_equal.
      revert us uts E1 E2. induction HF as [|a al Ha _ IH]; intros us uts E1 E2.
      + cbn in E1, E2. injection E1 as <-. injection E2 as <-. reflexivity.
      + cbn [map trl] in E1, E2.
        destruct (tr (tm_subst sg a)) as [ra|] eqn:Ea; [|discriminate].
        destruct (trl (map (tm_subst sg) al)) as [ras|] eqn:Eal; [|discriminate].
        injection E1 as <-.
        destruct (tr a) as [rb|] eqn:Eb; [|discriminate].
        destruct (trl al) as [rbs|] eqn:Ebl; [|discriminate].
        injection E2 as <-.
        cbn [map]. f_equal; [exact (Ha _ _ eq_refl eq_refl) | exact (IH _ _ eq_refl eq_refl)].
    - intros a arg IH u ut H1 H2. cbn [tm_subst] in H1.
      rewrite tr_att in H1, H2.
      destruct (tr (tm_subst sg arg)) as [r|] eqn:E1; [|discriminate].
      destruct (tr arg) as [rx|] eqn:E2; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ei; [|discriminate].
      injection H1 as <-. injection H2 as <-.
      rewrite sch_term_lift_id.
      destruct (img_has_sort_att a img Ei) as [ty Hhs].
      rewrite (subst_comm obj_test D2 (sg2 sg) _ _ rx _ _ Hhs).
      rewrite (IH _ _ eq_refl eq_refl). reflexivity.
    - intros k arg IH u ut H1 H2. cbn [tm_subst] in H1.
      rewrite tr_fk in H1, H2.
      destruct (tr (tm_subst sg arg)) as [r|] eqn:E1; [|discriminate].
      destruct (tr arg) as [rx|] eqn:E2; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st path]|] eqn:Ei; [|discriminate].
      injection H1 as <-. injection H2 as <-.
      rewrite apply_path_subst. rewrite (IH _ _ eq_refl eq_refl). reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty u ut H1 H2. cbn in H1, H2. injection H1 as <-. injection H2 as <-.
      reflexivity.
  Qed.

  Section Prov.
    Context {l L : list (Obj * Ty)}.
    Context {HLo : forall p, In p (col_objs colS) \/ In p l ->
                             In p (col_objs colT) \/ In p L}.
    Context {HLa : forall a img p, In (a, img) (map_atts M) ->
                   In p (term_objs (ai_term img)) -> In p (col_objs colT) \/ In p L}.
    Context {HLr : forall e, In e (sch_eqs (map_src M)) ->
      exists en2 (l2 r2 : tm2), map_en_img En1d M (sch_eq_en e) = Some en2
        /\ tr (sch_eq_lhs e) = tr_ok l2 /\ tr (sch_eq_rhs e) = tr_ok r2
        /\ provT L [(sch_eq_var e, inr en2)] l2 r2}.

    Local Notation core' := (core (l := l) (L := L) (HLo := HLo) (HLa := HLa)).

    Lemma refl_t : forall c G2 (t : tm1) s u, cimg c = Some G2 ->
      ctx_declared (thS l) c -> ksS l c t = Some s -> tr t = tr_ok u ->
      provT L G2 u u.
    Proof.
      intros c G2 t s u Hc Hd Hs Hu.
      destruct (core' c G2 Hc t s Hs) as [u0 [s2 [Hu0 [_ Hk]]]].
      rewrite Hu in Hu0. injection Hu0 as <-.
      eapply pv_refl; [exact (decl_img2 l L c G2 Hd Hc) | exact Hk].
    Qed.

    Lemma main : forall c (t t' : tm1), provS l c t t' ->
      forall G2 u u', cimg c = Some G2 -> tr t = tr_ok u -> tr t' = tr_ok u' ->
      provT L G2 u u'.
    Proof.
      intros c t t' H.
      induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' H1 IH1 H2 IH2
                     | c l0 r0 s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                     | c a x x' s Hx IH H1 H2 | c k x x' s Hx IH H1 H2
                     | gamma theta x x' sg Hx IH Hd Hm | c
                     | c x y xs ys _ IH _ IH2]
        using pv_mut with (P0 := fun c ts us _ => forall G2 rs rs',
          cimg c = Some G2 -> trl ts = inl rs -> trl us = inl rs' ->
          provable_args Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (thT L) G2 rs rs');
        intros G2 u u' Hc Hu Hu'.
      - (* refl *)
        rewrite Hu in Hu'. injection Hu' as <-. exact (refl_t c G2 t s u Hc Hd Hs Hu).
      - (* symm *)
        apply pv_symm. exact (IH G2 u' u Hc Hu' Hu).
      - (* trans *)
        destruct (ws l c t t' H1) as [Hd [s [Hs1 Hs2]]].
        destruct (core' c G2 Hc t' s Hs2) as [w [s2 [Hw _]]].
        eapply pv_trans; [exact (IH1 G2 u w Hc Hu Hw) | exact (IH2 G2 w u' Hc Hw Hu')].
      - (* ax *)
        pose proof Hin as Hin0. rewrite kbeqs_sch in Hin0.
        apply in_map_iff in Hin0. destruct Hin0 as [ce [Ece Hce]].
        apply in_app_iff in Hce. destruct Hce as [Hce|Hce];
          [apply in_app_iff in Hce; destruct Hce as [Hce|Hce]|].
        + apply in_map_iff in Hce. destruct Hce as [e [Ee He]]. subst ce.
          unfold col_eq_to_kb, sch_eq_to_col in Ece.
          cbn [ceq_ctx ceq_lhs ceq_rhs] in Ece.
          injection Ece as Ec El Er. subst c l0 r0.
          rewrite col_sch_lift_id in Hu, Hu'.
          destruct (HLr e He) as [en2 [l2 [r2 [Hen [Hl [Hr Hp]]]]]].
          rewrite Hl in Hu. injection Hu as <-. rewrite Hr in Hu'. injection Hu' as <-.
          cbn in Hc. rewrite Hen in Hc. cbn in Hc. injection Hc as <-. exact Hp.
        + apply in_map_iff in Hce. destruct Hce as [e [Ee He]]. subst ce.
          unfold col_eq_to_kb, ts_eq_to_col in Ece.
          cbn [ceq_ctx ceq_lhs ceq_rhs] in Ece.
          injection Ece as Ec El Er. subst c l0 r0.
          destruct (core' _ G2 Hc _ s H1) as [w1 [s2 [Ew1 [Es1 K1]]]].
          destruct (core' _ G2 Hc _ s H2) as [w2 [s3 [Ew2 [Es2 K2]]]].
          rewrite Es1 in Es2. injection Es2 as <-.
          rewrite Hu in Ew1. injection Ew1 as <-. rewrite Hu' in Ew2. injection Ew2 as <-.
          pose proof (decl_img2 l L _ G2 Hd Hc) as Hd2.
          rewrite tr_ts in Hu, Hu'. injection Hu as <-. injection Hu' as <-.
          rewrite ctx_img_ts in Hc. injection Hc as <-.
          eapply pv_ax; [ | exact Hd2 | exact K1 | exact K2].
          rewrite kbeqs_sch. apply in_map_iff. exists (ts_eq_to_col e).
          split; [reflexivity|].
          apply in_or_app. left. apply in_or_app. right. apply in_map.
          rewrite <- Hts. exact He.
        + apply in_map_iff in Hce. destruct Hce as [p [Ep Hp]]. subst ce.
          unfold col_eq_to_kb, val_eq in Ece. cbn [ceq_ctx ceq_lhs ceq_rhs] in Ece.
          injection Ece as Ec El Er. subst c l0 r0.
          rewrite Hu in Hu'. injection Hu' as <-.
          exact (refl_t _ G2 _ s u Hc Hd H1 Hu).
      - (* sym *)
        rewrite tr_sym in Hu, Hu'.
        destruct (trl ts) as [rs|] eqn:E1; [|discriminate]. injection Hu as <-.
        destruct (trl us) as [rs'|] eqn:E2; [|discriminate]. injection Hu' as <-.
        destruct (core' c G2 Hc _ s H1) as [w1 [s2 [Ew1 [Es1 K1]]]].
        destruct (core' c G2 Hc _ s H2) as [w2 [s3 [Ew2 [Es2 K2]]]].
        rewrite Es1 in Es2. injection Es2 as <-.
        rewrite tr_sym, E1 in Ew1. injection Ew1 as <-.
        rewrite tr_sym, E2 in Ew2. injection Ew2 as <-.
        eapply pv_sym; [exact (decl_img2 l L c G2 Hd Hc)
                       | exact (IH G2 rs rs' Hc eq_refl eq_refl) | exact K1 | exact K2].
      - (* att *)
        destruct (src_att l c a x s H1)
          as [en [ty [img [Es [Kx [Ei [Hin [Hen Hhs]]]]]]]].
        destruct (src_att l c a x' s H2)
          as [en' [ty' [img' [_ [Kx' [Ei' [_ [Hen' _]]]]]]]].
        rewrite Ei in Ei'. injection Ei' as <-.
        destruct (core' c G2 Hc x _ Kx) as [r [s2 [Er [Es2 K]]]].
        cbn in Es2. rewrite Hen in Es2. injection Es2 as <-.
        destruct (core' c G2 Hc x' _ Kx') as [r' [s3 [Er' [Es3 K']]]].
        cbn in Es3. rewrite Hen' in Es3. injection Es3 as <-.
        assert (E : tr (t_att a x) =
                    tr_ok (term_subst1 Vd (ai_var img) r (ai_term img)))
          by (rewrite tr_att, Er, Ei, sch_term_lift_id; reflexivity).
        assert (E' : tr (t_att a x') =
                    tr_ok (term_subst1 Vd (ai_var img) r' (ai_term img)))
          by (rewrite tr_att, Er', Ei, sch_term_lift_id; reflexivity).
        rewrite E in Hu. injection Hu as <-. rewrite E' in Hu'. injection Hu' as <-.
        destruct (ws l c x x' Hx) as [Hd _].
        exact (cong (L := L) G2 _ _ r r' (decl_img2 l L c G2 Hd Hc) K K'
                 (IH G2 r r' Hc Er Er') _ _ Hhs (fun p Hp => HLa a img p Hin Hp)).
      - (* fk *)
        destruct (src_fk l c k x s H1) as [a1 [st [path [t2 [Kx [Ei [Ha1 Hhs]]]]]]].
        destruct (src_fk l c k x' s H2)
          as [a2 [st' [path' [t2' [Kx' [Ei' [Ha2 _]]]]]]].
        rewrite Ei in Ei'. injection Ei' as <- <-.
        destruct (core' c G2 Hc x _ Kx) as [r [s2 [Er [Es2 K]]]].
        cbn in Es2. rewrite Ha1 in Es2. injection Es2 as <-.
        destruct (core' c G2 Hc x' _ Kx') as [r' [s3 [Er' [Es3 K']]]].
        cbn in Es3. rewrite Ha2 in Es3. injection Es3 as <-.
        assert (E : tr (t_fk k x) = tr_ok (apply_path path r))
          by (rewrite tr_fk, Er, Ei; reflexivity).
        assert (E' : tr (t_fk k x') = tr_ok (apply_path path r'))
          by (rewrite tr_fk, Er', Ei; reflexivity).
        rewrite E in Hu. injection Hu as <-. rewrite E' in Hu'. injection Hu' as <-.
        destruct (ws l c x x' Hx) as [Hd _].
        rewrite (fk_as_subst path r), (fk_as_subst path r').
        exact (cong (L := L) G2 fk_var st r r' (decl_img2 l L c G2 Hd Hc) K K'
                 (IH G2 r r' Hc Er Er') _ _ Hhs (path_noobjs (L := L) path)).
      - (* subst *)
        destruct (ws l theta x x' Hx) as [Hdt [s [Ks Ks']]].
        destruct (decl_img l theta Hdt) as [th2 Hth].
        destruct (core' theta th2 Hth x s Ks) as [ux [s2 [Ex _]]].
        destruct (core' theta th2 Hth x' s Ks') as [ux' [s3 [Ex' _]]].
        rewrite (tr_subst sg x u ux Hu Ex), (tr_subst sg x' u' ux' Hu' Ex').
        apply pv_subst with (theta := th2).
        + exact (IH th2 ux ux' Hth Ex Ex').
        + exact (decl_img2 l L gamma G2 Hd Hc).
        + intros y s4 Hy. unfold sort_of in Hy |- *.
          rewrite (ctx_img_var theta th2 Hth (kb_syms (thS l)) (kb_syms (thT L)) y)
            in Hy.
          destruct (ksS l theta (t_var y)) as [s5|] eqn:E5; [|discriminate].
          pose proof (Hm y s5 E5) as Hs5.
          destruct (core' gamma G2 Hc (sg y) s5 Hs5) as [w [s6 [Ew [Es6 Kw]]]].
          rewrite Hy in Es6. injection Es6 as <-. unfold sg2. rewrite Ew. exact Kw.
      - (* nil *)
        cbn in Hu, Hu'. injection Hu as <-. injection Hu' as <-. constructor.
      - (* cons *)
        cbn [trl] in Hu, Hu'.
        destruct (tr x) as [rx|] eqn:Ex; [|discriminate].
        destruct (trl xs) as [rxs|] eqn:Exs; [|discriminate]. injection Hu as <-.
        destruct (tr y) as [ry|] eqn:Ey; [|discriminate].
        destruct (trl ys) as [rys|] eqn:Eys; [|discriminate]. injection Hu' as <-.
        constructor; [exact (IH G2 rx ry Hc eq_refl eq_refl) | exact (IH2 G2 rxs rys Hc eq_refl eq_refl)].
    Qed.

  End Prov.

  Lemma collect : forall {A B : Type} (P : A -> list B -> Prop) (xs : list A),
    (forall x, In x xs -> exists W, P x W) ->
    exists Wall, forall x, In x xs -> exists W, incl W Wall /\ P x W.
  Proof.
    intros A B P xs. induction xs as [|a xs IH]; intros H.
    - exists []. intros x [].
    - destruct (H a (or_introl eq_refl)) as [Wa Pa].
      destruct IH as [Wr HWr]; [intros x Hx; apply H; right; exact Hx|].
      exists (Wa ++ Wr). intros x [<-|Hx].
      + exists Wa. split; [intros q Hq; apply in_or_app; left; exact Hq | exact Pa].
      + destruct (HWr x Hx) as [W [Hi Pw]]. exists W.
        split; [intros q Hq; apply in_or_app; right; apply Hi; exact Hq | exact Pw].
  Qed.

  Lemma provable_main :
    map_respects_eqs Vd En1d Fk1d Att1d
      (target_equal Vd Tyd Symd En2d Fk2d Att2d Objd M) M ->
    forall (G : dp_ctx V Ty En1) G2 (t t' : tm1) (u u' : tm2),
      cimg G = Some G2 -> tr t = tr_ok u -> tr t' = tr_ok u' ->
      vals_eq Vd Tyd Symd Fk1d Att1d Ed Ed Objd En1d colS G t t' ->
      vals_eq Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d colT G2 u u'.
  Proof.
    intros Hre G G2 t t' u u' Hc Hu Hu' [l Hp].
    assert (Hall : forall e, In e (sch_eqs (map_src M)) -> exists W,
      exists en2 (l2 r2 : tm2), map_en_img En1d M (sch_eq_en e) = Some en2
        /\ tr (sch_eq_lhs e) = tr_ok l2 /\ tr (sch_eq_rhs e) = tr_ok r2
        /\ provT W [(sch_eq_var e, inr en2)] l2 r2).
    { intros e He. destruct (Hre e He) as [en2 [l2 [r2 [A [B [C D]]]]]].
      unfold target_equal, vals_eq, eq_ctx2 in D. destruct D as [W D].
      exists W, en2, l2, r2. split; [exact A|]. split; [exact B|].
      split; [exact C | exact D]. }
    destruct (collect _ _ Hall) as [Wall HW].
    set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
    set (L := col_objs colS ++ l ++ AO ++ Wall).
    assert (HLo : forall p, In p (col_objs colS) \/ In p l ->
                  In p (col_objs colT) \/ In p L).
    { intros p Hq. right. unfold L. apply in_or_app.
      destruct Hq as [Hq|Hq]; [left; exact Hq | right; apply in_or_app; left; exact Hq]. }
    assert (HLa : forall a img p, In (a, img) (map_atts M) ->
                  In p (term_objs (ai_term img)) -> In p (col_objs colT) \/ In p L).
    { intros a img p H1 H2. right. unfold L. apply in_or_app. right.
      apply in_or_app. right. apply in_or_app. left. exact (att_objs_in a img p H1 H2). }
    assert (HLr : forall e, In e (sch_eqs (map_src M)) ->
      exists en2 (l2 r2 : tm2), map_en_img En1d M (sch_eq_en e) = Some en2
        /\ tr (sch_eq_lhs e) = tr_ok l2 /\ tr (sch_eq_rhs e) = tr_ok r2
        /\ provT L [(sch_eq_var e, inr en2)] l2 r2).
    { intros e He. destruct (HW e He) as [W [Hi [en2 [l2 [r2 [A [B [C D]]]]]]]].
      exists en2, l2, r2. split; [exact A|]. split; [exact B|]. split; [exact C|].
      apply (pv_mono colT W L); [|exact D].
      intros q Hq. unfold L. apply in_or_app. right. apply in_or_app. right.
      apply in_or_app. right. exact (Hi q Hq). }
    exists L.
    exact (main (l := l) (L := L) (HLo := HLo) (HLa := HLa) (HLr := HLr)
             G t t' Hp G2 u u' Hc Hu Hu').
  Qed.

  Lemma eq_obs_main :
    map_respects_eqs Vd En1d Fk1d Att1d
      (target_equal Vd Tyd Symd En2d Fk2d Att2d Objd M) M ->
    forall (c : En1) (c2 : En2) (v : V) (tau : Ty) (t t' : tm1) (u u' : tm2),
      map_en_img En1d M c = Some c2 ->
      tr t = tr_ok u -> tr t' = tr_ok u' ->
      obs_equal Vd Tyd Symd Fk1d Att1d Objd En1d (map_src M) v c t t' ->
      obs_equal Vd Tyd Symd Fk2d Att2d Objd En2d (map_dst M) v c2 u u'.
  Proof.
    intros Hre c c2 v tau t t' u u' Hc Hu Hu' He. unfold obs_equal in *.
    assert (Hci : cimg [(v, inr c)] = Some [(v, inr c2)]).
    { cbn. rewrite Hc. reflexivity. }
    exact (provable_main Hre _ _ t t' u u' Hci Hu Hu' He).
  Qed.

End Main.
