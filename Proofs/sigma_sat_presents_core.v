(* Helper for sigma-sat-presents: a copy of Proofs/base_saturate_correct.v
   generalised so the run being justified is over sigma_collage I (only
   the instance equations are read by en_eqs_of_col), while the theory
   is that of inst_collage I. Originally: Proofs for piece base-saturate-correct. Statements:
   Spec/base_saturate_correct.v.
   Part 1: sat_en_conservative (the entity-side collage proves the same
   equations between entity-sorted ground terms as the whole collage). *)
From Stdlib Require Import List Bool PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_saturate_correct Spec.sigma_tables.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.base_saturate.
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

Section Conservative.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (sum Ty En).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctx := (list (V * srt)).
  Local Abbreviation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).
  Local Abbreviation HE := (head_eqb Ty Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).
  Local Abbreviation CL := (ctx_lookup V Ty En V_eq_dec).
  Local Abbreviation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).
  Local Abbreviation SO := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).
  Local Abbreviation PV := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).
  Local Abbreviation WS := (well_sorted_gen V Ty En Sym Fk Att Gen Sk Obj
                          V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).
  Local Abbreviation SSUB := (sort_subst V Ty En Sym Fk Att Gen Sk Obj
                          V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).

  (* ---------------- symbol table lookups ---------------- *)

  Lemma sl_app (h : hd) l1 l2 :
    SL h (l1 ++ l2) = match SL h l1 with Some v => Some v | None => SL h l2 end.
  Proof.
    induction l1 as [|[h' v'] l1 IH]; simpl; [reflexivity|].
    destruct (HE h h'); [reflexivity|exact IH].
  Qed.

  Lemma he_eq (h h' : hd) : HE h h' = true -> h = h'.
  Proof.
    destruct h, h'; simpl; intro H; try discriminate;
      repeat match goal with
             | H : context [if ?d then _ else _] |- _ => destruct d; subst
             end; try discriminate; reflexivity.
  Qed.

  Lemma sl_in (h : hd) l v : SL h l = Some v -> In (h, v) l.
  Proof.
    induction l as [|[h' v'] l IH]; simpl; intro H; [discriminate|].
    destruct (HE h h') eqn:E.
    - apply he_eq in E. subst. inversion H; subst. left; reflexivity.
    - right. apply IH, H.
  Qed.

  Lemma sl_map_none {A : Type} (h : hd) (F : A -> hd * (list srt * srt)) l :
    (forall a, HE h (fst (F a)) = false) -> SL h (map F l) = None.
  Proof.
    intro Hf. induction l as [|a l IH]; simpl; [reflexivity|].
    specialize (Hf a). destruct (F a) as [h' v]. simpl in Hf. rewrite Hf. exact IH.
  Qed.

  Lemma fk_lookup (X : col) k :
    SL (h_fk k) (kb_syms_of X) = SL (h_fk k) (kb_fk_entries X).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (A1 : SL (h_fk k) (kb_obj_entries X) = None)
      by (unfold kb_obj_entries; apply sl_map_none; intros; reflexivity).
    assert (A2 : SL (h_fk k) (kb_sym_entries X) = None)
      by (unfold kb_sym_entries; apply sl_map_none; intros; reflexivity).
    assert (A3 : SL (h_fk k) (kb_att_entries X) = None)
      by (unfold kb_att_entries; apply sl_map_none; intros; reflexivity).
    assert (A4 : SL (h_fk k) (kb_gen_entries X) = None)
      by (unfold kb_gen_entries; apply sl_map_none; intros; reflexivity).
    assert (A5 : SL (h_fk k) (kb_sk_entries X) = None)
      by (unfold kb_sk_entries; apply sl_map_none; intros; reflexivity).
    rewrite A1, A2, A3, A4, A5.
    destruct (SL (h_fk k) (kb_fk_entries X)); reflexivity.
  Qed.

  Lemma gen_lookup (X : col) g :
    SL (h_gen g) (kb_syms_of X) = SL (h_gen g) (kb_gen_entries X).
  Proof.
    unfold kb_syms_of. rewrite !sl_app.
    assert (A1 : SL (h_gen g) (kb_obj_entries X) = None)
      by (unfold kb_obj_entries; apply sl_map_none; intros; reflexivity).
    assert (A2 : SL (h_gen g) (kb_sym_entries X) = None)
      by (unfold kb_sym_entries; apply sl_map_none; intros; reflexivity).
    assert (A3 : SL (h_gen g) (kb_fk_entries X) = None)
      by (unfold kb_fk_entries; apply sl_map_none; intros; reflexivity).
    assert (A4 : SL (h_gen g) (kb_att_entries X) = None)
      by (unfold kb_att_entries; apply sl_map_none; intros; reflexivity).
    assert (A5 : SL (h_gen g) (kb_sk_entries X) = None)
      by (unfold kb_sk_entries; apply sl_map_none; intros; reflexivity).
    rewrite A1, A2, A3, A4, A5.
    destruct (SL (h_gen g) (kb_gen_entries X)); reflexivity.
  Qed.

  Definition shape (h : hd) (ss : list srt) (r : srt) : Prop :=
    match h with
    | h_fk _ => exists e1 e2, ss = [inr e1] /\ r = inr e2
    | h_gen _ => exists e, ss = [] /\ r = inr e
    | _ => exists ty, r = inl ty
    end.

  Lemma syms_shape (X : col) h ss r :
    In (h, (ss, r)) (kb_syms_of X) -> shape h ss r.
  Proof.
    unfold kb_syms_of. intro H. repeat rewrite in_app_iff in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]];
      unfold kb_obj_entries, kb_sym_entries, kb_fk_entries, kb_att_entries,
             kb_gen_entries, kb_sk_entries in H;
      apply in_map_iff in H as [p [Hp _]]; inversion Hp; subst; simpl; eauto.
  Qed.

  Lemma sl_shape (X : col) h ss r :
    SL h (kb_syms_of X) = Some (ss, r) -> shape h ss r.
  Proof. intro H. apply sl_in in H. eapply syms_shape; exact H. Qed.

  Lemma srt_eqb_true (s s' : srt) : srt_eqb Ty_eq_dec En_eq_dec s s' = true -> s = s'.
  Proof.
    destruct s, s'; simpl; try discriminate;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      intro H; try discriminate; subst; reflexivity.
  Qed.

  Lemma srt_eqb_refl (s : srt) : srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s; simpl;
      match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  (* ---------------- entity-sorted terms ---------------- *)

  Lemma ks_inr_shape (X : col) (c : ctx) (t : tm) e :
    KS (kb_syms_of X) c t = Some (inr e) ->
    (exists x, t = t_var x /\ CL x c = Some (inr e)) \/
    (exists k u e1, t = t_fk k u /\
       SL (h_fk k) (kb_fk_entries X) = Some ([inr e1], inr e) /\
       KS (kb_syms_of X) c u = Some (inr e1)) \/
    (exists g, t = t_gen g /\ SL (h_gen g) (kb_gen_entries X) = Some ([], inr e)).
  Proof.
    destruct t as [x|f args|a u|k u|g|s|o ty]; simpl; intro H.
    - left. eauto.
    - exfalso.
      destruct (SL (h_sym f) (kb_syms_of X)) as [[ss r]|] eqn:E; [|discriminate].
      apply sl_shape in E. destruct E as [ty ->].
      match goal with H : context [if ?b then _ else _] |- _ => destruct b end;
        discriminate.
    - exfalso.
      destruct (SL (h_att a) (kb_syms_of X)) as [[[|s0 [|s1 ss]] r]|] eqn:E;
        try discriminate.
      apply sl_shape in E. destruct E as [ty ->].
      destruct (KS (kb_syms_of X) c u); [|discriminate].
      destruct (srt_eqb _ _ _ _); discriminate.
    - right; left.
      rewrite fk_lookup in H.
      destruct (SL (h_fk k) (kb_fk_entries X)) as [[[|s0 [|s1 ss]] r]|] eqn:E;
        try discriminate.
      destruct (KS (kb_syms_of X) c u) as [s'|] eqn:Eu; [|discriminate].
      destruct (srt_eqb _ _ s0 s') eqn:Es; [|discriminate].
      apply srt_eqb_true in Es. subst s'. inversion H; subst r.
      pose proof E as E'. rewrite <- fk_lookup in E'. apply sl_shape in E'.
      destruct E' as (e1 & e2 & Hs & _). inversion Hs; subst s0.
      exists k, u, e1. auto.
    - right; right. rewrite gen_lookup in H.
      destruct (SL (h_gen g) (kb_gen_entries X)) as [[[|s0 ss] r]|] eqn:E;
        try discriminate.
      inversion H; subst. eauto.
    - exfalso.
      destruct (SL (h_sk s) (kb_syms_of X)) as [[[|s0 ss] r]|] eqn:E;
        try discriminate.
      inversion H; subst. apply sl_shape in E. destruct E as [ty Ht]; discriminate.
    - exfalso.
      destruct (SL (h_obj o ty) (kb_syms_of X)) as [[[|s0 ss] r]|] eqn:E;
        try discriminate.
      inversion H; subst. apply sl_shape in E. destruct E as [ty' Ht]; discriminate.
  Qed.

  Lemma ks_fk (X : col) c k u e1 e :
    SL (h_fk k) (kb_fk_entries X) = Some ([inr e1], inr e) ->
    KS (kb_syms_of X) c u = Some (inr e1) ->
    KS (kb_syms_of X) c (t_fk k u) = Some (inr e).
  Proof.
    intros Hk Hu. simpl. rewrite fk_lookup, Hk, Hu.
    rewrite srt_eqb_refl. reflexivity.
  Qed.

  Lemma ks_gen (X : col) c g e :
    SL (h_gen g) (kb_gen_entries X) = Some ([], inr e) ->
    KS (kb_syms_of X) c (t_gen g) = Some (inr e).
  Proof. intros Hg. simpl. rewrite gen_lookup, Hg. reflexivity. Qed.

  Lemma transfer (X Y : col) (c1 c2 : ctx) :
    col_fks X = col_fks Y -> col_gens X = col_gens Y ->
    (forall x e, CL x c1 = Some (inr e) -> CL x c2 = Some (inr e)) ->
    forall t e, KS (kb_syms_of X) c1 t = Some (inr e) ->
                KS (kb_syms_of Y) c2 t = Some (inr e).
  Proof.
    intros Hf Hg Hc t. induction t as [x|f args|a u IH|k u IH|g|s|o ty];
      intros e H; apply ks_inr_shape in H;
      destruct H as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg')]];
      try discriminate.
    - inversion Ht; subst. simpl. apply Hc, Hx.
    - inversion Ht; subst. apply ks_fk with e1.
      + unfold kb_fk_entries in *. rewrite <- Hf. exact Hk.
      + apply IH, Hu.
    - inversion Ht; subst. apply ks_gen.
      unfold kb_gen_entries in *. rewrite <- Hg. exact Hg'.
  Qed.

  Lemma fk_arg (X : col) c k u e :
    KS (kb_syms_of X) c (t_fk k u) = Some (inr e) ->
    exists e1, KS (kb_syms_of X) c u = Some (inr e1).
  Proof.
    intro H. apply ks_inr_shape in H.
    destruct H as [(x' & Ht & _)|[(k' & u' & e1 & Ht & _ & Hu)|(g' & Ht & _)]];
      try discriminate.
    inversion Ht; subst. eauto.
  Qed.

  Lemma htt_inr (X : col) (t : tm) e :
    KS (kb_syms_of X) [] t = Some (inr e) -> has_type_type t = Some false.
  Proof.
    revert e. induction t as [x|f args|a u IH|k u IH|g|s|o ty]; intros e H;
      apply ks_inr_shape in H;
      destruct H as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg')]];
      try discriminate.
    - inversion Ht; subst. simpl. eapply IH; exact Hu.
    - reflexivity.
  Qed.

  Lemma cl_ts_inl (c : list (V * Ty)) x s :
    CL x (ts_ctx_to_col c) = Some s -> exists ty, s = inl ty.
  Proof.
    induction c as [|[y ty] c IH]; simpl; intro H; [discriminate|].
    destruct (V_eq_dec x y); [inversion H; eauto|auto].
  Qed.

  Lemma ts_lift_not_inr (X : col) c (l : ts_term V Ty Sym Obj) e :
    KS (kb_syms_of X) (ts_ctx_to_col c) (col_ts_lift l) = Some (inr e) -> False.
  Proof.
    intro H. apply ks_inr_shape in H.
    destruct l; simpl in H;
      try match goal with a : Empty_set |- _ => destruct a end;
      destruct H as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg')]];
      try discriminate.
    inversion Ht; subst. apply cl_ts_inl in Hx. destruct Hx; discriminate.
  Qed.

  Lemma sch_lift_entity (X : col) c (l : sch_term V Ty Sym Fk Att Obj) e :
    KS (kb_syms_of X) c (col_sch_lift l) = Some (inr e) ->
    sch_side_is_entity l = true.
  Proof.
    intro H. apply ks_inr_shape in H.
    destruct l; simpl in H;
      try match goal with a : Empty_set |- _ => destruct a end;
      try reflexivity;
      destruct H as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg')]];
      discriminate.
  Qed.

  (* ---------------- the entity equations of the instance ---------------- *)

  Lemma eec_sub (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj)) r :
    en_eqs_of_col es = run_ok r -> forall e, In e r -> In e es.
  Proof.
    revert r. induction es as [|e0 es IH]; simpl; intros r H e He.
    - inversion H; subst. destruct He.
    - destruct (ceq_ctx e0); [|right; eapply IH; eauto].
      destruct (has_type_type (ceq_lhs e0)) as [[|]|]; try discriminate.
      + right; eapply IH; eauto.
      + destruct (en_eqs_of_col es) as [r'|w] eqn:E; [|discriminate].
        inversion H; subst. destruct He as [He|He]; [left; auto|right; eapply IH; eauto].
  Qed.

  Lemma eec_in (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj)) r e :
    en_eqs_of_col es = run_ok r -> In e es -> ceq_ctx e = [] ->
    has_type_type (ceq_lhs e) = Some false -> In e r.
  Proof.
    revert r. induction es as [|e0 es IH]; simpl; intros r H He Hc Hh; [destruct He|].
    destruct He as [<-|He].
    - rewrite Hc, Hh in H.
      destruct (en_eqs_of_col es); inversion H; subst. left; reflexivity.
    - destruct (ceq_ctx e0); [|eapply IH; eauto].
      destruct (has_type_type (ceq_lhs e0)) as [[|]|]; try discriminate.
      + eapply IH; eauto.
      + destruct (en_eqs_of_col es) as [r'|w] eqn:E; [|discriminate].
        inversion H; subst. right. eapply IH; eauto.
  Qed.

  (* ---------------- contexts: keep the entity-sorted entries ---------------- *)

  Fixpoint c_ent (c : ctx) : ctx :=
    match c with
    | [] => []
    | (x, inl _) :: c' =>
        filter (fun p => if V_eq_dec (fst p) x then false else true) (c_ent c')
    | (x, inr e) :: c' => (x, inr e) :: c_ent c'
    end.

  Lemma cl_filter x y (l : ctx) :
    CL x (filter (fun p => if V_eq_dec (fst p) y then false else true) l)
    = if V_eq_dec x y then None else CL x l.
  Proof.
    induction l as [|[z s] l IH]; simpl.
    - destruct (V_eq_dec x y); reflexivity.
    - destruct (V_eq_dec z y) as [->|Hzy]; simpl.
      + rewrite IH. destruct (V_eq_dec x y); [reflexivity|].
        destruct (V_eq_dec x y); [contradiction|reflexivity].
      + destruct (V_eq_dec x z) as [->|Hxz].
        * destruct (V_eq_dec z y); [contradiction|reflexivity].
        * exact IH.
  Qed.

  Lemma cl_c_ent x (c : ctx) :
    CL x (c_ent c) = match CL x c with Some (inr e) => Some (inr e) | _ => None end.
  Proof.
    induction c as [|[y [ty|e]] c IH]; simpl; [reflexivity| |].
    - rewrite cl_filter. destruct (V_eq_dec x y); [reflexivity|exact IH].
    - destruct (V_eq_dec x y); [reflexivity|exact IH].
  Qed.

  Lemma in_c_ent x s (c : ctx) : In (x, s) (c_ent c) -> In (x, s) c /\ exists e, s = inr e.
  Proof.
    induction c as [|[y [ty|e]] c IH]; simpl; intro H; [destruct H| |].
    - apply filter_In in H as [H _]. destruct (IH H) as [H1 H2]. split; [right|]; auto.
    - destruct H as [H|H].
      + inversion H; subst. split; [left; reflexivity|eauto].
      + destruct (IH H) as [H1 H2]. split; [right|]; auto.
  Qed.

  Lemma cl_in x s (c : ctx) : CL x c = Some s -> In (x, s) c.
  Proof.
    induction c as [|[y s'] c IH]; simpl; intro H; [discriminate|].
    destruct (V_eq_dec x y); [inversion H; subst; left; reflexivity|right; auto].
  Qed.

  (* ---------------- the two collages ---------------- *)

  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj).
  Variable Hes : en_eqs_of_col (map (@inst_eq_to_col V Ty En Sym Fk Att Gen Sk Obj) (inst_eqs I)) = run_ok es.

  Local Abbreviation FC := (inst_collage I).
  Local Abbreviation ZC := (Build_collage (Build_base_sig [] []) (sch_ens (inst_sch I)) []
                          (sch_fks (inst_sch I)) (col_gens (inst_collage I)) []
                          (en_eqs_of_sch (inst_sch I) ++ es) : col).
  Local Abbreviation F := (col_to_kb FC).
  Local Abbreviation Z := (col_to_kb ZC).

  Lemma tr_ZF c t e : KS (kb_syms_of ZC) c t = Some (inr e) ->
                      KS (kb_syms_of FC) c t = Some (inr e).
  Proof. apply transfer; auto. Qed.

  Lemma tr_FZ c t e : KS (kb_syms_of FC) c t = Some (inr e) ->
                      KS (kb_syms_of ZC) (c_ent c) t = Some (inr e).
  Proof.
    apply transfer; auto. intros x e' H. rewrite cl_c_ent, H. reflexivity.
  Qed.

  Lemma tysZ s : In s (kb_tys_of ZC) -> exists e, s = inr e /\ In e (sch_ens (inst_sch I)).
  Proof.
    unfold kb_tys_of. simpl. intro H. apply in_map_iff in H as [e [<- H]]. eauto.
  Qed.

  Lemma tysF e : In (inr e) (kb_tys_of FC) -> In e (sch_ens (inst_sch I)).
  Proof.
    unfold kb_tys_of. intro H. apply in_app_iff in H as [H|H];
      apply in_map_iff in H as [x [Hx H]]; inversion Hx; subst; exact H.
  Qed.

  Lemma decl_ZF c : ctx_declared Z c -> ctx_declared F c.
  Proof.
    intros Hd x s Hin. destruct (tysZ _ (Hd x s Hin)) as [e [-> He]].
    simpl. unfold kb_tys_of. apply in_app_iff. right. apply in_map. exact He.
  Qed.

  Lemma decl_FZ c : ctx_declared F c -> ctx_declared Z (c_ent c).
  Proof.
    intros Hd x s Hin. apply in_c_ent in Hin as [Hin [e ->]].
    apply Hd, tysF in Hin. simpl. unfold kb_tys_of. simpl. apply in_map. exact Hin.
  Qed.

  Lemma eqs_ZF eq : In eq (kb_eqs Z) -> In eq (kb_eqs F).
  Proof.
    simpl. intro H. apply in_map_iff in H as [x [<- H]]. apply in_map.
    apply in_app_iff in H as [H|H].
    - unfold en_eqs_of_sch in H. apply in_map_iff in H as [y [<- H]].
      apply filter_In in H as [H _]. simpl. apply in_app_iff. left.
      apply in_app_iff. left. apply in_map. exact H.
    - apply eec_sub with (e := x) in Hes; [|exact H].
      simpl. apply in_app_iff. right. exact Hes.
  Qed.

  Lemma z_to_f c t t' :
    PV Z c t t' -> forall e, SO Z c t = Some (inr e) -> PV F c t t'.
  Proof.
    intro H.
    induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                   | c l r s Hin Hd Hl Hr | c f ts us s Hd Hargs H1 H2
                   | c a u u' s H IH H1 H2 | c k u u' s H IH H1 H2
                   | gamma theta t t' sigma H IH Hd Hm]; intros e He.
    - apply pv_refl with (s := inr e); [apply decl_ZF, Hd|apply tr_ZF, He].
    - destruct (WS _ _ _ _ H) as [_ [s [Hs1 Hs2]]].
      rewrite He in Hs2. inversion Hs2; subst s. apply pv_symm. eapply IH; exact Hs1.
    - destruct (WS _ _ _ _ H1) as [_ [s [Hs1 Hs2]]].
      rewrite He in Hs1. inversion Hs1; subst s.
      eapply pv_trans; [eapply IH1; exact He|eapply IH2; exact Hs2].
    - rewrite He in Hl. inversion Hl; subst s.
      apply pv_ax with (s := inr e).
      + apply eqs_ZF, Hin.
      + apply decl_ZF, Hd.
      + apply tr_ZF, He.
      + apply tr_ZF, Hr.
    - exfalso. apply ks_inr_shape in He.
      destruct He as [(? & Ht & _)|[(? & ? & ? & Ht & _)|(? & Ht & _)]]; discriminate.
    - exfalso. apply ks_inr_shape in He.
      destruct He as [(? & Ht & _)|[(? & ? & ? & Ht & _)|(? & Ht & _)]]; discriminate.
    - rewrite He in H1. inversion H1; subst s.
      destruct (fk_arg _ _ _ _ _ He) as [e1 Hu].
      apply pv_fk with (s := inr e).
      + eapply IH; exact Hu.
      + apply tr_ZF, He.
      + apply tr_ZF, H2.
    - destruct (WS _ _ _ _ H) as [Hdt [s [Hs1 Hs2]]].
      pose proof (SSUB _ gamma theta sigma Hm t) as A. rewrite Hs1 in A.
      rewrite (A ltac:(discriminate)) in He. inversion He; subst s.
      apply pv_subst with (theta := theta).
      + eapply IH; exact Hs1.
      + apply decl_ZF, Hd.
      + intros x s Hx. simpl in Hx.
        destruct (tysZ s (Hdt x s (cl_in _ _ _ Hx))) as [e' [-> _]].
        apply tr_ZF. apply (Hm x (inr e')). exact Hx.
  Qed.

  Lemma f_to_z c t t' :
    PV F c t t' -> forall e, SO F c t = Some (inr e) -> PV Z (c_ent c) t t'.
  Proof.
    intro H.
    induction H as [c t s Hd Hs | c t t' H IH | c t t' t'' H1 IH1 H2 IH2
                   | c l r s Hin Hd Hl Hr | c f ts us s Hd Hargs H1 H2
                   | c a u u' s H IH H1 H2 | c k u u' s H IH H1 H2
                   | gamma theta t t' sigma H IH Hd Hm]; intros e He.
    - apply pv_refl with (s := inr e); [apply decl_FZ, Hd|apply tr_FZ, He].
    - destruct (WS _ _ _ _ H) as [_ [s [Hs1 Hs2]]].
      rewrite He in Hs2. inversion Hs2; subst s. apply pv_symm. eapply IH; exact Hs1.
    - destruct (WS _ _ _ _ H1) as [_ [s [Hs1 Hs2]]].
      rewrite He in Hs1. inversion Hs1; subst s.
      eapply pv_trans; [eapply IH1; exact He|eapply IH2; exact Hs2].
    - rewrite He in Hl. inversion Hl; subst s.
      simpl in Hin. apply in_map_iff in Hin as [q [Hq Hin]].
      apply in_app_iff in Hin as [Hin|Hin]; [apply in_app_iff in Hin as [Hin|Hin]|].
      + (* a schema equation *)
        apply in_map_iff in Hin as [se [<- Hse]].
        unfold col_eq_to_kb, sch_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        assert (Hent : sch_side_is_entity (sch_eq_lhs se) = true)
          by (eapply sch_lift_entity; exact He).
        change (c_ent [(sch_eq_var se, @inr Ty En (sch_eq_en se))])
          with [(sch_eq_var se, @inr Ty En (sch_eq_en se))].
        apply pv_ax with (s := inr e).
        * simpl. apply in_map_iff. exists (sch_eq_to_col se). split; [reflexivity|].
          apply in_app_iff. left. unfold en_eqs_of_sch. apply in_map.
          apply filter_In. split; assumption.
        * apply (decl_FZ _ Hd).
        * apply (tr_FZ _ _ _ He).
        * apply (tr_FZ _ _ _ Hr).
      + (* a typeside equation *)
        exfalso. apply in_map_iff in Hin as [te [<- _]].
        unfold col_eq_to_kb, ts_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        eapply ts_lift_not_inr; exact He.
      + (* an instance equation *)
        apply in_map_iff in Hin as [ie [<- Hie]].
        unfold col_eq_to_kb, inst_eq_to_col in Hq. simpl in Hq. inversion Hq; subst c l r.
        change (c_ent []) with (@nil (V * srt)).
        apply pv_ax with (s := inr e).
        * simpl. apply in_map_iff. exists (inst_eq_to_col ie). split; [reflexivity|].
          apply in_app_iff. right. eapply eec_in; [exact Hes| | reflexivity|].
          -- apply in_map. exact Hie.
          -- simpl. eapply htt_inr; exact He.
        * apply (decl_FZ [] Hd).
        * apply (tr_FZ [] _ _ He).
        * apply (tr_FZ [] _ _ Hr).
    - exfalso. apply ks_inr_shape in He.
      destruct He as [(? & Ht & _)|[(? & ? & ? & Ht & _)|(? & Ht & _)]]; discriminate.
    - exfalso. apply ks_inr_shape in He.
      destruct He as [(? & Ht & _)|[(? & ? & ? & Ht & _)|(? & Ht & _)]]; discriminate.
    - rewrite He in H1. inversion H1; subst s.
      destruct (fk_arg _ _ _ _ _ He) as [e1 Hu].
      apply pv_fk with (s := inr e).
      + eapply IH; exact Hu.
      + apply tr_FZ, He.
      + apply tr_FZ, H2.
    - destruct (WS _ _ _ _ H) as [Hdt [s [Hs1 Hs2]]].
      pose proof (SSUB _ gamma theta sigma Hm t) as A. rewrite Hs1 in A.
      rewrite (A ltac:(discriminate)) in He. inversion He; subst s.
      apply pv_subst with (theta := c_ent theta).
      + eapply IH; exact Hs1.
      + apply decl_FZ, Hd.
      + intros x s Hx. change (CL x (c_ent theta) = Some s) in Hx. rewrite cl_c_ent in Hx.
        destruct (CL x theta) as [[ty|e']|] eqn:E; try discriminate.
        inversion Hx; subst s.
        apply tr_FZ. apply (Hm x (inr e')). exact E.
  Qed.

End Conservative.

Definition sat_en_conservative_sigma : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (en : En) (t u : term V Ty Sym Fk Att Gen Sk Obj),
    sat_en_collage (inst_sch I) (sigma_collage I)
      = Spec.base_saturate.run_ok Z ->
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec En_eq_dec I en t ->
    (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory Z) [] t u
     <-> pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I t u).

Lemma sat_en_conservative_proof : sat_en_conservative_sigma.
Proof.
  unfold sat_en_conservative_sigma, pres_provable, pres_en_term, col_theory.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
         I Z en t u HZ Ht.
  unfold sat_en_collage in HZ.
  destruct (en_eqs_of_col (col_eqs (sigma_collage I))) as [es|w] eqn:Es;
    [|discriminate].
  inversion HZ; subst Z. clear HZ.
  split; intro H.
  - eapply z_to_f; [exact Es|exact H|].
    exact (tr_FZ V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
             I es [] t en Ht).
  - exact (f_to_z V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
             I es Es [] t u H en Ht).
Qed.

Print Assumptions sat_en_conservative_proof.

(* ================================================================== *)
(* Part 2: saturate_correct.                                            *)
(* An extra loop invariant (in the style of pi_repr's PathInv): row ids *)
(* are distinct and below fresh, every row is typed, and every fks     *)
(* entry links fk(representative) to its target row through nfs.      *)
(* ================================================================== *)

Lemma nodup_snoc {A : Type} (l : list A) (a : A) :
  NoDup l -> ~ In a l -> NoDup (l ++ [a]).
Proof.
  induction l as [|b l IH]; simpl; intros H Hn.
  - constructor; [intros []|constructor].
  - inversion H; subst. constructor.
    + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
      * contradiction.
      * apply Hn. left. symmetry. exact Hin.
    + apply IH; [assumption|]. intro Hin. apply Hn. right. exact Hin.
Qed.

Lemma nodup_fun {B : Type} (l : list (nat * B)) x a b :
  NoDup (map fst l) -> In (x, a) l -> In (x, b) l -> a = b.
Proof.
  induction l as [|[y c] l IH]; simpl; intros Hn Ha Hb; [contradiction|].
  inversion Hn as [|? ? Hni Hn']; subst.
  destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb].
  - inversion Ha; inversion Hb; subst; reflexivity.
  - inversion Ha; subst. exfalso. apply Hni. apply in_map_iff.
    eexists; split; [|exact Hb]; reflexivity.
  - inversion Hb; subst. exfalso. apply Hni. apply in_map_iff.
    eexists; split; [|exact Ha]; reflexivity.
  - eapply IH; eauto.
Qed.

Lemma key_first (A B : Type) (dec : forall x y : A, {x = y} + {x <> y})
    (l : list (A * B)) k v :
  key_lookup dec k l = Some v -> In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [E|N]; intro H.
  - injection H as <-. subst. left. reflexivity.
  - right. apply filter_In. split; [apply IH, H|]. simpl.
    destruct (dec k k') as [E|_]; [contradiction|reflexivity].
Qed.

Section SatX.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Variable sc : schema V Ty En Sym Fk Att Obj.
Variable TY : En -> TM -> Prop.
Variable TY_fk : forall e1 e2 fk t, TY e1 t ->
  key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2) -> TY e2 (t_fk fk t).

Definition XInv (st : SS) : Prop :=
  NoDup (map fst (st_rows st)) /\
  (forall x e t, In (x, (e, t)) (st_rows st) -> x < st_fresh st) /\
  (forall x e t, In (x, (e, t)) (st_rows st) -> TY e t) /\
  (forall x m, In (x, m) (st_fks st) -> exists e t, In (x, (e, t)) (st_rows st) /\
     forall fk y, In (fk, y) m -> In (t_fk fk t, y) (st_nfs st)).

Definition Gr (st st' : SS) : Prop :=
  (forall r, In r (st_rows st) -> In r (st_rows st')) /\
  (forall p, In p (st_nfs st) -> In p (st_nfs st')).

Lemma Gr_refl (st : SS) : Gr st st.
Proof. split; intros; assumption. Qed.

Lemma Gr_trans (a b c : SS) : Gr a b -> Gr b c -> Gr a c.
Proof. intros [A1 A2] [B1 B2]. split; auto. Qed.

Lemma XInv_grow (st st' : SS) :
  XInv st -> st_rows st' = st_rows st -> st_fks st' = st_fks st ->
  st_fresh st' = st_fresh st ->
  (forall p, In p (st_nfs st) -> In p (st_nfs st')) -> XInv st'.
Proof.
  intros [A [B [C D]]] R F L N. unfold XInv. rewrite R, F, L.
  refine (conj A (conj B (conj C _))).
  intros x m H. destruct (D x m H) as (e & t & Hr & Hm).
  exists e, t. split; [exact Hr|]. intros fk y Hy. apply N, Hm, Hy.
Qed.

Lemma XInv_init (fuel : nat) : XInv (mk_sat_state [] [] [] 0 fuel).
Proof.
  unfold XInv; cbn [st_rows st_fks st_nfs st_fresh].
  split; [constructor|]. repeat split; intros; simpl in *; contradiction.
Qed.

Lemma nf0_x (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  st_rows st' = st_rows st /\ st_fks st' = st_fks st /\ st_fresh st' = st_fresh st /\
  (forall p, In p (st_nfs st) -> In p (st_nfs st')) /\
  (forall y, o = Some y -> In (t, y) (st_nfs st')).
Proof.
  rewrite nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|] eqn:EL.
  - intro H. inversion H; subst.
    refine (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun p h => h) _)))).
    intros y Hy. injection Hy as <-.
    exact (nfs_lookup_some Fk_eq_dec Gen_eq_dec _ _ _ EL).
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w];
      intro H; try discriminate H; inversion H; subst;
      cbn [st_rows st_fks st_fresh st_nfs].
    + refine (conj eq_refl (conj eq_refl (conj eq_refl (conj _ _)))).
      * intros p h. apply in_or_app. left. exact h.
      * intros y Hy. injection Hy as <-. apply in_or_app. right. left. reflexivity.
    + refine (conj eq_refl (conj eq_refl (conj eq_refl (conj (fun p h => h) _)))).
      intros y Hy. discriminate Hy.
Qed.

Lemma fks_from_key (en e : En) (fk : Fk) :
  In (fk, e) (fks_from En_eq_dec Fk_eq_dec sc en) ->
  key_lookup Fk_eq_dec fk (sch_fks sc) = Some (en, e).
Proof.
  intro Hf. unfold fks_from in Hf. apply in_map_iff in Hf.
  destruct Hf as [[k' [e1 e2]] [Heq Hin]]. simpl in Heq.
  injection Heq as Hk He. subst k' e2.
  apply filter_In in Hin. destruct Hin as [Hin Hf].
  revert Hf. simpl. destruct (En_eq_dec e1 en) as [E|N]; intro Hf.
  - subst e1. exact (first_keys_key _ _ Fk_eq_dec (sch_fks sc) _ _ Hin).
  - simpl in Hf. discriminate Hf.
Qed.

Definition AddX (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    TY en t -> XInv st -> XInv st' /\ Gr st st'.

Lemma go_x (q : QF) (n' : nat) (IH : AddX q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t fs st acc = run_ok (st3, m) ->
    (forall fk e, In (fk, e) fs -> TY e (t_fk fk t)) ->
    XInv st ->
    (forall fk y, In (fk, y) acc -> In (t_fk fk t, y) (st_nfs st)) ->
    XInv st3 /\ Gr st st3 /\
    (forall fk y, In (fk, y) m -> In (t_fk fk t, y) (st_nfs st3)).
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H Hfs HX Hacc.
  - rewrite go_nil in H. inversion H; subst.
    refine (conj HX (conj (Gr_refl _) _)).
    intros fk y Hy. apply Hacc. apply in_rev. exact Hy.
  - rewrite go_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (IH st e (t_fk fk t) st1 b Ea (Hfs fk e (or_introl eq_refl)) HX)
      as [HX1 G1].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    destruct (nf0_x _ _ _ _ _ _ Enf) as (R2 & F2 & L2 & N2 & Y2).
    pose proof (XInv_grow st1 st2 HX1 R2 F2 L2 N2) as HX2.
    assert (G2 : Gr st1 st2).
    { split; [intros r h; rewrite R2; exact h | exact N2]. }
    assert (Hacc2 : forall fk0 y0, In (fk0, y0) ((fk, y) :: acc) ->
                      In (t_fk fk0 t, y0) (st_nfs st2)).
    { intros fk0 y0 [Hh|Hh].
      - injection Hh as <- <-. exact (Y2 y eq_refl).
      - apply N2. apply (proj2 G1). apply Hacc. exact Hh. }
    destruct (IHfs st2 ((fk, y) :: acc) st3 m H
                (fun fk0 e0 h => Hfs fk0 e0 (or_intror h)) HX2 Hacc2)
      as [HX3 [G3 M3]].
    exact (conj HX3 (conj (Gr_trans _ _ _ G1 (Gr_trans _ _ _ G2 G3)) M3)).
Qed.

Lemma add_x (q : QF) : forall n, AddX q n.
Proof.
  induction n as [|n' IH]; unfold AddX; intros st en t st' b H Ht HX.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    assert (HX0 : XInv (dec1 st k)) by exact HX.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + destruct (nf0_x _ _ _ _ _ _ E1) as (R1 & F1 & L1 & N1 & _).
      inversion H; subst.
      split; [exact (XInv_grow _ _ HX0 R1 F1 L1 N1)|].
      split; [intros r h; rewrite R1; exact h | exact N1].
    + destruct (nf0_x _ _ _ _ _ _ E1) as (R1 & F1 & L1 & N1 & _).
      pose proof (XInv_grow _ _ HX0 R1 F1 L1 N1) as HX1.
      assert (G1 : Gr st st1).
      { split; [intros r h; rewrite R1; exact h | exact N1]. }
      revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' t
                  (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst.
      assert (HXn : XInv (newst st1 en t)).
      { destruct HX1 as [A [B [C D]]].
        unfold XInv, newst; cbn [st_rows st_fks st_nfs st_fresh].
        split; [|split; [|split]].
        - rewrite map_app. apply nodup_snoc; [exact A|].
          intro Hin. apply in_map_iff in Hin.
          destruct Hin as [[x [e0 t0]] [Hx Hin]].
          simpl in Hx. subst x. pose proof (B _ _ _ Hin). lia.
        - intros x e0 t0 Hin. apply in_app_or in Hin.
          destruct Hin as [Hin|[Hin|[]]].
          + pose proof (B _ _ _ Hin). lia.
          + inversion Hin; subst. lia.
        - intros x e0 t0 Hin. apply in_app_or in Hin.
          destruct Hin as [Hin|[Hin|[]]].
          + exact (C _ _ _ Hin).
          + inversion Hin; subst. exact Ht.
        - intros x m0 Hin. destruct (D x m0 Hin) as (e0 & t0 & Hr & Hm).
          exists e0, t0. split; [apply in_or_app; left; exact Hr|].
          intros fk y Hy. apply in_or_app. left. exact (Hm fk y Hy). }
      assert (Gn : Gr st1 (newst st1 en t)).
      { split; intros p h; unfold newst; cbn [st_rows st_nfs];
          apply in_or_app; left; exact h. }
      destruct (go_x q n' IH t _ _ _ _ _ E3
                  (fun fk e h => TY_fk en e fk t Ht (fks_from_key en e fk h)) HXn
                  (fun fk y (h : In (fk, y) []) => False_ind _ h)) as [HX3 [G3 M3]].
      assert (Hrow : In (st_fresh st1, (en, t)) (st_rows st3)).
      { apply (proj1 G3). unfold newst; cbn [st_rows].
        apply in_or_app. right. left. reflexivity. }
      split.
      * destruct HX3 as [A [B [C D]]].
        unfold XInv, finst; cbn [st_rows st_fks st_nfs st_fresh].
        refine (conj A (conj B (conj C _))).
        intros x m0 Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
        -- exact (D x m0 Hin).
        -- inversion Hin; subst. exists en, t. split; [exact Hrow|exact M3].
      * apply Gr_trans with st1; [exact G1|].
        apply Gr_trans with (newst st1 en t); [exact Gn|].
        split; intros p h; unfold finst; cbn [st_rows st_nfs];
          [apply (proj1 G3) | apply (proj2 G3)]; exact h.
Qed.

Lemma lg_x (q : QF) (n : nat) (HA : AddX q n) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n gs st ch = run_ok (st', ch') ->
    (forall g0 e, In (g0, e) gs -> TY e (t_gen g0)) ->
    XInv st -> XInv st'.
Proof.
  intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros st ch st' ch' H Hg HP.
  - rewrite lg_nil in H. inversion H; subst. exact HP.
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e0 (t_gen g0))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (proj1 (HA st e0 (t_gen g0) st1 b Ea (Hg g0 e0 (or_introl eq_refl)) HP)) as HP1.
    exact (IHgs st1 (orb ch b) st' ch' H
             (fun g1 e1 h => Hg g1 e1 (or_intror h)) HP1).
Qed.

Lemma lr_x (q : QF) (n : nat) (HA : AddX q n) (fk : Fk) (e1 e2 : En)
    (Hk : key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2)) :
  forall rs (st : SS) ch st' ch',
    lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2 rs st ch = run_ok (st', ch') ->
    (forall x r, In (x, r) rs -> TY e1 r) ->
    XInv st -> XInv st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H Hg HP.
  - rewrite lr_nil in H. inversion H; subst. exact HP.
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (proj1 (HA st e2 (t_fk fk r) st1 b Ea
                  (TY_fk e1 e2 fk r (Hg x r (or_introl eq_refl)) Hk) HP)) as HP1.
    exact (IHrs st1 (orb ch b) st' ch' H
             (fun x0 r0 h => Hg x0 r0 (or_intror h)) HP1).
Qed.

Lemma lf_x (q : QF) (n : nat) (HA : AddX q n) :
  forall fs (st : SS) ch st' ch',
    lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fs st ch = run_ok (st', ch') ->
    (forall fk e1 e2, In (fk, (e1, e2)) fs ->
       key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2)) ->
    XInv st -> XInv st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H Hk HP.
  - rewrite lf_nil in H. inversion H; subst. exact HP.
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    pose proof (lr_x q n HA fk e1 e2 (Hk fk e1 e2 (or_introl eq_refl))
                  _ st ch st1 ch1 Er
                  (fun x r h => proj1 (proj2 (proj2 HP)) x e1 r
                                  (rows_of_in En_eq_dec _ _ _ _ h)) HP) as HP1.
    exact (IHfs st1 ch1 st' ch' H
             (fun fk0 a b h => Hk fk0 a b (or_intror h)) HP1).
Qed.

Lemma loop_x (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddX q n)
    (Hgens : forall g0 e, In (g0, e) (first_keys Gen_eq_dec (col_gens C)) ->
                          TY e (t_gen g0)) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    XInv st -> XInv st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HP.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st)
      as [[st1 b]|w] eqn:Es; intro H; try discriminate H.
    assert (HP1 : XInv st1).
    { rewrite saturate1_eq in Es. revert Es.
      destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q sc n
                  (first_keys Gen_eq_dec (col_gens C)) st false)
        as [[sta cha]|w] eqn:Eg; intro Es; [|discriminate Es].
      pose proof (lg_x q n HA _ st false sta cha Eg Hgens HP) as HPa.
      exact (lf_x q n HA _ sta cha st1 b Es
               (fun fk e1 e2 h => first_keys_key _ _ Fk_eq_dec _ _ _ h) HPa). }
    destruct b.
    + exact (IHr st1 st' H HP1).
    + inversion H; subst. exact HP1.
Qed.

Lemma sat_x
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  (forall g0 e, In (g0, e) (first_keys Gen_eq_dec (col_gens C)) -> TY e (t_gen g0)) ->
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  NoDup (map fst (sat_rows T)) /\
  (forall x e t, In (x, (e, t)) (sat_rows T) -> TY e t) /\
  (forall x m, In (x, m) (sat_fks T) -> exists e t, In (x, (e, t)) (sat_rows T) /\
     forall fk y, In (fk, y) m -> In (t_fk fk t, y) (sat_nfs T)).
Proof.
  intros Hg H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w]; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why]; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro H; discriminate H].
  intro H. inversion H; subst T. cbn [sat_rows sat_fks sat_nfs].
  destruct (loop_x q C fuel (add_x q fuel) Hg _ _ _ EL (XInv_init fuel))
    as [A [_ [Cc D]]].
  exact (conj A (conj Cc D)).
Qed.

End SatX.

Section Final.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
                          Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                          Sk_eq_dec Obj_eq_dec).
  Local Abbreviation KS := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).
  Local Abbreviation PV := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).
  Local Abbreviation PP := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                          En_eq_dec).

  Lemma sl_fk_key (X : col) k :
    SL (h_fk k) (kb_fk_entries X) =
    match key_lookup Fk_eq_dec k (col_fks X) with
    | Some (e1, e2) => Some ([@inr Ty En e1], @inr Ty En e2)
    | None => None
    end.
  Proof.
    unfold kb_fk_entries. induction (col_fks X) as [|[k' [a b]] l IH]; simpl;
      [reflexivity|].
    destruct (Fk_eq_dec k k'); [reflexivity|exact IH].
  Qed.

  Lemma sl_gen_key (X : col) g :
    SL (h_gen g) (kb_gen_entries X) =
    match key_lookup Gen_eq_dec g (col_gens X) with
    | Some e => Some ([], @inr Ty En e)
    | None => None
    end.
  Proof.
    unfold kb_gen_entries. induction (col_gens X) as [|[g' a] l IH]; simpl;
      [reflexivity|].
    destruct (Gen_eq_dec g g'); [reflexivity|exact IH].
  Qed.

  Lemma ground_shape (X : col) (t : tm) e :
    KS (kb_syms_of X) [] t = Some (inr e) ->
    (exists k u e1, t = t_fk k u /\
       SL (h_fk k) (kb_fk_entries X) = Some ([inr e1], inr e) /\
       KS (kb_syms_of X) [] u = Some (inr e1)) \/
    (exists g, t = t_gen g /\ SL (h_gen g) (kb_gen_entries X) = Some ([], inr e)).
  Proof.
    intro H. apply ks_inr_shape in H.
    destruct H as [(x & _ & Hx)|[H|H]]; [simpl in Hx; discriminate Hx|left|right];
      exact H.
  Qed.

  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Local Abbreviation FC := (inst_collage I).
  Local Abbreviation TYF e t := (KS (kb_syms_of FC) [] t = Some (@inr Ty En e)).

  Lemma TYF_fk e1 e2 fk (t : tm) : TYF e1 t ->
    key_lookup Fk_eq_dec fk (sch_fks (inst_sch I)) = Some (e1, e2) ->
    TYF e2 (t_fk fk t).
  Proof.
    intros Ht Hk. apply ks_fk with (e1 := e1); [|exact Ht].
    rewrite sl_fk_key. change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    rewrite Hk. reflexivity.
  Qed.

  Lemma gens_typed g0 e :
    In (g0, e) (first_keys Gen_eq_dec (col_gens FC)) -> TYF e (t_gen g0).
  Proof.
    intro H. apply ks_gen. rewrite sl_gen_key.
    rewrite (first_keys_key _ _ Gen_eq_dec _ _ _ H). reflexivity.
  Qed.

  Lemma tyf_uniq e e' (t : tm) : TYF e t -> TYF e' t -> e = e'.
  Proof. intros A B. rewrite A in B. injection B as B. exact B. Qed.

  Variable d : decider V Ty En Sym Fk Att Gen Sk Obj col.
  Variable fuel : nat.
  Variable Z : col.
  Variable q : question_fn V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable HZ : sat_en_collage (inst_sch I) (sigma_collage I) = run_ok Z.
  Variable Hd : d fuel Z = built_ok q.
  Variable Hq : answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory Z) q.
  Variable HT : saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I) = run_ok T.

  Lemma Zshape : col_fks Z = col_fks FC /\ col_gens Z = col_gens FC.
  Proof.
    pose proof HZ as H. unfold sat_en_collage in H.
    destruct (en_eqs_of_col (col_eqs (sigma_collage I))) as [es|w]; [|discriminate H].
    injection H as E. rewrite <- E. split; reflexivity.
  Qed.

  Lemma ZTY e (t : tm) : TYF e t -> KS (kb_syms_of Z) [] t = Some (inr e).
  Proof.
    intro H. destruct Zshape as [A B].
    eapply transfer with (X := FC) (c1 := []);
      [exact (eq_sym A) | exact (eq_sym B) | | exact H].
    intros x e0 Hx. simpl in Hx. discriminate Hx.
  Qed.

  Lemma Zok e (t u : tm) : TYF e t -> TYF e u ->
    question_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory Z) [] t u.
  Proof.
    intros Ht Hu. split; [intros x s Hx; simpl in Hx; contradiction|].
    exists (inr e). split; apply ZTY; assumption.
  Qed.

  Lemma to_F e (t u : tm) : TYF e t ->
    PV (col_theory Z) [] t u -> PP I t u.
  Proof.
    intros Ht H.
    exact (proj1 (sat_en_conservative_proof V Ty En Sym Fk Att Gen Sk Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec I Z e t u HZ Ht) H).
  Qed.

  Lemma to_Z e (t u : tm) : TYF e t -> PP I t u -> PV (col_theory Z) [] t u.
  Proof.
    intros Ht H.
    exact (proj2 (sat_en_conservative_proof V Ty En Sym Fk Att Gen Sk Obj
             V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec I Z e t u HZ Ht) H).
  Qed.

  Lemma eq_or_q e (t u : tm) : TYF e t -> TYF e u ->
    (t = u \/ q [] t u = d_equal) -> PP I t u.
  Proof.
    intros Ht Hu [<-|Hqe].
    - unfold pres_provable. apply pv_refl with (s := inr e);
        [intros x s Hx; simpl in Hx; contradiction | exact Ht].
    - apply (to_F e); [exact Ht|].
      exact (proj1 (Hq [] t u (Zok e t u Ht Hu)) Hqe).
  Qed.

  Lemma XT : NoDup (map fst (sat_rows T)) /\
    (forall x e t, In (x, (e, t)) (sat_rows T) -> TYF e t) /\
    (forall x m, In (x, m) (sat_fks T) -> exists e t, In (x, (e, t)) (sat_rows T) /\
       forall fk y, In (fk, y) m -> In (t_fk fk t, y) (sat_nfs T)).
  Proof.
    exact (sat_x En_eq_dec Fk_eq_dec Gen_eq_dec (inst_sch I) (fun e t => TYF e t)
             TYF_fk d fuel (sigma_collage I) T gens_typed HT).
  Qed.

  Lemma fk_ok x en e2 (r : tm) k :
    In (x, (en, r)) (sat_rows T) -> TYF e2 (t_fk k r) ->
    exists y r', sat_fk Fk_eq_dec T k x = Some y /\ In (y, (e2, r')) (sat_rows T) /\
      PP I (t_fk k r) r'.
  Proof.
    intros Hx He2. destruct XT as (ND & TR & FL).
    pose proof He2 as Hs. apply ground_shape in Hs.
    destruct Hs as [(k' & u' & e1 & Hk' & Hk & Hu)|(g' & Hg' & _)];
      [|discriminate Hg'].
    injection Hk' as <- <-.
    pose proof (tyf_uniq _ _ _ Hu (TR _ _ _ Hx)) as E; subst e1.
    rewrite sl_fk_key in Hk.
    destruct (key_lookup Fk_eq_dec k (col_fks FC)) as [[a b]|] eqn:Ek;
      [|discriminate Hk].
    injection Hk as Ha Hb. subst a b.
    apply key_first in Ek.
    destruct (saturate_fk_total_proof V Ty En Sym Fk Att Gen Sk Obj
                En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I) T
                x en e2 r k HT Hx Ek) as (y & ty & Hy & Hry).
    exists y, ty. split; [exact Hy|]. split; [exact Hry|].
    unfold sat_fk in Hy.
    destruct (key_lookup Nat.eq_dec x (sat_fks T)) as [mm|] eqn:Em; [|discriminate Hy].
    apply key_lookup_in in Em. apply key_lookup_in in Hy.
    destruct (FL x mm Em) as (e0 & t0 & Hr0 & Hm).
    pose proof (nodup_fun _ _ _ _ ND Hr0 Hx) as E0. injection E0 as -> ->.
    pose proof (Hm k y Hy) as Hn.
    destruct (saturate_nfs_established_proof V Ty En Sym Fk Att Gen Sk Obj
                En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I) Z q T
                (t_fk k r) y HZ Hd HT Hn) as (e' & tx & Htx & Hor).
    pose proof (nodup_fun _ _ _ _ ND Htx Hry) as E1. injection E1 as -> ->.
    exact (eq_or_q e2 _ _ He2 (TR _ _ _ Hry) Hor).
  Qed.

  Lemma gen_ok g en : TYF en (t_gen g) ->
    exists x r, sat_gen Fk_eq_dec Gen_eq_dec T g = Some x /\
      In (x, (en, r)) (sat_rows T) /\ PP I (t_gen g) r.
  Proof.
    intro Hg. destruct XT as (ND & TR & FL).
    pose proof Hg as Hs. apply ground_shape in Hs.
    destruct Hs as [(k' & u' & e1 & Hk' & _)|(g' & Hg' & Hge)]; [discriminate Hk'|].
    injection Hg' as <-.
    rewrite sl_gen_key in Hge.
    destruct (key_lookup Gen_eq_dec g (col_gens FC)) as [a|] eqn:Ek; [|discriminate Hge].
    injection Hge as <-.
    apply key_first in Ek.
    destruct (saturate_gens_have_rows_proof V Ty En Sym Fk Att Gen Sk Obj
                En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I) T
                g a HT Ek) as (x & tg & Hx & Hrow).
    exists x, tg. split; [exact Hx|]. split; [exact Hrow|].
    unfold sat_gen, sat_row_of in Hx.
    apply nfs_lookup_some in Hx.
    destruct (saturate_nfs_established_proof V Ty En Sym Fk Att Gen Sk Obj
                En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I) Z q T
                (t_gen g) x HZ Hd HT Hx) as (e' & tx & Htx & Hor).
    pose proof (nodup_fun _ _ _ _ ND Htx Hrow) as E1. injection E1 as -> ->.
    exact (eq_or_q a _ _ Hg (TR _ _ _ Hrow) Hor).
  Qed.

  Lemma nf_total (t : tm) : forall en, TYF en t ->
    exists x r, sat_nf Fk_eq_dec Gen_eq_dec T t = Some x /\
      In (x, (en, r)) (sat_rows T) /\ PP I t r.
  Proof.
    induction t as [v|f args|a u IH|k u IH|g|s|o ty]; intros en Ht;
      pose proof Ht as Hs; apply ground_shape in Hs;
      destruct Hs as [(k' & u' & e1 & Hk' & Hk & Hu)|(g' & Hg' & Hge)];
      try discriminate Hk'; try discriminate Hg'.
    - injection Hk' as <- <-.
      destruct XT as (ND & TR & FL).
      destruct (IH e1 Hu) as (x & r & Hn & Hr & Hp).
      assert (Hfr : TYF en (t_fk k r)).
      { apply ks_fk with (e1 := e1); [exact Hk | exact (TR _ _ _ Hr)]. }
      destruct (fk_ok x e1 en r k Hr Hfr) as (y & r' & Hy & Hry & Hp').
      exists y, r'. split; [cbn [sat_nf]; rewrite Hn; exact Hy|].
      split; [exact Hry|].
      unfold pres_provable in *.
      eapply pv_trans; [|exact Hp'].
      eapply pv_fk with (s := inr en); [exact Hp | exact Ht | exact Hfr].
    - injection Hg' as <-.
      destruct (gen_ok g en Ht) as (x & r & Hx & Hr & Hp).
      exists x, r. split; [cbn [sat_nf]; exact Hx|]. split; assumption.
  Qed.

  Lemma rows_distinct x y en en' (r r' : tm) :
    In (x, (en, r)) (sat_rows T) -> In (y, (en', r')) (sat_rows T) ->
    PP I r r' -> x = y.
  Proof.
    intros Hx Hy Hp. destruct XT as (ND & TR & FL).
    pose proof (TR _ _ _ Hx) as Tr. pose proof (TR _ _ _ Hy) as Tr'.
    destruct (provable_well_sorted_proof V Ty En Sym Fk Att Gen Sk Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ Hp) as [_ (s & S1 & S2)].
    change (KS (kb_syms_of FC) [] r = Some s) in S1.
    change (KS (kb_syms_of FC) [] r' = Some s) in S2.
    rewrite Tr in S1. rewrite Tr' in S2. rewrite <- S1 in S2.
    injection S2 as ->.
    pose proof (to_Z en r r' Tr Hp) as HpZ.
    assert (Hc : x < y \/ x = y \/ y < x) by lia.
    destruct Hc as [Hc|[Hc|Hc]]; [exfalso| exact Hc | exfalso].
    - pose proof (saturate_rows_not_equal_proof V Ty En Sym Fk Att Gen Sk Obj
                    En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I)
                    Z q T x y en r r' HZ Hd HT Hx Hy Hc) as Hne.
      apply (proj2 (Hq [] r' r (Zok en r' r Tr' Tr)) Hne).
      apply pv_symm. exact HpZ.
    - pose proof (saturate_rows_not_equal_proof V Ty En Sym Fk Att Gen Sk Obj
                    En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (inst_sch I) (sigma_collage I)
                    Z q T y x en r' r HZ Hd HT Hy Hx Hc) as Hne.
      exact (proj2 (Hq [] r r' (Zok en r r' Tr Tr')) Hne HpZ).
  Qed.

  Lemma final_presents :
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec En_eq_dec I T.
  Proof.
    destruct XT as (ND & TR & FL).
    unfold sat_presents.
    split; [exact ND|]. split; [exact TR|]. split; [intros en t0 H0; exact (nf_total t0 en H0)|].
    split; [exact rows_distinct|]. split; [exact fk_ok|]. exact gen_ok.
  Qed.

End Final.

Lemma saturate_correct_sigma
  {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (End : forall x y : En, {x = y} + {x <> y})
  (d : decider V Ty En Sym Fk Att Gen Sk Obj
         (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
  (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  sat_en_collage (inst_sch I) (sigma_collage I) = run_ok Z ->
  d fuel Z = built_ok q ->
  answers_right Vd Tyd Symd Fkd Attd Gend Skd Objd End (col_theory Z) q ->
  saturate End Fkd Gend d fuel (inst_sch I) (sigma_collage I) = run_ok T ->
  sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End I T.
Proof.
  intros HZ Hd Hq HT.
  exact (final_presents V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend
           Skd Objd End I d fuel Z q T HZ Hd Hq HT).
Qed.
