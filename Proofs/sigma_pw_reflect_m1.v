(* Helpers for piece sigma-pw-reflect (part 3): the source schema theory,
   read at entity sorts, inside the instance I. An entity-sorted term of
   the source schema theory (with any accepted external values) is a
   variable under foreign keys; substituting I-terms for its variable
   gives I-terms of the same entity, and provably equal source terms
   give provably equal I-terms (m1_cor), by the relational model of
   sigma_pw_reflect_sem with carrier the I-terms. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab.


Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".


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
(* Generic: a collage's table with literal entries has no entity-sorted *)
(* head other than generators and foreign keys.                         *)
(* ------------------------------------------------------------------ *)

Section Generic.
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
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma noinr_sym : forall (C : col) (X : list entry) f ss e, objlits X ->
    symlook (h_sym f) (kb_syms (col_to_kb C) ++ X) = Some (ss, inr e) -> False.
  Proof.
    intros C X f ss e HX H. apply lk_in in H.
    destruct (shape_inr C X _ _ _ HX H) as [[g [E _]]|[k [e1 [E _]]]]; discriminate.
  Qed.

  Lemma noinr_att : forall (C : col) (X : list entry) a ss e, objlits X ->
    symlook (h_att a) (kb_syms (col_to_kb C) ++ X) = Some (ss, inr e) -> False.
  Proof.
    intros C X a ss e HX H. apply lk_in in H.
    destruct (shape_inr C X _ _ _ HX H) as [[g [E _]]|[k [e1 [E _]]]]; discriminate.
  Qed.

  Lemma noinr_sk : forall (C : col) (X : list entry) a ss e, objlits X ->
    symlook (h_sk a) (kb_syms (col_to_kb C) ++ X) = Some (ss, inr e) -> False.
  Proof.
    intros C X a ss e HX H. apply lk_in in H.
    destruct (shape_inr C X _ _ _ HX H) as [[g [E _]]|[k [e1 [E _]]]]; discriminate.
  Qed.

  Lemma noinr_obj : forall (C : col) (X : list entry) o ty ss e, objlits X ->
    symlook (h_obj o ty) (kb_syms (col_to_kb C) ++ X) = Some (ss, inr e) -> False.
  Proof.
    intros C X o ty ss e HX H. apply lk_in in H.
    destruct (shape_inr C X _ _ _ HX H) as [[g [E _]]|[k [e1 [E _]]]]; discriminate.
  Qed.

  Lemma lookup_tsctx : forall (c0 : list (V * Ty)) y e,
    ksort (@nil entry) (ts_ctx_to_col (En := En) c0) (t_var y : tm) = Some (inr e) -> False.
  Proof.
    induction c0 as [|[x ty] c0 IH]; intros y e H; cbn in H; [discriminate|].
    destruct (Vd y x); [discriminate|]. exact (IH y e H).
  Qed.

  (* A side of a typeside equation never has an entity sort. *)
  Lemma ts_side_not_inr : forall (C : col) (X : list entry) (c0 : list (V * Ty))
    (t : ts_term V Ty Sym Obj) e, objlits X ->
    ksort (kb_syms (col_to_kb C) ++ X) (ts_ctx_to_col (En := En) c0)
      (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
      = Some (inr e) -> False.
  Proof.
    intros C X c0 t e HX H. destruct t as [y|f args|a u|k u|g|g|o ty].
    - cbn [col_ts_lift] in H. apply (lookup_tsctx c0 y e).
      change (ksort (@nil entry) (ts_ctx_to_col (En := En) c0) (t_var y : tm))
        with (ksort (kb_syms (col_to_kb C) ++ X) (ts_ctx_to_col (En := En) c0) (t_var y : tm)).
      exact H.
    - cbn [col_ts_lift] in H. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      exact (noinr_sym C X f ss e HX H).
    - destruct a.
    - destruct k.
    - destruct g.
    - destruct g.
    - cbn [col_ts_lift] in H. apply ksort_obj_inv in H.
      exact (noinr_obj C X o ty [] e HX H).
  Qed.

  Lemma lookup1 : forall (syms : list entry) (v y : V) (s0 s1 : srt),
    ksort syms [(v, s0)] (t_var y : tm) = Some s1 -> y = v /\ s1 = s0.
  Proof.
    intros syms v y s0 s1 H. cbn in H. destruct (Vd y v) as [->|n]; [|discriminate].
    injection H as <-. split; reflexivity.
  Qed.

End Generic.

(* ------------------------------------------------------------------ *)
(* The source schema theory, inside I.                                  *)
(* ------------------------------------------------------------------ *)

Section M1.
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

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation stm := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation srt := (Ty + En)%type.

  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable Hsch : inst_sch I = S.

  Local Notation ThS L := (with_lits (sch_theory S) L).
  Local Notation ThI := (col_to_kb (inst_collage I)).
  Local Notation ksS L c t :=
    (kb_sort Vd Tyd Symd Fkd Attd Ed Ed Objd End (kb_syms (ThS L)) c t).
  Local Notation ksI c t :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms ThI) c t).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End ThI [] a b).
  Local Notation PS L c a b :=
    (provable Vd Tyd Symd Fkd Attd Ed Ed Objd End (ThS L) c a b).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Notation symS :=
    (sym_lookup Ty En Sym Fk Att Empty_set Empty_set Obj Tyd Symd Fkd Attd Ed Ed Objd).
  Local Notation symI :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma fkS : forall L k, symS (h_fk k) (kb_syms (ThS L)) =
    match assoc_lookup Fkd k (sch_fks S) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros L k.
    exact (lk_fk_lits (sch_collage (Gen := Empty_set) (Sk := Empty_set) S)
             (litmap L) k (objlits_map L)).
  Qed.

  Lemma fkI : forall k, symI (h_fk k) (kb_syms ThI) =
    match assoc_lookup Fkd k (sch_fks S) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros k. rewrite ks_fk. change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma symS_app : forall L, kb_syms (ThS L) =
    kb_syms (col_to_kb (sch_collage (Gen := Empty_set) (Sk := Empty_set) S))
      ++ litmap L.
  Proof. reflexivity. Qed.

  (* An entity-sorted source term is a variable or a foreign key. *)
  Lemma ent_cases : forall L c (t : stm) e, ksS L c t = Some (inr e) ->
    (exists x, t = t_var x) \/
    (exists k u e1, t = t_fk k u /\ ksS L c u = Some (inr e1)
       /\ assoc_lookup Fkd k (sch_fks S) = Some (e1, e)).
  Proof.
    intros L c t e H. destruct t as [x|f args|a u|k u|g|g|o ty].
    - left. exists x. reflexivity.
    - exfalso. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      rewrite symS_app in H. exact (noinr_sym _ _ _ _ _ (objlits_map L) H).
    - exfalso. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      rewrite symS_app in H. exact (noinr_att _ _ _ _ _ (objlits_map L) H).
    - right. apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      rewrite fkS in H1.
      destruct (assoc_lookup Fkd k (sch_fks S)) as [[a b]|] eqn:E; [|discriminate].
      injection H1 as <- <-. exists k, u, a. auto.
    - destruct g.
    - destruct g.
    - exfalso. apply ksort_obj_inv in H.
      rewrite symS_app in H. exact (noinr_obj _ _ _ _ _ _ (objlits_map L) H).
  Qed.

  Lemma ent_L : forall L1 L2 c (t : stm) e, ksS L1 c t = Some (inr e) ->
    ksS L2 c t = Some (inr e).
  Proof.
    intros L1 L2 c t. induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros e H;
      destruct (ent_cases _ _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - exact H.
    - injection E as <- <-. apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite fkS, H2. reflexivity.
      + exact (IH _ H1).
  Qed.

  Lemma ksI_fk : forall c (b : tm) k e1 e2, ksI c b = Some (inr e1) ->
    assoc_lookup Fkd k (sch_fks S) = Some (e1, e2) -> ksI c (t_fk k b) = Some (inr e2).
  Proof.
    intros c b k e1 e2 H1 H2. apply (ksort_fk_intro _ _ _ _ (inr e1)); [|exact H1].
    rewrite fkI, H2. reflexivity.
  Qed.

  (* Sorts carry over to I, after substitution. *)
  Lemma sortT : forall L c (t : stm) e (sg : V -> tm) c',
    ksS L c t = Some (inr e) ->
    (forall y e', ksS L c (t_var y) = Some (inr e') -> ksI c' (sg y) = Some (inr e')) ->
    ksI c' (tm_subst sg (lift t)) = Some (inr e).
  Proof.
    intros L c t. induction t as [x|f args|a u IH|k u IH|g|g|o ty];
      intros e sg c' H Hs;
      destruct (ent_cases _ _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - cbn [col_sch_lift tm_subst]. exact (Hs x e H).
    - injection E as <- <-. cbn [col_sch_lift tm_subst].
      exact (ksI_fk _ _ _ _ _ (IH _ _ _ H1 Hs) H2).
  Qed.

  Lemma sortT0 : forall L c (t : stm) e, ksS L c t = Some (inr e) ->
    ksI c (lift t) = Some (inr e).
  Proof.
    intros L c t. induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros e H;
      destruct (ent_cases _ _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - exact H.
    - injection E as <- <-. cbn [col_sch_lift].
      exact (ksI_fk _ _ _ _ _ (IH _ H1) H2).
  Qed.

  (* Provable equality in I. *)
  Lemma PI_sym : forall a b, PI a b -> PI b a.
  Proof. intros a b H. apply pv_symm. exact H. Qed.

  Lemma PI_trans : forall a b c, PI a b -> PI b c -> PI a c.
  Proof. intros a b c H1 H2. eapply pv_trans; eassumption. Qed.

  Lemma PI_refl : forall a s, ksI [] a = Some s -> PI a a.
  Proof. intros a s H. apply (pv_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ThI [] a s).
    - apply ctx_decl_nil.
    - exact H.
  Qed.

  Lemma PI_sort : forall a b, PI a b -> exists s, ksI [] a = Some s /\ ksI [] b = Some s.
  Proof.
    intros a b H.
    destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ThI [] a b H)
      as [_ [s [E1 E2]]].
    exists s. split; assumption.
  Qed.

  Lemma PI_fk : forall b b' k e1 e2, PI b b' -> ksI [] b = Some (inr e1) ->
    assoc_lookup Fkd k (sch_fks S) = Some (e1, e2) -> PI (t_fk k b) (t_fk k b').
  Proof.
    intros b b' k e1 e2 H Hb Hk.
    destruct (PI_sort _ _ H) as [s [E1 E2]]. rewrite Hb in E1. injection E1 as <-.
    apply (pv_fk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ThI [] k b b' (inr e2) H).
    - exact (ksI_fk _ _ _ _ _ Hb Hk).
    - exact (ksI_fk _ _ _ _ _ E2 Hk).
  Qed.

  (* The relational model, for a fixed literal list L. *)
  Section Model.
    Variable L : list (Obj * Ty).

    Definition elS (e : En) (a : tm) : Prop := ksI [] a = Some (inr e).
    Definition GiS (g : Empty_set) (a : tm) : Prop := match g with end.
    Definition FiS (k : Fk) (b a : tm) : Prop := PI a (t_fk k b).

    Local Notation denS := (sigma_pw_reflect_sem.den tm GiS FiS).

    Lemma m1_path : forall c (t : stm) e (sg : V -> tm) rho,
      ksS L c t = Some (inr e) ->
      (forall y e', ksS L c (t_var y) = Some (inr e') ->
         ksI [] (sg y) = Some (inr e') /\ forall a, rho y a -> PI a (sg y)) ->
      forall a, denS rho t a -> PI a (tm_subst sg (lift t)).
    Proof.
      intros c t. induction t as [x|f args|a0 u IH|k u IH|g|g|o ty];
        intros e sg rho H Hs a Ha;
        destruct (ent_cases _ _ _ _ H) as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
        try discriminate.
      - cbn [col_sch_lift tm_subst]. exact (proj2 (Hs x e H) a Ha).
      - injection E as <- <-. cbn [col_sch_lift tm_subst].
        destruct Ha as [b [Hb Hf]]. unfold FiS in Hf.
        assert (Hu : PI b (tm_subst sg (lift u))) by exact (IH _ _ _ H1 Hs b Hb).
        assert (Su : ksI [] (tm_subst sg (lift u)) = Some (inr e1))
          by (apply (sortT L c u e1 sg []); [exact H1 | intros y e' Hy; exact (proj1 (Hs y e' Hy))]).
        destruct (PI_sort _ _ Hu) as [s0 [Sb Su']]. rewrite Su in Su'. injection Su' as <-.
        exact (PI_trans _ _ _ Hf (PI_fk _ _ _ _ _ Hu Sb H2)).
    Qed.

    Lemma fkS_inv : forall k ss r, symS (h_fk k) (kb_syms (ThS L)) = Some (ss, r) ->
      exists e1 e2, ss = [inr e1] /\ r = inr e2
        /\ assoc_lookup Fkd k (sch_fks S) = Some (e1, e2).
    Proof.
      intros k ss r H. rewrite fkS in H.
      destruct (assoc_lookup Fkd k (sch_fks S)) as [[a b]|]; [|discriminate].
      injection H as <- <-. exists a, b. auto.
    Qed.

    Lemma m_no_sym : forall f ss e,
      symS (h_sym f) (kb_syms (ThS L)) = Some (ss, inr e) -> False.
    Proof.
      intros f ss e H.
      exact (noinr_sym (sch_collage (Gen := Empty_set) (Sk := Empty_set) S) (litmap L)
               f ss e (objlits_map L) H).
    Qed.

    Lemma m_no_att : forall f ss e,
      symS (h_att f) (kb_syms (ThS L)) = Some (ss, inr e) -> False.
    Proof.
      intros f ss e H.
      exact (noinr_att (sch_collage (Gen := Empty_set) (Sk := Empty_set) S) (litmap L)
               f ss e (objlits_map L) H).
    Qed.

    Lemma m_no_sk : forall f ss e,
      symS (h_sk f) (kb_syms (ThS L)) = Some (ss, inr e) -> False.
    Proof. intros f. destruct f. Qed.

    Lemma m_no_obj : forall o ty ss e,
      symS (h_obj o ty) (kb_syms (ThS L)) = Some (ss, inr e) -> False.
    Proof.
      intros o ty ss e H.
      exact (noinr_obj (sch_collage (Gen := Empty_set) (Sk := Empty_set) S) (litmap L)
               o ty ss e (objlits_map L) H).
    Qed.

    Lemma m_fk_shape : forall k s0 e,
      symS (h_fk k) (kb_syms (ThS L)) = Some ([s0], inr e) -> exists e1, s0 = inr e1.
    Proof.
      intros k s0 e H. destruct (fkS_inv _ _ _ H) as [e1 [e2 [E _]]].
      injection E as ->. exists e1. reflexivity.
    Qed.

    Lemma m_fk_tot : forall k e1 e2 b,
      symS (h_fk k) (kb_syms (ThS L)) = Some ([inr e1], inr e2) -> elS e1 b ->
      exists a, FiS k b a /\ elS e2 a.
    Proof.
      intros k e1 e2 b H Hb. destruct (fkS_inv _ _ _ H) as [a1 [a2 [E1 [E2 Hk]]]].
      injection E1 as <-. injection E2 as <-. unfold elS in Hb.
      exists (t_fk k b). unfold FiS, elS.
      pose proof (ksI_fk _ _ _ _ _ Hb Hk) as Hs.
      split; [exact (PI_refl _ _ Hs) | exact Hs].
    Qed.

    Lemma m_fk_el : forall k e1 e2 b a,
      symS (h_fk k) (kb_syms (ThS L)) = Some ([inr e1], inr e2) -> elS e1 b ->
      FiS k b a -> elS e2 a.
    Proof.
      intros k e1 e2 b a H Hb Hf. destruct (fkS_inv _ _ _ H) as [a1 [a2 [E1 [E2 Hk]]]].
      injection E1 as <-. injection E2 as <-. unfold elS, FiS in *.
      destruct (PI_sort _ _ Hf) as [s0 [Sa Sf]].
      rewrite (ksI_fk _ _ _ _ _ Hb Hk) in Sf. injection Sf as <-. exact Sa.
    Qed.

    Lemma m_fk_fun : forall k e1 e2 b b' a a',
      symS (h_fk k) (kb_syms (ThS L)) = Some ([inr e1], inr e2) -> elS e1 b -> elS e1 b' ->
      PI b b' -> FiS k b a -> FiS k b' a' -> PI a a'.
    Proof.
      intros k e1 e2 b b' a a' H Hb Hb' Hbb Hf Hf'.
      destruct (fkS_inv _ _ _ H) as [a1 [a2 [E1 [E2 Hk]]]].
      injection E1 as <-. injection E2 as <-. unfold elS, FiS in *.
      exact (PI_trans _ _ _ Hf (PI_trans _ _ _ (PI_fk _ _ _ _ _ Hbb Hb Hk) (PI_sym _ _ Hf'))).
    Qed.

    Lemma tysI : kb_tys ThI = kb_tys (ThS L).
    Proof.
      unfold sch_theory, with_lits. cbn [kb_tys col_to_kb]. unfold kb_tys_of, inst_collage.
      cbn [col_sig col_ens sch_collage]. rewrite Hsch. reflexivity.
    Qed.

    Lemma m_eqs_ok : forall c l r e (rho : V -> tm -> Prop) a a',
      In (c, l, r) (kb_eqs (ThS L)) ->
      ctx_declared (ThS L) c ->
      ksS L c l = Some (inr e) -> ksS L c r = Some (inr e) ->
      (forall x e0, ksS L c (t_var x) = Some (inr e0) ->
         (exists a, rho x a /\ elS e0 a) /\ (forall a, rho x a -> elS e0 a) /\
         (forall a b, rho x a -> rho x b -> PI a b)) ->
      denS rho l a -> denS rho r a' -> PI a a'.
    Proof.
      intros c l r e rho a a' Hin Hd Hl Hr Hv Ha Ha'.
      change (kb_eqs (ThS L)) with
        (map (col_eq_to_kb (Gen := Empty_set) (Sk := Empty_set))
           (map sch_eq_to_col (sch_eqs S)
            ++ map ts_eq_to_col (ts_eqs (sch_ts S)))) in Hin.
      apply in_map_iff in Hin. destruct Hin as [q0 [Eq Hq0]].
      apply in_app_iff in Hq0. destruct Hq0 as [Hq|Hq];
        apply in_map_iff in Hq; destruct Hq as [q [<- Hq]];
        cbn in Eq; injection Eq as <- <- <-.
      - rewrite !col_sch_lift_id in *.
        destruct (Hv (sch_eq_var q) (sch_eq_en q)) as [[b0 [Hb0 Hel]] [_ Hpair]].
        { cbn. destruct (Vd (sch_eq_var q) (sch_eq_var q)) as [_|n];
            [reflexivity | exfalso; apply n; reflexivity]. }
        assert (Hsg : forall y e', ksS L [(sch_eq_var q, inr (sch_eq_en q))] (t_var y)
                  = Some (inr e') ->
                  ksI [] ((fun _ : V => b0) y) = Some (inr e')
                  /\ forall a0, rho y a0 -> PI a0 ((fun _ : V => b0) y)).
        { intros y e' Hy. apply lookup1 in Hy. destruct Hy as [-> E]. injection E as ->.
          split; [exact Hel | intros a0 Ha0; exact (Hpair a0 b0 Ha0 Hb0)]. }
        pose proof (m1_path _ _ _ _ _ Hl Hsg a Ha) as Pa.
        pose proof (m1_path _ _ _ _ _ Hr Hsg a' Ha') as Pa'.
        assert (Hax : provable Vd Tyd Symd Fkd Attd Gend Skd Objd End ThI
                  [(sch_eq_var q, inr (sch_eq_en q))]
                  (lift (sch_eq_lhs q)) (lift (sch_eq_rhs q))).
        { apply (pv_ax _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ThI _ _ _ (inr e)).
          - change (kb_eqs ThI) with (map (col_eq_to_kb (Gen := Gen) (Sk := Sk)) (col_eqs (inst_collage I))).
            apply in_map_iff. exists (sch_eq_to_col q). split; [reflexivity|].
            unfold inst_collage. cbn [col_eqs]. rewrite Hsch.
            apply in_or_app. left. cbn [sch_collage col_eqs].
            apply in_or_app. left. apply in_map. exact Hq.
          - intros z s0 Hz. rewrite tysI. exact (Hd z s0 Hz).
          - exact (sortT0 L _ _ e Hl).
          - exact (sortT0 L _ _ e Hr). }
        pose proof (pv_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ThI []
                      [(sch_eq_var q, inr (sch_eq_en q))] _ _ (fun _ : V => b0) Hax
                      ltac:(apply ctx_decl_nil)) as Hsub.
        assert (Hm : ctx_morphism Vd Tyd Symd Fkd Attd Gend Skd Objd End ThI []
                  [(sch_eq_var q, inr (sch_eq_en q))] (fun _ : V => b0)).
        { intros z s0 Hz. unfold sort_of in Hz. apply lookup1 in Hz.
          destruct Hz as [_ ->]. exact Hel. }
        specialize (Hsub Hm).
        exact (PI_trans _ _ _ Pa (PI_trans _ _ _ Hsub (PI_sym _ _ Pa'))).
      - exfalso.
        exact (ts_side_not_inr (sch_collage (Gen := Empty_set) (Sk := Empty_set) S)
                 (litmap L) _ _ e (objlits_map L) Hl).
    Qed.

    Lemma m_gen_ok : forall (g : Empty_set) (e : En),
      symS (h_gen g) (kb_syms (ThS L)) = Some ([], inr e) -> False.
    Proof. intros g. destruct g. Qed.

    Local Notation DG := (sigma_pw_reflect_sem.den_good (Vd := Vd) (Tyd := Tyd)
      (Symd := Symd) (Fkd := Fkd) (Attd := Attd) (Gend := Ed) (Skd := Ed)
      (Objd := Objd) (End := End) (ThS L) tm elS (fun a b => PI a b) GiS FiS
      m_no_sym m_no_att m_no_sk m_no_obj (fun g e H => False_ind _ (m_gen_ok g e H))
      m_fk_shape m_fk_tot m_fk_el m_fk_fun).
    Local Notation SND := (sigma_pw_reflect_sem.sound (Vd := Vd) (Tyd := Tyd)
      (Symd := Symd) (Fkd := Fkd) (Attd := Attd) (Gend := Ed) (Skd := Ed)
      (Objd := Objd) (End := End) (ThS L) tm elS (fun a b => PI a b) GiS FiS
      PI_sym PI_trans
      m_no_sym m_no_att m_no_sk m_no_obj (fun g e H => False_ind _ (m_gen_ok g e H))
      m_fk_shape m_fk_tot m_fk_el m_fk_fun m_eqs_ok).

    (* Provably equal entity-sorted source terms, with provably equal
       I-terms of the context entity put for their variable, give
       provably equal I-terms. *)
    Lemma m1_cor : forall v s (g g' : stm) e b b',
      PS L [(v, inr s)] g g' -> ksS L [(v, inr s)] g = Some (inr e) ->
      ksI [] b = Some (inr s) -> PI b b' ->
      PI (tm_subst (fun _ => b) (lift g)) (tm_subst (fun _ => b') (lift g')).
    Proof.
      intros v s g g' e b b' Hp Hg Hb Hbb.
      pose (rho := fun (_ : V) (a : tm) => PI a b).
      assert (Hv : forall x e0, ksS L [(v, inr s)] (t_var x) = Some (inr e0) ->
         (exists a, rho x a /\ elS e0 a) /\ (forall a, rho x a -> elS e0 a) /\
         (forall a a', rho x a -> rho x a' -> PI a a')).
      { intros x e0 Hx. apply lookup1 in Hx. destruct Hx as [_ E]. injection E as ->.
        unfold rho, elS. split; [|split].
        - exists b. split; [exact (PI_refl _ _ Hb) | exact Hb].
        - intros a Ha. destruct (PI_sort _ _ Ha) as [s0 [E1 E2]].
          rewrite Hb in E2. injection E2 as <-. exact E1.
        - intros a a' Ha Ha'. exact (PI_trans _ _ _ Ha (PI_sym _ _ Ha')). }
      assert (Hg' : ksS L [(v, inr s)] g' = Some (inr e)).
      { destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ThS L) _ g g' Hp)
          as [_ [s0 [E1 E2]]].
        unfold sort_of in E1, E2. rewrite Hg in E1. injection E1 as <-. exact E2. }
      destruct (DG rho [(v, inr s)] Hv g e Hg) as [[a0 [Ha0 _]] _].
      destruct (DG rho [(v, inr s)] Hv g' e Hg') as [[a1 [Ha1 _]] _].
      pose proof (SND [(v, inr s)] g g' Hp e rho a0 a1 Hg Hv Ha0 Ha1) as H01.
      assert (Pa : PI a0 (tm_subst (fun _ => b) (lift g))).
      { apply (m1_path [(v, inr s)] g e (fun _ => b) rho Hg); [|exact Ha0].
        intros y e' Hy. apply lookup1 in Hy. destruct Hy as [_ E]. injection E as ->.
        split; [exact Hb | intros a Ha; exact Ha]. }
      assert (Pa' : PI a1 (tm_subst (fun _ => b') (lift g'))).
      { apply (m1_path [(v, inr s)] g' e (fun _ => b') rho Hg'); [|exact Ha1].
        intros y e' Hy. apply lookup1 in Hy. destruct Hy as [_ E]. injection E as ->.
        destruct (PI_sort _ _ Hbb) as [s0 [E1 E2]]. rewrite Hb in E1. injection E1 as <-.
        split; [exact E2 | intros a Ha; exact (PI_trans _ _ _ Ha Hbb)]. }
      exact (PI_trans _ _ _ (PI_sym _ _ Pa) (PI_trans _ _ _ H01 Pa')).
    Qed.
  End Model.
End M1.
