(* Step ecl_oe_frozen_sound of eval-comp-law. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_collage Spec.base_schema
  Spec.base_typeside Spec.base_instance Spec.base_saturate Spec.base_saturate_correct
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.eval_query_check.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface Proofs.eval_comp_law_o12_s_dst_where_snd
  Proofs.eval_comp_law_o12_s_dst_where_model.
From CqlCoq Require Proofs.eval_comp_law_loop Proofs.eval_comp_law_s_where_q2
  Proofs.eval_comp_law_s_where_q_sat Proofs.eval_comp_law_s_rows_o
  Proofs.eval_comp_law_s_rows_o1 Proofs.eval_comp_law_s_block
  Proofs.eval_comp_law_s_where_q1.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

Lemma oe_frozen_sound_en_iff {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) n en :
  In n (sat_en Ed T en) <-> exists r, In (n, (en, r)) (sat_rows T).
Proof.
  unfold sat_en, rows_of. rewrite map_map, in_map_iff. split.
  - intros [[x [e' r]] [Hx Hin]]. cbn in Hx. subst x.
    apply filter_In in Hin as [Hin Hf]. cbn in Hf.
    destruct (Ed e' en) as [->|]; [|discriminate]. exists r. exact Hin.
  - intros [r Hin]. exists (n, (en, r)). split; [reflexivity|].
    apply filter_In. split; [exact Hin|]. cbn.
    destruct (Ed en en) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
Qed.

Section Lk.
  Context {Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation lk := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation hfk := (h_fk Ty Sym Fk Att Gen Sk Obj).

  Definition oe_frozen_sound_nonfk
      (e : head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))) : Prop :=
    forall k, fst e <> h_fk Ty Sym Fk Att Gen Sk Obj k.

  Lemma oe_frozen_sound_lk_l k (l1 l2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    Forall oe_frozen_sound_nonfk l1 -> lk (hfk k) (l1 ++ l2) = lk (hfk k) l2.
  Proof.
    induction 1 as [|[h e] l1 Hh Hl IH]; [reflexivity|].
    cbn [app sym_lookup]. cbn in Hh. destruct h; first [exfalso; exact (Hh _ eq_refl) | (cbn; exact IH)].
  Qed.

  Lemma oe_frozen_sound_lk_none k (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    Forall oe_frozen_sound_nonfk l -> lk (hfk k) l = None.
  Proof.
    induction 1 as [|[h e] l1 Hh Hl IH]; [reflexivity|].
    cbn [sym_lookup]. cbn in Hh. destruct h; first [exfalso; exact (Hh _ eq_refl) | (cbn; exact IH)].
  Qed.

  Lemma oe_frozen_sound_lk_r k (l1 l2 : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    Forall oe_frozen_sound_nonfk l2 -> lk (hfk k) (l1 ++ l2) = lk (hfk k) l1.
  Proof.
    intro H. induction l1 as [|[h e] l1 IH].
    - cbn [app]. exact (oe_frozen_sound_lk_none k l2 H).
    - cbn [app sym_lookup]. destruct (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd (hfk k) h);
        [reflexivity|exact IH].
  Qed.

  Lemma oe_frozen_sound_lk_fks k (fks : list (Fk * (En * En))) :
    lk (hfk k) (map (fun p : Fk * (En * En) =>
           (hfk (fst p), ([inr (fst (snd p))], inr (snd (snd p))))) fks)
    = match base_term_type.assoc_lookup Fkd k fks with
      | Some (a, b) => Some ([inr a], inr b)
      | None => None
      end.
  Proof.
    induction fks as [|[k' [a b]] fks IH]; [reflexivity|].
    cbn [map sym_lookup base_term_type.assoc_lookup fst snd head_eqb].
    destruct (Fkd k k'); [reflexivity|exact IH].
  Qed.

  Lemma oe_frozen_sound_lk_syms
      {V : Type} (C : collage V Ty En Sym Fk Att Gen Sk Obj) k :
    lk (hfk k) (kb_syms_of C)
    = match base_term_type.assoc_lookup Fkd k (col_fks C) with
      | Some (a, b) => Some ([inr a], inr b)
      | None => None
      end.
  Proof.
    unfold kb_syms_of.
    rewrite oe_frozen_sound_lk_l.
    2:{ apply Forall_forall. intros e He. apply in_map_iff in He.
        destruct He as [p [<- _]]. intro k0. cbn. discriminate. }
    rewrite oe_frozen_sound_lk_l.
    2:{ apply Forall_forall. intros e He. apply in_map_iff in He.
        destruct He as [p [<- _]]. intro k0. cbn. discriminate. }
    rewrite oe_frozen_sound_lk_r.
    2:{ apply Forall_forall. intros e He. rewrite !in_app_iff in He.
        destruct He as [He|[He|He]]; apply in_map_iff in He;
          destruct He as [p [<- _]]; intro k0; cbn; discriminate. }
    unfold kb_fk_entries. apply oe_frozen_sound_lk_fks.
  Qed.

  Lemma oe_frozen_sound_head_eqb_true (h h' : head Ty Sym Fk Att Gen Sk Obj) :
    head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd h h' = true -> h = h'.
  Proof.
    destruct h as [f|k|a|g|s|o ty], h' as [f'|k'|a'|g'|s'|o' ty']; cbn; try discriminate;
      try (destruct (Symd f f'); [intros _; congruence|discriminate]);
      try (destruct (Fkd k k'); [intros _; congruence|discriminate]);
      try (destruct (Attd a a'); [intros _; congruence|discriminate]);
      try (destruct (Gend g g'); [intros _; congruence|discriminate]);
      try (destruct (Skd s s'); [intros _; congruence|discriminate]).
    destruct (Tyd ty ty'); [|discriminate].
    destruct (Objd o o'); [intros _; congruence|discriminate].
  Qed.

  Lemma oe_frozen_sound_look_in (h : head Ty Sym Fk Att Gen Sk Obj) (e : list (Ty + En) * (Ty + En))
      (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    lk h l = Some e -> In (h, e) l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [discriminate|].
    destruct (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd h h') eqn:E.
    - intro H. injection H as <-. left. rewrite (oe_frozen_sound_head_eqb_true _ _ E). reflexivity.
    - intro H. right. apply IH. exact H.
  Qed.

  Lemma oe_frozen_sound_syms_inl {V : Type} (C : collage V Ty En Sym Fk Att Gen Sk Obj)
      (h : head Ty Sym Fk Att Gen Sk Obj) ss r :
    In (h, (ss, r)) (kb_syms_of C) ->
    (forall k, h <> hfk k) -> (forall g, h <> h_gen Ty Sym Fk Att Gen Sk Obj g) ->
    exists ty, r = inl ty.
  Proof.
    intros Hin Hk Hg. unfold kb_syms_of in Hin. rewrite !in_app_iff in Hin.
    destruct Hin as [H|[H|[H|[H|[H|H]]]]]; apply in_map_iff in H; destruct H as [p [Hp _]];
      inversion Hp; subst;
      first [exfalso; exact (Hk _ eq_refl) | exfalso; exact (Hg _ eq_refl) | (eexists; reflexivity)].
  Qed.
End Lk.

Definition oe_frozen_sound_sem {V Ty Sym Fk Att G K Obj : Type}
    (fkf : Fk -> option nat -> option nat) (genv : G -> option nat)
    (env : V -> option nat) (t : term V Ty Sym Fk Att G K Obj) : option nat :=
  term_fold env (fun _ _ => None) (fun _ _ => None) fkf (fun _ _ => None) genv
    (fun _ => None) t.

Lemma oe_frozen_sound_lift {V Ty Sym Fk Att G K Obj : Type}
    (fkf : Fk -> option nat -> option nat) (genv : G -> option nat) (env : V -> option nat) :
  forall t : sch_term V Ty Sym Fk Att Obj,
  oe_frozen_sound_sem (K := K) fkf genv env (@col_sch_lift V Ty Sym Fk Att G K Obj t)
  = term_fold env (fun _ _ => None) (fun _ _ => None) fkf (fun _ _ => None)
      (fun g : Empty_set => match g with end) (fun g : Empty_set => match g with end) t.
Proof.
  intro t. induction t as [x|f args|a u IH|k u IH|g|g|o ty];
    unfold oe_frozen_sound_sem in *; cbn [col_sch_lift term_fold]; try reflexivity.
  all: try (rewrite IH; reflexivity); try (destruct g).
Qed.

Lemma oe_frozen_sound_agree {V Ty Sym Fk Att G K Obj En0 : Type}
    (fkf : Fk -> option nat -> option nat) (genv : G -> option nat)
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (Kd : forall x y : K, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En0, {x = y} + {x <> y})
    syms c (env env' : V -> option nat)
    (Hag : forall x, ctx_lookup V Ty En0 Vd x c <> None -> env x = env' x) :
  forall (t : term V Ty Sym Fk Att G K Obj) s,
    kb_sort Vd Tyd Symd Fkd Attd Gd Kd Objd End syms c t = Some s ->
    oe_frozen_sound_sem fkf genv env t = oe_frozen_sound_sem fkf genv env' t.
Proof.
  intro t. induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros s Hs;
    unfold oe_frozen_sound_sem in *; cbn [term_fold]; try reflexivity.
  - apply Hag. cbn [kb_sort] in Hs. rewrite Hs. discriminate.
  - cbn [kb_sort] in Hs.
    assert (Hu : exists s', kb_sort Vd Tyd Symd Fkd Attd Gd Kd Objd End syms c u = Some s').
    { destruct (kb_sort Vd Tyd Symd Fkd Attd Gd Kd Objd End syms c u) as [s'|];
        [exists s'; reflexivity|].
      exfalso.
      destruct (sym_lookup Ty En0 Sym Fk Att G K Obj Tyd Symd Fkd Attd Gd Kd Objd
                  (h_fk Ty Sym Fk Att G K Obj k) syms) as [[[|s0 [|s1 ss]] r]|];
        discriminate. }
    destruct Hu as [s' Hu]. rewrite (IH s' Hu). reflexivity.
Qed.

Lemma oe_frozen_sound_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (c : X) (l : list (K * X)) :
  base_term_type.assoc_lookup dec k l = Some c -> In (k, c) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [->|_]; intro H.
  - injection H as ->. left. reflexivity.
  - right. exact (IH H).
Qed.

Definition oe_frozen_sound_W {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (End : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (s : Ty + En) (m : option nat) : Prop :=
  match s with
  | inl _ => True
  | inr en => exists n, m = Some n /\ In n (sat_en End T en)
  end.

Section Core.
  Context {V Ty Sym En Fk Att Gen Sk Obj : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable P : inst_pres V Ty En Sym Fk Att V V Obj.
  Variable genv : V -> option nat.

  Hypothesis Hfkc : forall k a b n,
    base_term_type.assoc_lookup Fkd k (sch_fks (inst_sch P)) = Some (a, b) ->
    In n (sat_en End T a) -> exists n', sat_fk Fkd T k n = Some n' /\ In n' (sat_en End T b).
  Hypothesis Hgv : forall g en, In (g, en) (inst_gens P) ->
    exists n, genv g = Some n /\ In n (sat_en End T en).
  Hypothesis Hts : ts_eqs (sch_ts (inst_sch P)) = [].
  Hypothesis Hseq : forall eq, In eq (sch_eqs (inst_sch P)) ->
    forall n, In n (sat_en End T (sch_eq_en eq)) ->
    ecl_oe_tval Fkd T n (sch_eq_lhs eq) = ecl_oe_tval Fkd T n (sch_eq_rhs eq).
  Hypothesis Hieq : forall w, In w (inst_eqs P) ->
    oe_frozen_sound_sem (fun k m => match m with Some n => sat_fk Fkd T k n | None => None end)
      genv (fun _ => None) (ieq_lhs w)
    = oe_frozen_sound_sem (fun k m => match m with Some n => sat_fk Fkd T k n | None => None end)
      genv (fun _ => None) (ieq_rhs w).

  Lemma oe_frozen_sound_core : forall l r en1,
    provable Vd Tyd Symd Fkd Attd Vd Vd Objd End (col_theory (inst_collage P)) [] l r ->
    sort_of Vd Tyd Symd Fkd Attd Vd Vd Objd End (col_theory (inst_collage P)) [] l = Some (inr en1) ->
    exists n,
      oe_frozen_sound_sem (fun k m => match m with Some n => sat_fk Fkd T k n | None => None end)
        genv (fun _ => None) l = Some n
      /\ oe_frozen_sound_sem (fun k m => match m with Some n => sat_fk Fkd T k n | None => None end)
        genv (fun _ => None) r = Some n.
  Proof.
    intros l r en1 Hpv Hs.
    pose (mfk := fun (k : Fk) (m : option nat) => match m with Some n => sat_fk Fkd T k n | None => None end).
    assert (HSym : forall f ss r0 ms,
      sym_lookup Ty En Sym Fk Att V V Obj Tyd Symd Fkd Attd Vd Vd Objd
        (h_sym Ty Sym Fk Att V V Obj f) (kb_syms (col_theory (inst_collage P))) = Some (ss, r0) ->
      Forall2 (oe_frozen_sound_W End T) ss ms ->
      oe_frozen_sound_W End T r0 ((fun _ _ => None) f ms)).
    { intros f ss r0 ms Hl _.
      apply (oe_frozen_sound_look_in Tyd Symd Fkd Attd Vd Vd Objd) in Hl.
      unfold col_theory, col_to_kb in Hl. cbn [kb_syms] in Hl.
      destruct (oe_frozen_sound_syms_inl _ _ _ _ Hl (fun k H => ltac:(discriminate H))
        (fun g H => ltac:(discriminate H))) as [ty ->].
      exact I. }
    assert (HAtt : forall a s r0 m,
      sym_lookup Ty En Sym Fk Att V V Obj Tyd Symd Fkd Attd Vd Vd Objd
        (h_att Ty Sym Fk Att V V Obj a) (kb_syms (col_theory (inst_collage P))) = Some ([s], r0) ->
      oe_frozen_sound_W End T s m -> oe_frozen_sound_W End T r0 ((fun _ _ => None) a m)).
    { intros a s r0 m Hl _.
      apply (oe_frozen_sound_look_in Tyd Symd Fkd Attd Vd Vd Objd) in Hl.
      unfold col_theory, col_to_kb in Hl. cbn [kb_syms] in Hl.
      destruct (oe_frozen_sound_syms_inl _ _ _ _ Hl (fun k H => ltac:(discriminate H))
        (fun g H => ltac:(discriminate H))) as [ty ->].
      exact I. }
    assert (HSk : forall g r0,
      sym_lookup Ty En Sym Fk Att V V Obj Tyd Symd Fkd Attd Vd Vd Objd
        (h_sk Ty Sym Fk Att V V Obj g) (kb_syms (col_theory (inst_collage P))) = Some ([], r0) ->
      oe_frozen_sound_W End T r0 ((fun _ => None) g)).
    { intros g r0 Hl.
      apply (oe_frozen_sound_look_in Tyd Symd Fkd Attd Vd Vd Objd) in Hl.
      unfold col_theory, col_to_kb in Hl. cbn [kb_syms] in Hl.
      destruct (oe_frozen_sound_syms_inl _ _ _ _ Hl (fun k H => ltac:(discriminate H))
        (fun g H => ltac:(discriminate H))) as [ty ->].
      exact I. }
    assert (HObj : forall o ty r0,
      sym_lookup Ty En Sym Fk Att V V Obj Tyd Symd Fkd Attd Vd Vd Objd
        (h_obj Ty Sym Fk Att V V Obj o ty) (kb_syms (col_theory (inst_collage P))) = Some ([], r0) ->
      oe_frozen_sound_W End T r0 ((fun _ _ => None) o ty)).
    { intros o ty r0 Hl.
      apply (oe_frozen_sound_look_in Tyd Symd Fkd Attd Vd Vd Objd) in Hl.
      unfold col_theory, col_to_kb in Hl. cbn [kb_syms] in Hl.
      destruct (oe_frozen_sound_syms_inl _ _ _ _ Hl (fun k H => ltac:(discriminate H))
        (fun g H => ltac:(discriminate H))) as [ty' ->].
      exact I. }
    assert (HFk : forall k s0 r0 m,
      sym_lookup Ty En Sym Fk Att V V Obj Tyd Symd Fkd Attd Vd Vd Objd
        (h_fk Ty Sym Fk Att V V Obj k) (kb_syms (col_theory (inst_collage P))) = Some ([s0], r0) ->
      oe_frozen_sound_W End T s0 m -> oe_frozen_sound_W End T r0 (mfk k m)).
    { intros k s0 r0 m Hl Hw.
      change (kb_syms (col_theory (inst_collage P))) with (kb_syms_of (inst_collage P)) in Hl.
      rewrite (oe_frozen_sound_lk_syms Tyd Symd Fkd Attd Vd Vd Objd) in Hl.
      destruct (base_term_type.assoc_lookup Fkd k (col_fks (inst_collage P))) as [[a b]|] eqn:E;
        [|discriminate Hl].
      inversion Hl; subst s0 r0.
      change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)) in E.
      destruct Hw as [n [-> Hn]].
      destruct (Hfkc k a b n E Hn) as [n' [Hn' Hnb]].
      exists n'. split; [exact Hn'|exact Hnb]. }
    assert (HGen : forall g r0,
      sym_lookup Ty En Sym Fk Att V V Obj Tyd Symd Fkd Attd Vd Vd Objd
        (h_gen Ty Sym Fk Att V V Obj g) (kb_syms (col_theory (inst_collage P))) = Some ([], r0) ->
      oe_frozen_sound_W End T r0 (genv g)).
    { intros g r0 Hl.
      apply ecl_o12_dw_lk_gen in Hl.
      unfold col_theory, col_to_kb, kb_syms_of in Hl. cbn [kb_syms] in Hl.
      rewrite !in_app_iff in Hl.
      destruct Hl as [Hl|[Hl|[Hl|[Hl|[Hl|Hl]]]]]; apply in_map_iff in Hl;
        destruct Hl as [p [Hp Hin]]; try discriminate Hp.
      destruct p as [g' en]. cbn in Hp. inversion Hp; subst.
      cbn in Hin. exact (Hgv g en Hin). }
    assert (HEqs : forall c l0 r0 s, In (c, l0, r0) (kb_eqs (col_theory (inst_collage P))) ->
      ctx_declared (col_theory (inst_collage P)) c ->
      sort_of Vd Tyd Symd Fkd Attd Vd Vd Objd End (col_theory (inst_collage P)) c l0 = Some s ->
      sort_of Vd Tyd Symd Fkd Attd Vd Vd Objd End (col_theory (inst_collage P)) c r0 = Some s ->
      forall env, ecl_o12_dw_c_env_ok V Ty En Vd (option nat) (oe_frozen_sound_W End T) c env ->
      ecl_o12_dw_c_sem V Ty Sym Fk Att V V Obj (option nat) (fun _ _ => None) mfk (fun _ _ => None)
        genv (fun _ => None) (fun _ _ => None) env l0
      = ecl_o12_dw_c_sem V Ty Sym Fk Att V V Obj (option nat) (fun _ _ => None) mfk (fun _ _ => None)
        genv (fun _ => None) (fun _ _ => None) env r0).
    { intros c l0 r0 s Hin Hd Hsl Hsr env Henv.
      unfold col_theory, col_to_kb in Hin. cbn [kb_eqs] in Hin.
      apply in_map_iff in Hin. destruct Hin as [e [He Hine]].
      unfold inst_collage, sch_collage in Hine. cbn [col_eqs] in Hine.
      rewrite Hts in Hine. rewrite !in_app_iff in Hine.
      destruct Hine as [[Hine|Hine]|Hine].
      - apply in_map_iff in Hine. destruct Hine as [eq [<- Hq]].
        unfold col_eq_to_kb, sch_eq_to_col in He. cbn in He. inversion He; subst. clear He.
        assert (Hw : oe_frozen_sound_W End T (inr (sch_eq_en eq)) (env (sch_eq_var eq))).
        { apply Henv. cbn. destruct (Vd (sch_eq_var eq) (sch_eq_var eq)) as [_|n];
            [reflexivity|exfalso; apply n; reflexivity]. }
        destruct Hw as [n [Hn Hin_n]].
        assert (Hag : forall x, ctx_lookup V Ty En Vd x
                    [(sch_eq_var eq, inr (sch_eq_en eq))] <> None ->
                  env x = (fun _ => Some n) x).
        { intros x Hx. cbn in Hx.
          destruct (Vd x (sch_eq_var eq)) as [->|_]; [exact Hn|].
          exfalso. apply Hx. reflexivity. }
        change (oe_frozen_sound_sem (K := V) mfk genv env (col_sch_lift (sch_eq_lhs eq))
              = oe_frozen_sound_sem (K := V) mfk genv env (col_sch_lift (sch_eq_rhs eq))).
        rewrite (oe_frozen_sound_agree mfk genv Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env
                   (fun _ => Some n) Hag _ _ Hsl).
        rewrite (oe_frozen_sound_agree mfk genv Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env
                   (fun _ => Some n) Hag _ _ Hsr).
        rewrite !(oe_frozen_sound_lift mfk genv (fun _ => Some n)).
        exact (Hseq eq Hq n Hin_n).
      - cbn in Hine. destruct Hine.
      - apply in_map_iff in Hine. destruct Hine as [w [<- Hw]].
        unfold col_eq_to_kb, inst_eq_to_col in He. cbn in He. inversion He; subst. clear He.
        assert (Hag : forall x, ctx_lookup V Ty En Vd x [] <> None -> env x = (fun _ => None) x).
        { intros x Hx. exfalso. apply Hx. reflexivity. }
        change (oe_frozen_sound_sem mfk genv env (ieq_lhs w) = oe_frozen_sound_sem mfk genv env (ieq_rhs w)).
        rewrite (oe_frozen_sound_agree mfk genv Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env
                   (fun _ => None) Hag _ _ Hsl).
        rewrite (oe_frozen_sound_agree mfk genv Vd Tyd Symd Fkd Attd Vd Vd Objd End _ _ env
                   (fun _ => None) Hag _ _ Hsr).
        exact (Hieq w Hw). }
    assert (Hsnd := ecl_o12_dw_c_sound V Ty En Sym Fk Att V V Obj Vd Tyd Symd Fkd Attd Vd Vd Objd End
      (option nat) (oe_frozen_sound_W End T) (fun _ _ => None) mfk (fun _ _ => None) genv
      (fun _ => None) (fun _ _ => None) (col_theory (inst_collage P))
      HSym HFk HAtt HGen HSk HObj HEqs [] l r Hpv (fun _ => None)
      (fun x s Hx => ltac:(discriminate Hx))).
    pose proof (ecl_o12_dw_c_typed V Ty En Sym Fk Att V V Obj Vd Tyd Symd Fkd Attd Vd Vd Objd End
      (option nat) (oe_frozen_sound_W End T) (fun _ _ => None) mfk (fun _ _ => None) genv
      (fun _ => None) (fun _ _ => None) (kb_syms (col_theory (inst_collage P)))
      HSym HFk HAtt HGen HSk HObj [] (fun _ => None) (fun x s Hx => ltac:(discriminate Hx))
      l (inr en1) Hs) as Hty.
    destruct Hty as [n [Hn _]].
    exists n. split.
    - exact Hn.
    - rewrite <- Hn. symmetry. exact Hsnd.
  Qed.
End Core.

Lemma oe_frozen_sound_kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (dec k k') as [->|_]; intro H.
  - injection H as ->. left. reflexivity.
  - right. exact (IH H).
Qed.

Theorem ecl_oe_frozen_sound_proof : ecl_oe_frozen_sound.
Proof.
  unfold ecl_oe_frozen_sound.
  intros Hwv Htm V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12.
  intros Hctx e be r l r' en1 Hbe Hr Hsl Hpv.
  pose proof Hctx as Hctx0.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hans & Ho & Ho1 & Hread & Ho12).
  assert (Hent : In e (sch_ens (q_dst Q1))).
  { unfold E.eval_inst in Ho1.
    apply Proofs.eval_comp_law_loop.ecl_bind_inv in Ho1 as [ens [Hens Ho1]].
    cbn zeta beta in Ho1.
    apply Proofs.eval_comp_law_loop.ecl_bind_inv in Ho1 as [fks [_ Ho1]]. cbn beta in Ho1.
    apply Proofs.eval_comp_law_loop.ecl_bind_inv in Ho1 as [atts [_ Ho1]]. cbn beta in Ho1.
    inversion Ho1; subst.
    unfold E.ev_ens in Hens.
    cbn [Spec.eval_comp_law.ecl_out_view Spec.eval_comp_law.vw_rows
         Spec.eval_inst.evo_ens] in Hr.
    destruct (key_lookup En2_eq_dec e ens) as [p|] eqn:Hkl; [|contradiction].
    pose proof (oe_frozen_sound_kl_in _ _ _ _ Hkl) as Hkin.
    destruct (Proofs.eval_comp_law_loop.ecl_map_in _ _ _ Hens (e, p) Hkin) as [a [Ha Hfa]].
    pose proof (Proofs.eval_comp_law_s_rows_o.ro_ens_fst V_eq_dec En1_eq_dec En2_eq_dec T q Q1 a (e, p) Hfa)
      as Hfa'.
    cbn in Hfa'. subst a. exact Ha. }
  pose proof (Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
    Proofs.eval_comp_law_s_block.ecl_s_block_proof
    Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12
    Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12 e Hent) as (b' & Hb' & Hiff).
  rewrite Hbe in Hb'. injection Hb' as <-.
  destruct (proj1 (Hiff r) Hr) as (Hfit & _).
  unfold ecl_query_ok in Hqok1.
  destruct Hqok1 as (Hts & Hwf1 & Hwf2 & Hdr & Hchk & Hsks1 & Hnd1).
  pose proof (Hnd1 e be Hbe) as Hnd'.
  destruct (Proofs.eval_comp_law_s_where_q_sat.ecl_where_q_sat_presents java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec d fuel I T A Hinst) as (Hndr & Hen & Hnf & Hinj & Hfk & Hgen).
  assert (Hfkc : forall k a b n,
    Spec.base_term_type.assoc_lookup Fk1_eq_dec k
      (sch_fks (inst_sch (qb_frozen (q_src Q1) be))) = Some (a, b) ->
    In n (sat_en En1_eq_dec T a) ->
    exists n', sat_fk Fk1_eq_dec T k n = Some n' /\ In n' (sat_en En1_eq_dec T b)).
  { intros k a b n Hlk Hn.
    change (sch_fks (inst_sch (qb_frozen (q_src Q1) be))) with (sch_fks (q_src Q1)) in Hlk.
    rewrite <- Hsch in Hlk.
    apply (oe_frozen_sound_en_iff En1_eq_dec T) in Hn. destruct Hn as [rr Hrow].
    pose proof (Hen _ _ _ Hrow) as Hpe.
    assert (Hpf : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I b (t_fk k rr)).
    { unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in Hpe |- *.
      change (kb_syms (col_theory (inst_collage I))) with (kb_syms_of (inst_collage I)) in Hpe |- *.
      cbn [kb_sort].
      rewrite (oe_frozen_sound_lk_syms Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 Gen_eq_dec Sk_eq_dec Obj_eq_dec).
      change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
      rewrite Hlk. rewrite Hpe. cbn.
      destruct (En1_eq_dec a a) as [_|N]; [reflexivity|exfalso; apply N; reflexivity]. }
    destruct (Hfk _ _ _ _ _ Hrow Hpf) as (y' & r2 & Hy & Hyin & _).
    exists y'. split; [exact Hy|].
    apply (oe_frozen_sound_en_iff En1_eq_dec T). exists r2. exact Hyin. }
  assert (Hgv : forall g en, In (g, en) (inst_gens (qb_frozen (q_src Q1) be)) ->
    exists n, (match Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells r) with
               | Some (inl n) => Some n | _ => None end) = Some n
              /\ In n (sat_en En1_eq_dec T en)).
  { intros g en Hin.
    change (In (g, en) (qb_gens_of (qb_from be))) in Hin.
    destruct (Proofs.eval_comp_law_s_where_q2.wq_cells V_eq_dec En1_eq_dec T (qb_from be) e r
      Hnd' Hfit g en (Proofs.eval_comp_law_s_where_q2.wq_gens_in _ _ _ Hin)) as (x & Hc & Hx).
    exists x. rewrite Hc. split; [reflexivity|exact Hx]. }
  assert (Hts' : ts_eqs (sch_ts (inst_sch (qb_frozen (q_src Q1) be))) = []).
  { change (ts_eqs (sch_ts (q_src Q1)) = []).
    destruct Hts1 as [H1 _]. rewrite H1. reflexivity. }
  destruct (oe_frozen_sound_core V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Obj_eq_dec En1_eq_dec T (qb_frozen (q_src Q1) be)
    (fun g => match Spec.base_term_type.assoc_lookup V_eq_dec g (er_cells r) with
              | Some (inl n) => Some n | _ => None end)
    Hfkc Hgv Hts'
    (fun seq Hq n Hn => Htm V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx0 seq n Hq Hn)
    (fun w Hw => Hwv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 Hctx0 e be r w Hbe Hr Hw)
    l r' en1 Hpv Hsl) as (n & H1 & H2).
  exists n. split; [exact H1|exact H2].
Qed.

Print Assumptions ecl_oe_frozen_sound_proof.
