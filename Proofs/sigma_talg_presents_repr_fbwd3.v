(* Piece sigma-talg-presents-repr, faith direction eqI => eqS (fbwd3):
   discharges the named Prop fb2_K1 of sigma_talg_presents_repr_fbwd2.v
   for any presentation with no equations (both instantiations: the
   representable instance, and its sigma presentation), by the
   entity-sorted relational soundness theorem of sigma_pw_reflect_sem.v
   with carrier the schema terms in context (v: c):
     el e a:= a has sort e,
     eqv a b:= vals_eq over the schema,
     gen g     |-> var v,   fk k b |-> fk k b.
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_mapping Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate
  Spec.base_talg Spec.base_saturate_correct Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables
  Proofs.base_decide_sound
  Proofs.sigma_talg_presents_repr_tot Proofs.sigma_talg_presents_repr_back
  Proofs.sigma_talg_presents_repr_fbwd Proofs.sigma_talg_presents_repr_fbwd2.
From CqlCoq Require Proofs.sigma_types_iff_base Proofs.sigma_types_commute_rows
  Proofs.sigma_types_commute_presents Proofs.sigma_tables Proofs.sigma_pres
  Spec.sigma_tables Spec.base_mapping_check Spec.base_diverge_guard
  Spec.sigma_pres Spec.sigma_talg_presents_repr
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_j
  Proofs.sigma_pw_reflect_m1 Proofs.sigma_pw_reflect_tab
  Proofs.sigma_pw_trans_sort Proofs.delta_inst_provable.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

Section K1.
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

  Local Abbreviation esd := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tS := (term V Ty Sym Fk Att Empty_set Empty_set Obj).
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Variable P : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable PT : sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End P T.
  Variable v : V.
  Variable c : En.
  Variable g : Gen.
  Variable Hgens : col_gens (inst_collage P) = [(g, c)].
  Variable Heqs : inst_eqs P = [].
  Variable Hc : In c (sch_ens (inst_sch P)).

  Local Abbreviation S := (inst_sch P).
  Local Abbreviation thI := (col_to_kb (inst_collage P)).
  Local Notation ksI gm t :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms thI) gm t).
  Local Abbreviation symI :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation symS :=
    (sym_lookup Ty En Sym Fk Att Empty_set Empty_set Obj Tyd Symd Fkd Attd esd esd Objd).
  Local Notation thS L := (col_to_kb (with_vals (sch_col S) L)).
  Local Notation ksS L gm t :=
    (kb_sort Vd Tyd Symd Fkd Attd esd esd Objd End (kb_syms (thS L)) gm t).
  Local Notation provS L :=
    (provable Vd Tyd Symd Fkd Attd esd esd Objd End (thS L)).
  Local Abbreviation G0 := [(v, @inr Ty En c)].
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).

  (* ---- the model ---- *)
  Definition k1_el (e : En) (a : tS) : Prop := ksS [] G0 a = Some (inr e).
  Definition k1_eqv (a b : tS) : Prop :=
    vals_eq Vd Tyd Symd Fkd Attd esd esd Objd End (sch_col S) G0 a b.
  Definition k1_Gi (_ : Gen) (a : tS) : Prop :=
    a = @t_var V Ty Sym Fk Att Empty_set Empty_set Obj v.
  Definition k1_Fi (k : Fk) (b a : tS) : Prop :=
    a = @t_fk V Ty Sym Fk Att Empty_set Empty_set Obj k b.

  Lemma k1_eqv_sym : forall a b, k1_eqv a b -> k1_eqv b a.
  Proof. intros a b [l H]. exists l. apply pv_symm. exact H. Qed.

  Lemma k1_eqv_trans : forall a b d, k1_eqv a b -> k1_eqv b d -> k1_eqv a d.
  Proof.
    intros a b d [l1 H1] [l2 H2]. exists (l1 ++ l2). eapply pv_trans.
    - apply (pv_mono (sch_col S) l1); [|exact H1].
      intros p Hp. apply in_or_app. left. exact Hp.
    - apply (pv_mono (sch_col S) l2); [|exact H2].
      intros p Hp. apply in_or_app. right. exact Hp.
  Qed.

  Lemma k1_ctx_decl L : ctx_declared (thS L) G0.
  Proof.
    intros x s [E|[]]. injection E as <- <-.
    cbn [col_to_kb kb_tys]. unfold kb_tys_of. apply in_or_app. right.
    apply in_map. exact Hc.
  Qed.

  (* foreign keys: the same table entry in both theories *)
  Lemma k1_fk_lk : forall L k,
    symS (h_fk Ty Sym Fk Att Empty_set Empty_set Obj k) (kb_syms (thS L)) =
    symI (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms thI).
  Proof.
    intros L k. rewrite lk_nonobj_wv by (intros; reflexivity).
    rewrite !Proofs.sigma_pw_trans_sort.ks_fk. reflexivity.
  Qed.

  (* an entity-sorted lifted schema term has its sort over the schema *)
  Lemma k1_lift_ent : forall (l : tS) cx e, ksI cx (lift l) = Some (inr e) ->
    forall L, ksS L cx l = Some (inr e).
  Proof.
    intros l. induction l as [y|f args|a u IH|k u IH|q|q|o ty]; intros cx e H L.
    - cbn in H |- *. exact H.
    - cbn [col_sch_lift] in H. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      destruct (Proofs.sigma_pw_reflect_j.j_no_sym (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H).
    - cbn [col_sch_lift] in H. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      destruct (Proofs.sigma_pw_reflect_j.j_no_att (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H).
    - cbn [col_sch_lift] in H. apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (Proofs.sigma_pw_reflect_j.j_fk_shape (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H1) as [e1 ->].
      eapply ksort_fk_intro; [|exact (IH _ _ H2 L)].
      rewrite k1_fk_lk. exact H1.
    - destruct q.
    - destruct q.
    - cbn [col_sch_lift] in H. apply ksort_obj_inv in H.
      destruct (Proofs.sigma_pw_reflect_j.j_no_obj (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ _ H).
  Qed.

  Local Abbreviation den := (Proofs.sigma_pw_reflect_sem.den tS k1_Gi k1_Fi).

  (* an entity observable on c: its instance at g is an instance term of
     the same entity, and it is a value of that term in the model *)
  Lemma k1_path : forall (e : tS) en L, ksS L G0 e = Some (inr en) ->
    ksI [] (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g) (lift e))
      = Some (inr en) /\
    forall rho, den rho (subst1 Vd v (@t_gen V Ty Sym Fk Att Gen Sk Obj g) (lift e)) e.
  Proof.
    intros e. induction e as [y|f args|a u IH|k u IH|q|q|o ty]; intros en L H.
    - cbn in H. destruct (Vd y v) as [->|Hn]; [|discriminate].
      injection H as <-. cbn [col_sch_lift subst1].
      destruct (Vd v v) as [_|Hn]; [|exfalso; apply Hn; reflexivity].
      split.
      + cbn [kb_sort]. rewrite Proofs.sigma_pw_trans_sort.ks_gen, Hgens. cbn.
        destruct (Gend g g) as [_|Hn]; [reflexivity|exfalso; apply Hn; reflexivity].
      + intros rho. cbn. reflexivity.
    - exfalso. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      rewrite lk_nonobj_wv in H by (intros; reflexivity).
      rewrite str_lk_sym_full in H.
      destruct (assoc_lookup Symd f _) as [[d r]|]; discriminate.
    - exfalso. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      rewrite lk_nonobj_wv in H by (intros; reflexivity).
      rewrite lk_att in H by reflexivity.
      destruct (assoc_lookup Attd a _) as [[e1 t1]|]; discriminate.
    - apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      assert (H1' := H1). rewrite k1_fk_lk in H1'.
      destruct (Proofs.sigma_pw_reflect_j.j_fk_shape (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H1') as [e1 ->].
      destruct (IH e1 L H2) as [IH1 IH2].
      cbn [col_sch_lift subst1]. split.
      + eapply ksort_fk_intro; [exact H1'|exact IH1].
      + intros rho. cbn. exists u. split; [exact (IH2 rho)|reflexivity].
    - destruct q.
    - destruct q.
    - exfalso. apply ksort_obj_inv in H.
      apply lk_obj_out in H. destruct H as [H _]. discriminate H.
  Qed.

  (* entity-sorted sides of a schema equation, read in the model *)
  Lemma k1_den_lift : forall (l : tS) x en e rho b0,
    ksI [(x, @inr Ty En en)] (lift l) = Some (inr e) ->
    (forall a, rho x a -> k1_eqv a b0) -> k1_el en b0 ->
    forall a, den rho (lift l) a ->
      k1_eqv a (tm_subst (fun _ : V => b0) l) /\
      k1_el e (tm_subst (fun _ : V => b0) l).
  Proof.
    intros l. induction l as [y|f args|a0 u IH|k u IH|q|q|o ty];
      intros x en e rho b0 H Hrho Hb0 a Ha.
    - cbn in H. destruct (Vd y x) as [->|Hn]; [|discriminate].
      injection H as <-. cbn in Ha |- *. split; [exact (Hrho a Ha)|exact Hb0].
    - exfalso. cbn [col_sch_lift] in H. apply ksort_sym_inv in H. destruct H as [ss [H _]].
      destruct (Proofs.sigma_pw_reflect_j.j_no_sym (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H).
    - exfalso. cbn [col_sch_lift] in H. apply ksort_att_inv in H. destruct H as [s0 [H _]].
      destruct (Proofs.sigma_pw_reflect_j.j_no_att (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H).
    - cbn [col_sch_lift] in H. apply ksort_fk_inv in H. destruct H as [s0 [H1 H2]].
      destruct (Proofs.sigma_pw_reflect_j.j_fk_shape (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ H1) as [e1 ->].
      cbn [col_sch_lift Proofs.sigma_pw_reflect_sem.den] in Ha.
      destruct Ha as [b [Hb Hf]]. unfold k1_Fi in Hf. subst a.
      destruct (IH x en e1 rho b0 H2 Hrho Hb0 b Hb) as [[l1 Hp] Hel].
      cbn [tm_subst].
      assert (Hlk : symS (h_fk Ty Sym Fk Att Empty_set Empty_set Obj k)
                      (kb_syms (thS l1)) = Some ([inr e1], inr e))
        by (rewrite k1_fk_lk; exact H1).
      assert (Hlk0 : symS (h_fk Ty Sym Fk Att Empty_set Empty_set Obj k)
                      (kb_syms (thS [])) = Some ([inr e1], inr e))
        by (rewrite k1_fk_lk; exact H1).
      assert (Hel1 : ksS l1 G0 (tm_subst (fun _ : V => b0) u) = Some (inr e1))
        by (eapply (ks_wv_mono _ []); [intros p []|exact Hel]).
      destruct (pv_sorted _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd esd esd Objd End
                  _ _ _ _ Hp) as [s2 [E3 E4]].
      rewrite Hel1 in E4. injection E4 as <-.
      split.
      + exists l1. apply pv_fk with (s := inr e); [exact Hp| |];
          unfold sort_of; eapply ksort_fk_intro; eassumption.
      + unfold k1_el. eapply ksort_fk_intro; eassumption.
    - destruct q.
    - destruct q.
    - exfalso. cbn [col_sch_lift] in H. apply ksort_obj_inv in H.
      destruct (Proofs.sigma_pw_reflect_j.j_no_obj (Tyd := Tyd) (Symd := Symd)
                  (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                  (Objd := Objd) (V := V) P _ _ _ _ H).
  Qed.

  Lemma k1_gen_ok : forall g0 e,
    symI (h_gen Ty Sym Fk Att Gen Sk Obj g0) (kb_syms thI) = Some ([], inr e) ->
    Proofs.sigma_pw_reflect_sem.good tS k1_el k1_eqv e (k1_Gi g0).
  Proof.
    intros g0 e H. rewrite Proofs.sigma_pw_trans_sort.ks_gen, Hgens in H. cbn in H.
    destruct (Gend g0 g) as [->|Hn]; [|discriminate].
    injection H as <-.
    assert (Hv : k1_el c (@t_var V Ty Sym Fk Att Empty_set Empty_set Obj v)).
    { unfold k1_el. cbn. destruct (Vd v v) as [_|Hn]; [reflexivity|].
      exfalso. apply Hn. reflexivity. }
    unfold Proofs.sigma_pw_reflect_sem.good, k1_Gi. split; [|split].
    - exists (@t_var V Ty Sym Fk Att Empty_set Empty_set Obj v). split; [reflexivity|exact Hv].
    - intros a ->. exact Hv.
    - intros a b -> ->. exists []. apply pv_refl with (s := inr c);
        [apply k1_ctx_decl|exact Hv].
  Qed.

  Lemma k1_fk_tot : forall k e1 e2 b,
    symI (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms thI) = Some ([inr e1], inr e2) ->
    k1_el e1 b -> exists a, k1_Fi k b a /\ k1_el e2 a.
  Proof.
    intros k e1 e2 b H Hb.
    exists (@t_fk V Ty Sym Fk Att Empty_set Empty_set Obj k b). split; [reflexivity|].
    unfold k1_el in *. eapply ksort_fk_intro; [rewrite k1_fk_lk; exact H|exact Hb].
  Qed.

  Lemma k1_fk_el : forall k e1 e2 b a,
    symI (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms thI) = Some ([inr e1], inr e2) ->
    k1_el e1 b -> k1_Fi k b a -> k1_el e2 a.
  Proof.
    intros k e1 e2 b a H Hb Hf. unfold k1_Fi in Hf. subst a.
    unfold k1_el in *. eapply ksort_fk_intro; [rewrite k1_fk_lk; exact H|exact Hb].
  Qed.

  Lemma k1_fk_fun : forall k e1 e2 b b' a a',
    symI (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms thI) = Some ([inr e1], inr e2) ->
    k1_el e1 b -> k1_el e1 b' ->
    k1_eqv b b' -> k1_Fi k b a -> k1_Fi k b' a' -> k1_eqv a a'.
  Proof.
    intros k e1 e2 b b' a a' H Hb Hb' [l Hp] Hf Hf'. unfold k1_Fi in Hf, Hf'.
    subst a a'. exists l.
    unfold k1_el in Hb, Hb'.
    apply pv_fk with (s := inr e2); [exact Hp| |]; unfold sort_of;
      (eapply ksort_fk_intro; [rewrite k1_fk_lk; exact H|]);
      (eapply (ks_wv_mono _ []); [intros p []|eassumption]).
  Qed.

  Lemma k1_eqs_ok : forall c0 l r e rho a a',
    In (c0, l, r) (kb_eqs thI) ->
    ctx_declared thI c0 ->
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End thI c0 l = Some (inr e) ->
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End thI c0 r = Some (inr e) ->
    @Proofs.sigma_pw_reflect_sem.valid V Ty En Sym Fk Att Gen Sk Obj
      Vd Tyd Symd Fkd Attd Gend Skd Objd End thI tS k1_el k1_eqv rho c0 ->
    den rho l a -> den rho r a' -> k1_eqv a a'.
  Proof.
    intros c0 l r e rho a a' Hin Hd Hl Hr Hv Ha Ha'.
    change (kb_eqs thI) with (map col_eq_to_kb (col_eqs (inst_collage P))) in Hin.
    unfold inst_collage, sch_collage in Hin. cbn [col_eqs] in Hin.
    rewrite Heqs in Hin. cbn [map] in Hin. rewrite app_nil_r in Hin.
    rewrite map_app, in_app_iff in Hin. destruct Hin as [Hin|Hin].
    - rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [Eq Hq]].
      unfold col_eq_to_kb, sch_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
      injection Eq as <- <- <-.
      set (x := sch_eq_var q) in *. set (en := sch_eq_en q) in *.
      assert (Hx : sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End thI
                     [(x, inr en)] (@t_var V Ty Sym Fk Att Gen Sk Obj x) = Some (inr en)).
      { unfold sort_of. cbn. destruct (Vd x x) as [_|Hn]; [reflexivity|].
        exfalso. apply Hn. reflexivity. }
      destruct (Hv x en Hx) as [[b0 [Hb0r Hb0]] [_ Hpair]].
      assert (Hrho : forall a0, rho x a0 -> k1_eqv a0 b0)
        by (intros a0 Ha0; exact (Hpair a0 b0 Ha0 Hb0r)).
      unfold sort_of in Hl, Hr.
      destruct (k1_den_lift _ x en e rho b0 Hl Hrho Hb0 a Ha) as [E1 _].
      destruct (k1_den_lift _ x en e rho b0 Hr Hrho Hb0 a' Ha') as [E2 _].
      assert (Hax : k1_eqv (tm_subst (fun _ : V => b0) (sch_eq_lhs q))
                           (tm_subst (fun _ : V => b0) (sch_eq_rhs q))).
      { exists []. apply pv_subst with (theta := [(x, inr en)]).
        - apply pv_ax with (s := inr e).
          + assert (Hi : In (col_eq_to_kb (sch_eq_to_col q))
                       (kb_eqs (thS (@nil (Obj * Ty))))).
            { change (kb_eqs (thS (@nil (Obj * Ty)))) with
                (map col_eq_to_kb (col_eqs (with_vals (sch_col S) (@nil (Obj * Ty))))).
              apply in_map. unfold with_vals, sch_col, sch_collage. cbn [col_eqs].
              apply in_or_app. left. apply in_or_app. left. apply in_map. exact Hq. }
            unfold col_eq_to_kb, sch_eq_to_col in Hi. cbn [ceq_ctx ceq_lhs ceq_rhs] in Hi.
            rewrite !Proofs.delta_inst_provable.col_sch_lift_id_proof in Hi. exact Hi.
          + intros y s Hy. exact (Hd y s Hy).
          + unfold sort_of. exact (k1_lift_ent _ _ _ Hl []).
          + unfold sort_of. exact (k1_lift_ent _ _ _ Hr []).
        - apply k1_ctx_decl.
        - intros y s Hy. unfold sort_of in Hy |- *. cbn in Hy.
          destruct (Vd y x) as [_|Hn]; [|discriminate]. injection Hy as <-.
          cbv beta. exact Hb0. }
      eapply k1_eqv_trans; [exact E1|].
      eapply k1_eqv_trans; [exact Hax|].
      apply k1_eqv_sym. exact E2.
    - exfalso. rewrite map_map in Hin. apply in_map_iff in Hin.
      destruct Hin as [q [Eq _]].
      unfold col_eq_to_kb, ts_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
      injection Eq as <- <- <-.
      apply (Proofs.sigma_pw_reflect_m1.ts_side_not_inr (Vd := Vd) (Tyd := Tyd)
               (Symd := Symd) (Fkd := Fkd) (Attd := Attd) (Gend := Gend) (Skd := Skd)
               (Objd := Objd) (End := End) (inst_collage P) [] (ts_eq_ctx q)
               (ts_eq_lhs q) e Proofs.sigma_pw_reflect_tab.objlits_nil).
      rewrite app_nil_r. exact Hl.
  Qed.

  Lemma k1_sat_nf : forall t : tm, sat_nf Fkd Gend T t = talg_nf Fkd Gend T t.
  Proof.
    intros t. induction t as [y|f args|a u IH|k u IH|q|q|o ty]; try reflexivity.
  Qed.

  Lemma fb3_K1 : fb2_K1 Vd Tyd Symd Fkd Attd Gend Objd End P T v c g.
  Proof.
    intros e en x He Hnf.
    destruct (k1_path e en _ He) as [Ht Hden].
    destruct PT as (P1 & P2 & P3 & _).
    destruct (P3 en _ Ht) as (x' & r & Hx' & Hin & Hpr).
    rewrite k1_sat_nf, Hnf in Hx'. injection Hx' as <-.
    rewrite (Proofs.sigma_types_commute_rows.sat_repr_of_in T x en r P1 Hin).
    pose proof (P2 _ _ _ Hin) as Hr.
    destruct (str_abs_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End P v c g Hgens r en Hr)
      as (H1 & H2 & _).
    destruct (k1_path (str_abs v r) en [] (H1 [])) as [_ Hden2].
    rewrite H2 in Hden2.
    set (rho := fun (_ : V) (_ : tS) => False).
    assert (Hv : @Proofs.sigma_pw_reflect_sem.valid V Ty En Sym Fk Att Gen Sk Obj
      Vd Tyd Symd Fkd Attd Gend Skd Objd End thI tS k1_el k1_eqv rho []).
    { intros y e0 H. unfold sort_of in H. cbn in H. discriminate. }
    exact (Proofs.sigma_pw_reflect_sem.sound (Vd := Vd) (Tyd := Tyd) (Symd := Symd)
             (Fkd := Fkd) (Attd := Attd) (Gend := Gend) (Skd := Skd) (Objd := Objd)
             (End := End) thI tS k1_el k1_eqv k1_Gi k1_Fi k1_eqv_sym k1_eqv_trans
             (Proofs.sigma_pw_reflect_j.j_no_sym (Tyd := Tyd) (Symd := Symd)
                (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                (Objd := Objd) (V := V) P)
             (Proofs.sigma_pw_reflect_j.j_no_att (Tyd := Tyd) (Symd := Symd)
                (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                (Objd := Objd) (V := V) P)
             (Proofs.sigma_pw_reflect_j.j_no_sk (Tyd := Tyd) (Symd := Symd)
                (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                (Objd := Objd) (V := V) P)
             (Proofs.sigma_pw_reflect_j.j_no_obj (Tyd := Tyd) (Symd := Symd)
                (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                (Objd := Objd) (V := V) P)
             k1_gen_ok
             (Proofs.sigma_pw_reflect_j.j_fk_shape (Tyd := Tyd) (Symd := Symd)
                (Fk2d := Fkd) (Att2d := Attd) (Gend := Gend) (Skd := Skd)
                (Objd := Objd) (V := V) P)
             k1_fk_tot k1_fk_el k1_fk_fun k1_eqs_ok
             [] _ _ Hpr en rho e (str_abs v r) Ht Hv (Hden rho) (Hden2 rho)).
  Qed.

End K1.

(* ------------------------------------------------------------------ *)
(* fb2_K1 at the two concrete instances.                               *)
(* ------------------------------------------------------------------ *)

Lemma fb3_K1_S {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelI : nat)
  (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) :
  col_decider_right Vd Tyd Symd F1d A1d Gd Skd Od E1d dI ->
  In c (sch_ens (map_src M)) ->
  saturate_inst E1d F1d Gd dI fuelI (repr_inst (Sk := Sk) (map_src M) g c)
    = run_ok TI ->
  forall v,
  fb2_K1 Vd Tyd Symd F1d A1d Gd Od E1d (repr_inst (Sk := Sk) (map_src M) g c)
    TI v c g.
Proof.
  intros Hd Hc Hsat v.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_saturate
                Vd Tyd Symd F1d A1d Gd Skd Od E1d dI fuelI _ TI Hd Hsat) as PT.
  exact (fb3_K1 Vd Tyd Symd F1d A1d Gd Skd Od E1d _ TI PT v c g eq_refl eq_refl Hc).
Qed.

Lemma fb3_K1_T {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (E2d : forall x y : En2,  {x = y} + {x <> y})
  (F2d : forall x y : Fk2,  {x = y} + {x <> y})
  (A2d : forall x y : Att2, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
  (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
          (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelJ : nat)
  (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
  col_decider_right Vd Tyd Symd F2d A2d Gd Skd Od E2d dJ ->
  Spec.sigma_tables.sigma_tables Vd E1d F1d A1d Tyd Symd E2d F2d A2d Gd Skd Od
    dv dJ fuelJ M (repr_inst (map_src M) g c) = Spec.sigma_tables.sgt_ok o ->
  forall c2 v, map_en_img E1d M c = Some c2 ->
  fb2_K1 Vd Tyd Symd F2d A2d Gd Od E2d (Spec.sigma_tables.sgt_out_pres o)
    (Spec.sigma_tables.sgt_out_tables o) v c2 g.
Proof.
  intros Hmw Hd Hsgt c2 v Himg.
  pose proof (Proofs.sigma_types_commute_presents.presents_of_sigma
                Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od dv dJ fuelJ M _ o
                Hd Hsgt) as PT.
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d Tyd Symd E2d F2d A2d
              Gd Skd Od dv dJ fuelJ M _ o) Hsgt) as (Hsp & _ & _ & _ & _).
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1
              Att1 En2 Fk2 Att2 Gen Sk Obj Vd E1d F1d A1d M _ _) Hsp)
    as (HJ & _ & Hgens & Heqs).
  assert (EG : inst_gens (Spec.sigma_tables.sgt_out_pres o) = [(g, c2)]).
  { cbn [inst_gens repr_inst] in Hgens.
    destruct (inst_gens (Spec.sigma_tables.sgt_out_pres o)) as [|[g' c2'] l'];
      [inversion Hgens|].
    inversion Hgens as [|a0 b0 l0 l1 Hab Hr]; subst.
    destruct Hab as [E1 E2]. cbn in E1, E2. subst g'.
    rewrite Himg in E2. injection E2 as <-.
    inversion Hr. reflexivity. }
  assert (EC : col_gens (inst_collage (Spec.sigma_tables.sgt_out_pres o)) = [(g, c2)]).
  { unfold inst_collage. cbn zeta. cbn [col_gens sch_collage].
    rewrite EG. reflexivity. }
  assert (EQ : inst_eqs (Spec.sigma_tables.sgt_out_pres o) = []).
  { cbn [inst_eqs repr_inst] in Heqs. inversion Heqs. reflexivity. }
  assert (Hc2 : In c2 (sch_ens (inst_sch (Spec.sigma_tables.sgt_out_pres o)))).
  { rewrite HJ. destruct Hmw as (_ & _ & _ & Hens & _).
    apply (Hens c c2). unfold map_en_img in Himg.
    eapply Proofs.sigma_types_iff_base.assoc_lookup_in. exact Himg. }
  exact (fb3_K1 Vd Tyd Symd F2d A2d Gd Skd Od E2d _ _ PT v c2 g EC EQ Hc2).
Qed.

(* ------------------------------------------------------------------ *)
(* The backward halves of br_faith_S / br_faith_T with fb2_K1          *)
(* discharged: only the named Prop fb2_HEQ remains as a premise.        *)
(* ------------------------------------------------------------------ *)

Lemma fb3_faith_S_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
          (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelI : nat)
  (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (AI : talg V Ty Sym Sk Att1 Obj) :
  col_decider_right Vd Tyd Symd F1d A1d Gd Skd Od E1d dI ->
  In c (sch_ens (map_src M)) ->
  saturate_inst E1d F1d Gd dI fuelI (repr_inst (Sk := Sk) (map_src M) g c)
    = run_ok TI ->
  talg_of Vd Tyd E1d Symd F1d A1d Gd Skd Od
    (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))
    (inst_collage (repr_inst (Sk := Sk) (map_src M) g c)) TI = ta_ok AI ->
  forall v,
  fb2_HEQ Vd Tyd Symd F1d A1d Od E1d (repr_inst (Sk := Sk) (map_src M) g c)
    TI AI v c ->
  forall tau t t' s s',
    Spec.sigma_talg_presents_repr.sortS Vd Tyd Symd E1d F1d A1d Od M c v t
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.sortS Vd Tyd Symd E1d F1d A1d Od M c v t'
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.rdS Vd F1d Gd g TI v t = ta_ok s ->
    Spec.sigma_talg_presents_repr.rdS Vd F1d Gd g TI v t' = ta_ok s' ->
    Spec.sigma_talg_presents_repr.eqI Vd Tyd Symd A1d Skd Od M c g AI s s' ->
    Spec.sigma_talg_presents_repr.eqS Vd Tyd Symd E1d F1d A1d Od M c v t t'.
Proof.
  intros Hd Hc Hsat HA v HEQ.
  exact (fb2_faith_S_bwd Vd Tyd Symd E1d F1d A1d Gd Skd Od dI M c g fuelI TI AI
           Hd Hc Hsat HA v
           (fb3_K1_S Vd Tyd Symd E1d F1d A1d Gd Skd Od dI M c g fuelI TI Hd Hc Hsat v)
           HEQ).
Qed.

Lemma fb3_faith_T_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  (Vd  : forall x y : V,    {x = y} + {x <> y})
  (Tyd : forall x y : Ty,   {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (E1d : forall x y : En1,  {x = y} + {x <> y})
  (F1d : forall x y : Fk1,  {x = y} + {x <> y})
  (A1d : forall x y : Att1, {x = y} + {x <> y})
  (E2d : forall x y : En2,  {x = y} + {x <> y})
  (F2d : forall x y : Fk2,  {x = y} + {x <> y})
  (A2d : forall x y : Att2, {x = y} + {x <> y})
  (Gd  : forall x y : Gen,  {x = y} + {x <> y})
  (Skd : forall x y : Sk,   {x = y} + {x <> y})
  (Od  : forall x y : Obj,  {x = y} + {x <> y})
  (java_tys : list (Ty * Cls))
  (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
  (fk_var : V) (dv : Spec.base_diverge_guard.diverge_opts)
  (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
          (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (c : En1) (g : Gen) (fuelJ : nat)
  (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  Spec.base_mapping_check.map_wf java_tys obj_test fk_var M ->
  col_decider_right Vd Tyd Symd F2d A2d Gd Skd Od E2d dJ ->
  Spec.sigma_tables.sigma_tables Vd E1d F1d A1d Tyd Symd E2d F2d A2d Gd Skd Od
    dv dJ fuelJ M (repr_inst (map_src M) g c) = Spec.sigma_tables.sgt_ok o ->
  forall c2 v, map_en_img E1d M c = Some c2 ->
  fb2_HEQ Vd Tyd Symd F2d A2d Od E2d (Spec.sigma_tables.sgt_out_pres o)
    (Spec.sigma_tables.sgt_out_tables o) (Spec.sigma_tables.sgt_out_talg o) v c2 ->
  forall tau u u' w w',
    Spec.sigma_talg_presents_repr.sortT Vd Tyd Symd E2d F2d A2d Od M v c2 u
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.sortT Vd Tyd Symd E2d F2d A2d Od M v c2 u'
      = Some (inl tau) ->
    Spec.sigma_talg_presents_repr.rdT Vd F2d Gd g o v u = ta_ok w ->
    Spec.sigma_talg_presents_repr.rdT Vd F2d Gd g o v u' = ta_ok w' ->
    Spec.sigma_talg_presents_repr.eqJ Vd Tyd Symd A2d Skd Od M o w w' ->
    Spec.sigma_talg_presents_repr.eqT Vd Tyd Symd E2d F2d A2d Od M v c2 u u'.
Proof.
  intros Hmw Hd Hsgt c2 v Himg HEQ.
  exact (fb2_faith_T_bwd Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys
           obj_test fk_var dv dJ M c g fuelJ o Hmw Hd Hsgt c2 v Himg
           (fb3_K1_T Vd Tyd Symd E1d F1d A1d E2d F2d A2d Gd Skd Od java_tys
              obj_test fk_var dv dJ M c g fuelJ o Hmw Hd Hsgt c2 v Himg)
           HEQ).
Qed.

Print Assumptions fb3_faith_S_bwd.
Print Assumptions fb3_faith_T_bwd.
