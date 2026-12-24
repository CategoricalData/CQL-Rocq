(* Helper file for piece eval-inst-valid.
   Congruence for two transforms on a well-sorted term: if the images of
   every generator under h1 and h2 are provably equal, so are the images
   of the term. Nothing here is assumed. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_saturate Spec.base_transform Spec.eval_inst
  Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Proofs.base_term Proofs.base_term_type
  Proofs.sort_with_check_agree Proofs.check_sort_to_sort_of
  Proofs.declare_monotone Proofs.pi_values_complete.
From CqlCoq Require Spec.declare_monotone.
Module E := Spec.eval_inst.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Set Warnings "-register-all".

From CqlCoq Require Import Proofs.eval_inst_valid_where.

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Cong.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Context (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
          (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
          (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
          (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
          (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
          (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (D : term_decls Ty En Sym Fk Att Gen1 Sk1 Cls)
          (h1 h2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
          (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen2 Sk2 Obj).

  Local Abbreviation tm1 := (term V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen2 Sk2 Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation ap1 := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h1).
  Local Abbreviation ap2 := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h2).
  Local Abbreviation syms := (Spec.base_decide_free.kb_syms th).
  Local Abbreviation pv := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th []).
  Local Abbreviation pva := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
     Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th []).

  Lemma evc_ctx_nil : Spec.base_decide_sound.ctx_declared th [].
  Proof. intros x s []. Qed.

  Lemma evc_cong (objs : list (Obj * Ty))
      (Hsym : forall f dom cod, maps_to (Spec.base_sig.sig_syms (td_sig D)) f (dom, cod) ->
                lk (h_sym f) syms = Some (map inl dom, inl cod))
      (Hatt : forall a en ty, maps_to (td_atts D) a (en, ty) ->
                lk (h_att a) syms = Some ([inr en], inl ty))
      (Hfk : forall k en1 en2, maps_to (td_fks D) k (en1, en2) ->
                lk (h_fk k) syms = Some ([inr en1], inr en2))
      (Hobj : forall o ty, In (o, ty) objs -> lk (h_obj o ty) syms = Some ([], inl ty))
      (Hsk : td_sks D = [])
      (Hg1 : forall g en, maps_to (td_gens D) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h1 g = Some u
                        /\ ks syms [] u = Some (inr en))
      (Hg2 : forall g en, maps_to (td_gens D) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h2 g = Some u
                        /\ ks syms [] u = Some (inr en))
      (Hp : forall g en u1 u2, maps_to (td_gens D) g en ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h1 g = Some u1 ->
              Spec.base_transform.tf_gen_img Gen1_eq_dec h2 g = Some u2 ->
              pv u1 u2) :
    forall (t : tm1) s, has_sort obj_test D [] [] t s ->
      incl (Spec.base_collage.term_objs t) objs ->
      forall u1 u2, ap1 t = inl u1 -> ap2 t = inl u2 -> pv u1 u2.
  Proof.
    pose proof (evw_sort obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec D h1
                  syms objs Hsym Hatt Hfk Hobj Hsk Hg1) as S1.
    pose proof (evw_sort obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec D h2
                  syms objs Hsym Hatt Hfk Hobj Hsk Hg2) as S2.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
        incl (Spec.base_collage.term_objs t) objs ->
        forall u1 u2, ap1 t = inl u1 -> ap2 t = inl u2 -> pv u1 u2) _ _ _ _ _ _ _ t); clear t.
    - intros x s H. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH s H Hi u1 u2 Hu1 Hu2.
      pose proof (S1 _ s H Hi u1 Hu1) as Su1.
      pose proof (S2 _ s H Hi u2 Hu2) as Su2.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [Spec.base_transform.tf_apply] in Hu1, Hu2.
      match type of Hu1 with
      | match ?G args with _ => _ end = _ => set (G1 := G) in Hu1 end.
      match type of Hu2 with
      | match ?G args with _ => _ end = _ => set (G2 := G) in Hu2 end.
      destruct (G1 args) as [us1|] eqn:EG1; [|discriminate Hu1].
      destruct (G2 args) as [us2|] eqn:EG2; [|discriminate Hu2].
      injection Hu1 as <-. injection Hu2 as <-.
      eapply Spec.base_decide_sound.pv_sym; [exact evc_ctx_nil | | exact Su1 | exact Su2].
      cbn in Hi. clear - IH HF Hi EG1 EG2. subst G1 G2. revert dom us1 us2 HF Hi EG1 EG2.
      induction IH as [|a args Ha _ IH']; intros dom us1 us2 HF Hi EG1 EG2;
        inversion HF as [|a' d args' dom' Had HF']; subst.
      + cbn in EG1, EG2. injection EG1 as <-. injection EG2 as <-. constructor.
      + cbn in EG1, EG2.
        destruct (ap1 a) as [ua1|] eqn:Ea1 in EG1; [|discriminate EG1].
        destruct (ap2 a) as [ua2|] eqn:Ea2 in EG2; [|discriminate EG2].
        match type of EG1 with
        | match ?G args with _ => _ end = _ =>
          destruct (G args) as [us1'|] eqn:Eus1 in EG1; [|discriminate EG1] end.
        match type of EG2 with
        | match ?G args with _ => _ end = _ =>
          destruct (G args) as [us2'|] eqn:Eus2 in EG2; [|discriminate EG2] end.
        injection EG1 as <-. injection EG2 as <-.
        constructor.
        * exact (Ha _ Had (fun p Hp => Hi p (in_or_app _ _ _ (or_introl Hp))) _ _ Ea1 Ea2).
        * exact (IH' dom' us1' us2' HF' (fun p Hp => Hi p (in_or_app _ _ _ (or_intror Hp)))
                   Eus1 Eus2).
    - intros a arg IH s H Hi u1 u2 Hu1 Hu2.
      pose proof (S1 _ s H Hi u1 Hu1) as Su1.
      pose proof (S2 _ s H Hi u2 Hu2) as Su2.
      inversion H; subst. cbn in Hi, Hu1, Hu2.
      destruct (ap1 arg) as [ua1|] eqn:Ea1 in Hu1; [|discriminate Hu1].
      destruct (ap2 arg) as [ua2|] eqn:Ea2 in Hu2; [|discriminate Hu2].
      injection Hu1 as <-. injection Hu2 as <-.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
        eapply Spec.base_decide_sound.pv_att;
          [exact (IH _ Ha Hi _ _ Ea1 Ea2) | exact Su1 | exact Su2] end.
    - intros k arg IH s H Hi u1 u2 Hu1 Hu2.
      pose proof (S1 _ s H Hi u1 Hu1) as Su1.
      pose proof (S2 _ s H Hi u2 Hu2) as Su2.
      inversion H; subst. cbn in Hi, Hu1, Hu2.
      destruct (ap1 arg) as [ua1|] eqn:Ea1 in Hu1; [|discriminate Hu1].
      destruct (ap2 arg) as [ua2|] eqn:Ea2 in Hu2; [|discriminate Hu2].
      injection Hu1 as <-. injection Hu2 as <-.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
        eapply Spec.base_decide_sound.pv_fk;
          [exact (IH _ Ha Hi _ _ Ea1 Ea2) | exact Su1 | exact Su2] end.
    - intros g s H _ u1 u2 Hu1 Hu2. inversion H; subst. cbn in Hu1, Hu2.
      match goal with Hm : maps_to _ g ?en |- _ =>
        destruct (Spec.base_transform.tf_gen_img Gen1_eq_dec h1 g) as [w1|] eqn:E1 in Hu1;
          [|discriminate Hu1];
        destruct (Spec.base_transform.tf_gen_img Gen1_eq_dec h2 g) as [w2|] eqn:E2 in Hu2;
          [|discriminate Hu2];
        injection Hu1 as <-; injection Hu2 as <-;
        exact (Hp g en w1 w2 Hm E1 E2) end.
    - intros k s H. inversion H; subst.
      match goal with Hm : maps_to _ k _ |- _ =>
        rewrite Hsk in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros o ty s H Hi u1 u2 Hu1 Hu2.
      pose proof (S1 _ s H Hi u1 Hu1) as Su1.
      cbn in Hu1, Hu2. injection Hu1 as <-. injection Hu2 as <-.
      eapply Spec.base_decide_sound.pv_refl; [exact evc_ctx_nil | exact Su1].
  Qed.

End Cong.

Section TransRev.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
          (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
          (done : list V)
          (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 V V Gen Sk Obj).

  Local Abbreviation qtm := (term V Ty Sym Fk1 Att1 V V Obj).
  Local Abbreviation tr :=
    (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done).
  Local Abbreviation ap := (Spec.base_transform.tf_apply V_eq_dec V_eq_dec h).

  (* The other way round from evw_trans: a side the WHERE check reads
     as Some u is sent to u by h, once h agrees with every generator the
     check reads. *)
  Lemma evc_trans_rev
      (Hsk : td_sks D = [])
      (Hg : forall g en u, maps_to (td_gens D) g en ->
              tr (t_gen g) = E.ev_ok (Some u) ->
              Spec.base_transform.tf_gen_img V_eq_dec h g = Some u) :
    forall (t : qtm) s, has_sort obj_test D [] [] t s ->
      forall u, tr t = E.ev_ok (Some u) -> ap t = inl u.
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
         forall u, tr t = E.ev_ok (Some u) -> ap t = inl u) _ _ _ _ _ _ _ t); clear t.
    - intros x s H. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH s H u Hu.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [E.ev_trans1] in Hu. cbn [Spec.base_transform.tf_apply].
      match type of Hu with
      | E.ev_bind (?F args) _ = _ => set (F0 := F) in Hu end.
      match goal with |- (match ?G args with _ => _ end) = _ => set (G0 := G) end.
      destruct (F0 args) as [o|w] eqn:EF; cbn in Hu; [|discriminate Hu].
      destruct o as [us|]; [|discriminate Hu]. injection Hu as <-.
      assert (Gx : G0 args = inl us).
      { clear - IH HF EF. subst F0 G0. revert dom us HF EF.
        induction IH as [|a args Ha _ IH']; intros dom us HF EF;
          inversion HF as [|a' d args' dom' Had HF']; subst.
        - cbn in EF. injection EF as <-. reflexivity.
        - cbn in EF.
          destruct (tr a) as [oa|w] eqn:Ea in EF; cbn in EF; [|discriminate EF].
          destruct oa as [ua|]; [|discriminate EF].
          match type of EF with
          | E.ev_bind (?G args) _ = _ =>
            destruct (G args) as [o'|w'] eqn:Eus in EF; cbn in EF; [|discriminate EF] end.
          destruct o' as [us'|]; [|discriminate EF]. injection EF as <-.
          cbn. rewrite (Ha _ Had ua Ea), (IH' _ _ HF' Eus). reflexivity. }
      rewrite Gx. reflexivity.
    - intros a arg IH s H u Hu. inversion H; subst. cbn in Hu |- *.
      destruct (tr arg) as [oa|w] eqn:Ea in Hu; cbn in Hu; [|discriminate Hu].
      destruct oa as [ua|]; [|discriminate Hu]. injection Hu as <-.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
        rewrite (IH _ Ha ua Ea) end. reflexivity.
    - intros k arg IH s H u Hu. inversion H; subst. cbn in Hu |- *.
      destruct (tr arg) as [oa|w] eqn:Ea in Hu; cbn in Hu; [|discriminate Hu].
      destruct oa as [ua|]; [|discriminate Hu]. injection Hu as <-.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
        rewrite (IH _ Ha ua Ea) end. reflexivity.
    - intros g s H u Hu. inversion H; subst.
      match goal with Hm : maps_to _ g _ |- _ =>
        cbn; rewrite (Hg _ _ _ Hm Hu); reflexivity end.
    - intros k s H. inversion H; subst.
      match goal with Hm : maps_to _ k _ |- _ =>
        rewrite Hsk in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros o ty s H u Hu. cbn in Hu. injection Hu as <-. reflexivity.
  Qed.

  (* What reading a generator as Some u says about the row. *)
  Lemma evc_gen_read : forall g u,
    tr (t_gen g) = E.ev_ok (Some u) ->
    In g done /\ exists n,
      assoc_lookup V_eq_dec g (E.er_cells r) = Some (inl n)
      /\ Spec.base_saturate.sat_repr T n = Some u.
  Proof.
    intros g u H. cbn [E.ev_trans1] in H.
    unfold E.ev_mem, E.ev_cell_row, E.ev_cell, E.ev_repr in H.
    destruct (existsb (fun y => if V_eq_dec g y then true else false) done) eqn:Em;
      [|discriminate H].
    split.
    - apply existsb_exists in Em as (y & Hy & Hgy).
      destruct (V_eq_dec g y) as [->|]; [exact Hy | discriminate Hgy].
    - destruct (assoc_lookup V_eq_dec g (E.er_cells r)) as [[n|c]|] eqn:Ec;
        cbn in H; try discriminate H.
      destruct (Spec.base_saturate.sat_repr T n) as [u'|] eqn:Er; cbn in H;
        [|discriminate H].
      injection H as <-. exists n. split; [reflexivity | exact Er].
  Qed.

End TransRev.
