(* Helper file for piece eval-inst-valid.
   A WHERE side read in a finished row: ev_trans1 and tf_apply of the
   row's transform agree on a well-sorted term of the frozen block, and
   the image has the term's sort in I's theory (with its literals
   declared). Nothing here is assumed. *)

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

Section Trans.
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

  Lemma evw_trans
      (Hsk : td_sks D = [])
      (Hg : forall g en, maps_to (td_gens D) g en ->
              exists u, tr (t_gen g) = E.ev_ok (Some u)
                        /\ Spec.base_transform.tf_gen_img V_eq_dec h g = Some u) :
    forall (t : qtm) s, has_sort obj_test D [] [] t s ->
      exists u, tr t = E.ev_ok (Some u) /\ ap t = inl u.
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
         exists u, tr t = E.ev_ok (Some u) /\ ap t = inl u) _ _ _ _ _ _ _ t); clear t.
    - intros x s H. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH s H.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [E.ev_trans1 Spec.base_transform.tf_apply].
      match goal with |- context [E.ev_bind (?F args)] => set (F0 := F) end.
      match goal with |- context [?G args] =>
        lazymatch G with F0 => fail | _ => set (G0 := G) end end.
      assert (Gx : exists us, F0 args = E.ev_ok (Some us) /\ G0 args = inl us).
      { clear - IH HF. subst F0 G0. revert dom HF.
        induction IH as [|a args Ha _ IH']; intros dom HF;
          inversion HF as [|a' d args' dom' Had HF']; subst.
        - exists []. split; reflexivity.
        - destruct (Ha _ Had) as (u & Hu1 & Hu2).
          destruct (IH' _ HF') as (us & Hus1 & Hus2).
          exists (u :: us). cbn. rewrite Hu1, Hu2. cbn. rewrite Hus1, Hus2.
          split; reflexivity. }
      destruct Gx as (us & G1 & G2).
      exists (t_sym f us). rewrite G1, G2. split; reflexivity.
    - intros a arg IH s H. inversion H; subst.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
        destruct (IH _ Ha) as (u & Hu1 & Hu2) end.
      exists (t_att a u). cbn. rewrite Hu1, Hu2. split; reflexivity.
    - intros k arg IH s H. inversion H; subst.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
        destruct (IH _ Ha) as (u & Hu1 & Hu2) end.
      exists (t_fk k u). cbn. rewrite Hu1, Hu2. split; reflexivity.
    - intros g s H. inversion H; subst.
      match goal with Hm : maps_to _ g _ |- _ =>
        destruct (Hg _ _ Hm) as (u & Hu1 & Hu2) end.
      exists u. split; [exact Hu1|]. cbn. rewrite Hu2. reflexivity.
    - intros k s H. inversion H; subst.
      match goal with Hm : maps_to _ k _ |- _ =>
        rewrite Hsk in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros o ty s H. exists (t_obj o ty). split; reflexivity.
  Qed.

End Trans.

#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Sort.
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
          (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj).

  Local Abbreviation tm1 := (term V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk Att Gen2 Sk2 Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen2 Sk2 Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen2 Sk2 Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation ap := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h).
  Local Abbreviation osw := (@Proofs.check_sort_to_sort_of.csso_osw Ty En).

  Lemma evw_srt_eqb_refl (s : srt) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; simpl; [destruct (Ty_eq_dec a a)|destruct (En_eq_dec a a)];
      congruence.
  Qed.

  Ltac evw_refl :=
    first [ rewrite evw_srt_eqb_refl
          | match goal with |- context [if ?d ?a ?a then _ else _] =>
              destruct (d a a) as [_|evw_n]; [|congruence] end ].

  Lemma evw_sort (syms : list entry) (objs : list (Obj * Ty))
      (Hsym : forall f dom cod, maps_to (Spec.base_sig.sig_syms (td_sig D)) f (dom, cod) ->
                lk (h_sym f) syms = Some (map inl dom, inl cod))
      (Hatt : forall a en ty, maps_to (td_atts D) a (en, ty) ->
                lk (h_att a) syms = Some ([inr en], inl ty))
      (Hfk : forall k en1 en2, maps_to (td_fks D) k (en1, en2) ->
                lk (h_fk k) syms = Some ([inr en1], inr en2))
      (Hobj : forall o ty, In (o, ty) objs -> lk (h_obj o ty) syms = Some ([], inl ty))
      (Hsk : td_sks D = [])
      (Hg : forall g en, maps_to (td_gens D) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                        /\ ks syms [] u = Some (inr en)) :
    forall (t : tm1) s, has_sort obj_test D [] [] t s ->
      incl (Spec.base_collage.term_objs t) objs ->
      forall u, ap t = inl u -> ks syms [] u = Some (osw s).
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
        incl (Spec.base_collage.term_objs t) objs ->
        forall u, ap t = inl u -> ks syms [] u = Some (osw s)) _ _ _ _ _ _ _ t); clear t.
    - intros x s H. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH s H Hi u Hu.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [Spec.base_transform.tf_apply] in Hu.
      match type of Hu with
      | match ?G args with _ => _ end = _ => set (G0 := G) in Hu end.
      destruct (G0 args) as [us|] eqn:EG; [|discriminate Hu].
      injection Hu as <-.
      rewrite Proofs.sort_with_check_agree.swc_ks_sym, (Hsym f dom cod Hm).
      replace (Proofs.sort_with_check_agree.swc_args_ok _ _ _ _ _ _ _ _ _ _ _ _ _)
        with true; [reflexivity|].
      symmetry. cbn in Hi. clear - IH HF Hi EG. subst G0. revert dom us HF Hi EG.
      induction IH as [|a args Ha _ IH']; intros dom us HF Hi EG;
        inversion HF as [|a' d args' dom' Had HF']; subst.
      + cbn in EG. injection EG as <-. reflexivity.
      + cbn in EG.
        destruct (ap a) as [ua|] eqn:Ea in EG; [|discriminate EG].
        match type of EG with
        | match ?G args with _ => _ end = _ =>
          destruct (G args) as [us'|] eqn:Eus in EG; [|discriminate EG] end.
        injection EG as <-. cbn.
        rewrite (Ha _ Had (fun p Hp => Hi p (in_or_app _ _ _ (or_introl Hp))) _ Ea).
        cbn. evw_refl. cbn.
        exact (IH' dom' us' HF' (fun p Hp => Hi p (in_or_app _ _ _ (or_intror Hp))) Eus).
    - intros a arg IH s H Hi u Hu. inversion H; subst. cbn in Hi, Hu.
      destruct (ap arg) as [ua|] eqn:Ea in Hu; [|discriminate Hu]. injection Hu as <-.
      match goal with
      | Hm : maps_to _ a (?en, ?ty), Ha : has_sort _ _ _ _ arg _ |- _ =>
        simpl; rewrite (Hatt a en ty Hm), (IH _ Ha Hi _ Ea); simpl;
        evw_refl; reflexivity
      end.
    - intros k arg IH s H Hi u Hu. inversion H; subst. cbn in Hi, Hu.
      destruct (ap arg) as [ua|] eqn:Ea in Hu; [|discriminate Hu]. injection Hu as <-.
      match goal with
      | Hm : maps_to _ k (?en1, ?en2), Ha : has_sort _ _ _ _ arg _ |- _ =>
        simpl; rewrite (Hfk k en1 en2 Hm), (IH _ Ha Hi _ Ea); simpl;
        evw_refl; reflexivity
      end.
    - intros g s H _ u Hu. inversion H; subst. cbn in Hu.
      match goal with Hm : maps_to _ g ?en |- _ =>
        destruct (Hg g en Hm) as (u' & Hu1 & Hu2) end.
      rewrite Hu1 in Hu. injection Hu as <-. exact Hu2.
    - intros k s H. inversion H; subst.
      match goal with Hm : maps_to _ k _ |- _ =>
        rewrite Hsk in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros o ty s H Hi u Hu. inversion H; subst. cbn in Hu. injection Hu as <-.
      simpl. rewrite (Hobj o ty (Hi (o, ty) (or_introl eq_refl))). reflexivity.
  Qed.

  Lemma evw_objs_incl : forall (t : tm1) u, ap t = inl u ->
    incl (Spec.base_collage.term_objs t) (Spec.base_collage.term_objs u).
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun t => forall u, ap t = inl u ->
        incl (Spec.base_collage.term_objs t) (Spec.base_collage.term_objs u))
      _ _ _ _ _ _ _ t); clear t.
    - intros x u _ p [].
    - intros f args IH u Hu.
      cbn [Spec.base_transform.tf_apply] in Hu.
      match type of Hu with
      | match ?G args with _ => _ end = _ => set (G0 := G) in Hu end.
      destruct (G0 args) as [us|] eqn:EG; [|discriminate Hu].
      injection Hu as <-. cbn [Spec.base_collage.term_objs].
      clear - IH EG. subst G0. revert us EG.
      induction IH as [|a args Ha _ IH']; intros us EG.
      + intros p [].
      + cbn in EG.
        destruct (ap a) as [ua|] eqn:Ea in EG; [|discriminate EG].
        match type of EG with
        | match ?G args with _ => _ end = _ =>
          destruct (G args) as [us'|] eqn:Eus in EG; [|discriminate EG] end.
        injection EG as <-. cbn [flat_map].
        intros p Hp. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. exact (Ha _ Ea p Hp).
        * right. exact (IH' _ Eus p Hp).
    - intros a arg IH u Hu. cbn in Hu.
      destruct (ap arg) as [ua|] eqn:Ea in Hu; [|discriminate Hu]. injection Hu as <-.
      exact (IH _ Ea).
    - intros k arg IH u Hu. cbn in Hu.
      destruct (ap arg) as [ua|] eqn:Ea in Hu; [|discriminate Hu]. injection Hu as <-.
      exact (IH _ Ea).
    - intros g u _ p [].
    - intros k u _ p [].
    - intros o ty u Hu. cbn in Hu. injection Hu as <-. intros p Hp; exact Hp.
  Qed.

  Lemma evw_objs_ok : forall (t : tm1) s, has_sort obj_test D [] [] t s ->
    forall p, In p (Spec.base_collage.term_objs t) ->
      In (snd p) (Spec.base_sig.sig_sorts (td_sig D))
      /\ exists c, maps_to (td_java_tys D) (snd p) c /\ obj_test c (fst p) = obj_ok.
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun t => forall s, has_sort obj_test D [] [] t s ->
        forall p, In p (Spec.base_collage.term_objs t) ->
          In (snd p) (Spec.base_sig.sig_sorts (td_sig D))
          /\ exists c, maps_to (td_java_tys D) (snd p) c /\ obj_test c (fst p) = obj_ok)
      _ _ _ _ _ _ _ t); clear t.
    - intros x s _ p [].
    - intros f args IH s H p Hp.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      cbn [Spec.base_collage.term_objs] in Hp. clear - IH HF Hp. revert dom HF Hp.
      induction IH as [|a args Ha _ IH']; intros dom HF Hp;
        inversion HF as [|a' d args' dom' Had HF']; subst; [destruct Hp|].
      cbn [flat_map] in Hp. apply in_app_or in Hp as [Hp|Hp].
      + exact (Ha _ Had p Hp).
      + exact (IH' _ HF' Hp).
    - intros a arg IH s H p Hp. inversion H; subst. cbn in Hp.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ => exact (IH _ Ha p Hp) end.
    - intros k arg IH s H p Hp. inversion H; subst. cbn in Hp.
      match goal with Ha : has_sort _ _ _ _ arg _ |- _ => exact (IH _ Ha p Hp) end.
    - intros g s _ p [].
    - intros k s _ p [].
    - intros o ty s H p [<-|[]]. inversion H; subst. cbn [fst snd].
      match goal with
      | Hm : maps_to _ ty ?c, Ho : obj_test ?c o = obj_ok, Hd : sort_declared _ _ |- _ =>
        split; [exact Hd | exists c; split; [exact Hm | exact Ho]]
      end.
  Qed.

End Sort.

Section Eq.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj Cls : Type}.
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
          (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
          (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
          (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
          (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
          (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
          (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
          (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
          (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
          (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
          (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
          (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
  Context (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
          (D1 : term_decls Ty En Sym Fk Att Gen1 Sk1 Cls)
          (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen Sk Obj)
          (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj).

  Local Abbreviation ap := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h).
  Local Abbreviation sorts :=
    (Spec.base_sig.sig_sorts
       (Spec.base_collage.col_sig (Spec.base_collage.inst_collage I))).

  Lemma evw_eq_ok
      (Hsig : td_sig D1 = Spec.base_typeside.ts_sig
                            (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch I)))
      (Hatts : td_atts D1 = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch I))
      (Hfks : td_fks D1 = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch I))
      (Hjt : td_java_tys D1 = java_tys)
      (Hsk : td_sks D1 = [])
      (Hg : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_saturate_correct.col_theory
                        (Spec.base_collage.inst_collage I)) [] u = Some (inr en))
      (H6 : Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
              (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)) q)
      (H7 : forall js : list (Obj * Ty),
              (forall p, In p js ->
                 Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p
                 = true) ->
              Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_saturate_correct.col_theory
                   (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage I) js)) q) :
    forall lhs rhs s l r,
      has_sort obj_test D1 [] [] lhs s -> has_sort obj_test D1 [] [] rhs s ->
      ap lhs = inl l -> ap rhs = inl r -> q [] l r = Spec.base_decide.d_equal ->
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I [] l r.
  Proof.
    intros lhs rhs s l r Hl Hr El Er Hq.
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with. cbn [app].
    remember (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sorts [l; r])
      as J eqn:EJ.
    assert (HJacc : forall p, In p J ->
              Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true).
    { intros p Hp. rewrite EJ in Hp. apply filter_In in Hp. exact (proj2 Hp). }
    pose proof (Proofs.check_sort_to_sort_of.csso_tbl_inst java_tys Ty_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec I J)
      as (Tsym & Tatt & Tfk & _ & _ & Tobj).
    assert (Hg' : forall g en, maps_to (td_gens D1) g en ->
              exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some u
                /\ Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J))
                     [] u = Some (inr en)).
    { intros g en Hm. destruct (Hg g en Hm) as (u & Hu1 & Hu2). exists u.
      split; [exact Hu1|].
      pose proof (Proofs.declare_monotone.declare_monotone_th_with_sort_proof
                    V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test V_eq_dec
                    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
                    Obj_eq_dec En_eq_dec I [] [] [] [l; r] [] u (inr en)) as M.
      rewrite EJ. apply M; [|exact Hu2].
      intros p Hp. exfalso.
      unfold Spec.declare_monotone.dm_declared, Spec.pi_universal.pu_term_values in Hp.
      cbn in Hp. exact Hp. }
    assert (Hinc : forall t u, ap t = inl u -> has_sort obj_test D1 [] [] t s ->
              (forall p, In p (Spec.base_collage.term_objs u) ->
                 In p (flat_map Spec.base_collage.term_objs [l; r])) ->
              incl (Spec.base_collage.term_objs t) J).
    { intros t u Et Ht Hu p Hp. rewrite EJ. apply filter_In. split.
      - exact (Hu p (evw_objs_incl Gen1_eq_dec Sk1_eq_dec h t u Et p Hp)).
      - destruct (evw_objs_ok obj_test D1 t s Ht p Hp) as (Hs & c & Hc & Ho).
        unfold Spec.pi_universal.pu_obj_accepted.
        rewrite Hsig in Hs. rewrite Hjt in Hc. change (In (snd p) sorts) in Hs.
        rewrite (Proofs.pi_values_complete.pvc_mem_in Ty_eq_dec _ _ Hs).
        rewrite (Proofs.base_term_type.maps_to_lookup Ty_eq_dec _ _ _ Hc), Ho.
        reflexivity. }
    assert (Hsym : forall f dom cod,
              maps_to (Spec.base_sig.sig_syms (td_sig D1)) f (dom, cod) -> _)
      by (intros f dom cod Hm; rewrite Hsig in Hm; exact (Tsym f dom cod Hm)).
    assert (Hatt : forall a en ty, maps_to (td_atts D1) a (en, ty) -> _)
      by (intros a en ty Hm; rewrite Hatts in Hm; exact (Tatt a en ty Hm)).
    assert (Hfk : forall k en1 en2, maps_to (td_fks D1) k (en1, en2) -> _)
      by (intros k en1 en2 Hm; rewrite Hfks in Hm; exact (Tfk k en1 en2 Hm)).
    pose proof (evw_sort obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec D1 h
                  _ J Hsym Hatt Hfk Tobj Hsk Hg') as HS.
    pose proof (HS lhs s Hl (Hinc lhs l El Hl
                  (fun p Hp => in_or_app _ _ _ (or_introl Hp))) l El) as Sl.
    pose proof (HS rhs s Hr (Hinc rhs r Er Hr
                  (fun p Hp => in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hp)))))
                  r Er) as Sr.
    assert (Hqo : forall C, Spec.base_collage.kb_syms_of C
                    = Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage I J) ->
              Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                (Spec.base_saturate_correct.col_theory C) [] l r).
    { intros C EC. split; [intros x s' []|].
      exists (Proofs.check_sort_to_sort_of.csso_osw s).
      unfold Spec.base_decide_sound.sort_of. cbn. rewrite EC. split; assumption. }
    assert (HP : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
              (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I J))
              [] l r).
    { clear EJ. destruct J as [|j J'].
      - exact (proj1 (H6 [] l r (Hqo _ eq_refl)) Hq).
      - exact (proj1 (H7 (j :: J') HJacc [] l r (Hqo _ eq_refl)) Hq). }
    subst J. exact HP.
  Qed.

End Eq.

Section Where.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
          (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
          (done : list V).

  Local Abbreviation tr :=
    (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done).

  Lemma evw_where_all : forall eqs,
    E.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q r done eqs
    = E.ev_ok true ->
    (forall e, In e eqs -> exists l rr,
        tr (Spec.base_instance.ieq_lhs e) = E.ev_ok (Some l)
        /\ tr (Spec.base_instance.ieq_rhs e) = E.ev_ok (Some rr)) ->
    forall e l rr, In e eqs ->
      tr (Spec.base_instance.ieq_lhs e) = E.ev_ok (Some l) ->
      tr (Spec.base_instance.ieq_rhs e) = E.ev_ok (Some rr) ->
      q [] l rr = Spec.base_decide.d_equal.
  Proof.
    induction eqs as [|e0 eqs IH]; intros Hw Hall e l rr Hin El Er; [destruct Hin|].
    destruct (Hall e0 (or_introl eq_refl)) as (l0 & r0 & El0 & Er0).
    cbn [E.ev_where] in Hw. rewrite El0, Er0 in Hw. cbn in Hw.
    destruct (q [] l0 r0) eqn:Eq; [| discriminate Hw | discriminate Hw].
    destruct Hin as [<-|Hin].
    - rewrite El in El0. rewrite Er in Er0.
      injection El0 as <-. injection Er0 as <-. exact Eq.
    - exact (IH Hw (fun e' He' => Hall e' (or_intror He')) e l rr Hin El Er).
  Qed.

End Where.
