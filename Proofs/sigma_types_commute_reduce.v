(* Piece sigma-types-commute: reduction of br_commute to its attribute
   case. Induction on the observable t: variables, external values and
   function symbols are structural (trans_x, map_trans_term and
   unit_t_term all go argument by argument); foreign keys and
   generators never read ok; only t_att a p carries content. The sort
   hypothesis of br_commute is not needed for the structural cases. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_mapping
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_translate
  Spec.sigma_tables Spec.sigma_types_iff Spec.sigma_types_commute
  Proofs.base_term Proofs.sigma_types_iff_base Proofs.map_trans_respects_tables
  Proofs.sigma_types_commute_helpers Proofs.sigma_types_commute_glue
  Spec.base_term_type Spec.base_mapping_check
  Proofs.sigma_types_commute_shape Proofs.sigma_types_commute_trans.
Set Warnings "-register-all".

Section Reduce.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  Local Abbreviation rdS := (Spec.sigma_types_commute.rdS V_eq_dec Fk1_eq_dec Gen_eq_dec g TI).
  Local Abbreviation rdT := (Spec.sigma_types_commute.rdT V_eq_dec Fk2_eq_dec Gen_eq_dec g (Sk:=Sk) o).
  Local Abbreviation trS := (Spec.sigma_types_commute.trS V_eq_dec Fk1_eq_dec Att1_eq_dec M).
  Local Abbreviation sortS := (Spec.sigma_types_commute.sortS V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec M c).
  Local Abbreviation uterm := (Spec.sigma_types_commute.uterm V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec M TI o).

  (* The attribute case, the one piece with content. *)
  Definition att_case : Prop :=
    forall v a p u s,
      (exists s0, sortS v (t_att V Ty Sym Fk1 Att1 Empty_set Empty_set Obj a p) = Some s0) ->
      trS (t_att V Ty Sym Fk1 Att1 Empty_set Empty_set Obj a p) = tr_ok u ->
      rdS v (t_att V Ty Sym Fk1 Att1 Empty_set Empty_set Obj a p) = ta_ok s ->
      exists w, uterm s = ut_ok w /\ rdT v u = ta_ok w.


  Local Abbreviation rd1 v t := (subst1 V_eq_dec v (t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g)
                         (col_sch_lift (Gen := Gen) (Sk := Sk) t)).
  Local Abbreviation rd2 v u := (subst1 V_eq_dec v (t_gen V Ty Sym Fk2 Att2 Gen Sk Obj g)
                         (col_sch_lift (Gen := Gen) (Sk := Sk) u)).

  Lemma sortS_sym_args : forall v f args s0,
      sortS v (t_sym V Ty Sym Fk1 Att1 Empty_set Empty_set Obj f args) = Some s0 ->
      Forall (fun a => exists s1, sortS v a = Some s1) args.
  Proof.
    intros v f args s0 H.
    unfold Spec.sigma_types_commute.sortS, obs_sort, vals_sort, Spec.base_decide_sound.sort_of in H |- *.
    apply ksort_sym_inv in H. destruct H as [ss [_ HF]].
    clear s0. generalize (term_objs (t_sym V Ty Sym Fk1 Att1 Empty_set Empty_set Obj f args)).
    intros l. induction HF as [|a s1 al sl Ha HF IH]; constructor.
    - exists s1. refine (ks_wv_restrict _ _ _ _ _ _ Ha _).
      intros q Hq. right. exact Hq.
    - exact IH.
  Qed.

  Lemma reduce_main : att_case -> forall v t u s,
      (exists s0, sortS v t = Some s0) ->
      trS t = tr_ok u -> rdS v t = ta_ok s ->
      exists w, uterm s = ut_ok w /\ rdT v u = ta_ok w.
  Proof.
    intros Hatt v t.
    apply (term_induction_proof V Ty Sym Fk1 Att1 Empty_set Empty_set Obj
      (fun t => forall u s, (exists s0, sortS v t = Some s0) -> trS t = tr_ok u -> rdS v t = ta_ok s ->
         exists w, uterm s = ut_ok w /\ rdT v u = ta_ok w)).
    - intros x u s _ Ht Hr. unfold trS, Spec.sigma_types_commute.trS in Ht.
      cbn in Ht. injection Ht as <-.
      unfold rdS, Spec.sigma_types_commute.rdS in Hr.
      unfold rdT, Spec.sigma_types_commute.rdT. cbn in Hr |- *.
      destruct (V_eq_dec x v) as [_|_]; cbn in Hr |- *; [discriminate|].
      injection Hr as <-. eexists. split; reflexivity.
    - intros f args IH u s [s0 Hso] Ht Hr.
      pose proof (sortS_sym_args v f args s0 Hso) as Hsa. clear Hso.
      unfold trS, Spec.sigma_types_commute.trS in Ht. rewrite map_trans_sym in Ht.
      destruct (mtrs V_eq_dec Fk1_eq_dec Att1_eq_dec M args) as [rs|e] eqn:Em;
        [|discriminate]. injection Ht as <-.
      unfold rdS, Spec.sigma_types_commute.rdS in Hr. cbn [col_sch_lift subst1] in Hr.
      rewrite trans_x_sym in Hr.
      destruct (trans_xs Fk1_eq_dec Gen_eq_dec TI
                 (map (subst1 V_eq_dec v (t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g))
                    (map col_sch_lift args))) as [ss|e] eqn:Ex; [|discriminate].
      injection Hr as <-.
      assert (L : exists ws,
        uterms V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec M TI
          (sgt_out_tables o) ss = ut_ok ws /\
        trans_xs Fk2_eq_dec Gen_eq_dec (sgt_out_tables o)
          (map (subst1 V_eq_dec v (t_gen V Ty Sym Fk2 Att2 Gen Sk Obj g))
             (map col_sch_lift rs)) = ta_ok ws).
      { clear f. revert Hsa rs ss Em Ex. induction IH as [|a l Ha Hl IHl];
          intros Hsa rs ss Em Ex.
        - cbn in Em. injection Em as <-. cbn in Ex. injection Ex as <-.
          exists []. split; reflexivity.
        - inversion Hsa as [|a' l' Hsa1 Hsa2]; subst.
          cbn [mtrs] in Em.
          destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a) as [r|e] eqn:Ea;
            [|discriminate].
          destruct (mtrs V_eq_dec Fk1_eq_dec Att1_eq_dec M l) as [rs'|e] eqn:El;
            [|discriminate]. injection Em as <-.
          cbn [map trans_xs] in Ex.
          destruct (trans_x Fk1_eq_dec Gen_eq_dec TI (rd1 v a)) as [s1|e] eqn:Es1;
            [|discriminate].
          destruct (trans_xs Fk1_eq_dec Gen_eq_dec TI
                 (map (subst1 V_eq_dec v (t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g))
                    (map col_sch_lift l))) as [ss'|e] eqn:Es2; [|discriminate].
          injection Ex as <-.
          destruct (Ha r s1 Hsa1 Ea Es1) as [w1 [Hu1 Hr1]].
          destruct (IHl Hsa2 rs' ss' eq_refl eq_refl) as [ws [Hu2 Hr2]].
          exists (w1 :: ws). cbn [uterms map trans_xs].
          change (Spec.sigma_types_commute.uterm V_eq_dec Fk1_eq_dec Att1_eq_dec
                    Fk2_eq_dec Gen_eq_dec M TI o s1 = ut_ok w1) in Hu1.
          unfold Spec.sigma_types_commute.uterm in Hu1. rewrite Hu1, Hu2.
          unfold Spec.sigma_types_commute.rdT in Hr1. rewrite Hr1, Hr2.
          split; reflexivity. }
      destruct L as [ws [Hu Hx]]. exists (t_sym _ _ _ _ _ _ _ _ f ws). split.
      + unfold Spec.sigma_types_commute.uterm. rewrite unit_t_sym, Hu. reflexivity.
      + unfold Spec.sigma_types_commute.rdT. cbn [col_sch_lift subst1].
        rewrite trans_x_sym, Hx. reflexivity.
    - intros a p _ u s Hso Ht Hr. exact (Hatt v a p u s Hso Ht Hr).
    - intros k p _ u s _ Ht Hr.
      unfold rdS, Spec.sigma_types_commute.rdS in Hr. cbn in Hr. discriminate.
    - intros e. destruct e.
    - intros e. destruct e.
    - intros ob ty u s _ Ht Hr. unfold trS, Spec.sigma_types_commute.trS in Ht.
      cbn in Ht. injection Ht as <-.
      unfold rdS, Spec.sigma_types_commute.rdS in Hr. cbn in Hr. injection Hr as <-.
      eexists. split; reflexivity.
  Qed.
  (* The attribute case from two facts.
     shape: an attribute image term has the image variable as its only
       variable, and is type-shaped (no bare variable, foreign key or
       generator at a type position);
     row: when a(p) is sorted on (v: c), p reads as a row x of TI, and
       p translates to r, then x has a representative r0 translating to
       F0, F0 and r (g for v) have the same row in Sigma_M y(c), and the
       image of a at F0 reads in Sigma_M y(c). *)
  Definition att_shape : Prop :=
    forall a img, map_att_img Att1_eq_dec M a = Some img ->
      only_var (ai_var img) (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img))
      /\ tyshape (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img)).

  Definition att_row : Prop :=
    forall v a p img r x,
      (exists s0, sortS v (t_att V Ty Sym Fk1 Att1 Empty_set Empty_set Obj a p) = Some s0) ->
      map_att_img Att1_eq_dec M a = Some img ->
      trS p = tr_ok r ->
      talg_nf Fk1_eq_dec Gen_eq_dec TI (rd1 v p) = Some x ->
      exists r0 F0, sat_repr TI x = Some r0 /\
        map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r0 = tr_ok F0 /\
        talg_nf Fk2_eq_dec Gen_eq_dec (sgt_out_tables o) F0
          = talg_nf Fk2_eq_dec Gen_eq_dec (sgt_out_tables o) (rd2 v r) /\
        exists w, trans_x Fk2_eq_dec Gen_eq_dec (sgt_out_tables o)
          (subst1 V_eq_dec (ai_var img) F0
             (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img))) = ta_ok w.

  Lemma att_case_of : att_shape -> att_row -> att_case.
  Proof.
    intros Hsh Hrow v a p u s Hso Ht Hr.
    unfold Spec.sigma_types_commute.trS in Ht. cbn [map_trans_term] in Ht.
    destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M p) as [r|e] eqn:Ep;
      [|discriminate].
    destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Ei; [|discriminate].
    injection Ht as <-.
    unfold Spec.sigma_types_commute.rdS in Hr. cbn [col_sch_lift subst1 trans_x] in Hr.
    destruct (talg_nf Fk1_eq_dec Gen_eq_dec TI (rd1 v p)) as [x|] eqn:Ex;
      [|discriminate]. injection Hr as <-.
    destruct (Hrow v a p img r x Hso Ei Ep Ex)
      as [r0 [F0 [Hrep [HF0 [Hnf [w Hw]]]]]].
    destruct (Hsh a img Ei) as [Hov Hts].
    exists w. split.
    - unfold Spec.sigma_types_commute.uterm. cbn [unit_t_term unit_t_gen].
      rewrite Hrep. cbn [map_trans_term]. rewrite HF0, Ei.
      rewrite term_subst1_subst1, Hw. reflexivity.
    - unfold Spec.sigma_types_commute.rdT.
      rewrite col_sch_lift_subst, col_sch_lift_sch_term_lift.
      rewrite subst1_term_subst1 by exact Hov.
      rewrite term_subst1_subst1.
      exact (trans_x_subst_ok V_eq_dec Fk2_eq_dec Gen_eq_dec (sgt_out_tables o)
               (ai_var img) F0 _ Hnf _ Hov Hts w Hw).
  Qed.

  (* br_commute from the two facts. *)
  Lemma br_commute_of : att_shape -> att_row ->
    br_commute V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.
  Proof.
    intros Hsh Hrow v tau t u s Hs Ht Hr.
    exact (reduce_main (att_case_of Hsh Hrow) v t u s (ex_intro _ _ Hs) Ht Hr).
  Qed.
  (* What is left: the semantic content of the attribute case, with the
     syntactic part (translation commutes with reading) taken out.
     When a(p) is sorted on (v: c), p (g for v) has the row x in TI and
     translates to q, then x has a representative r0 translating to
     some F0 with the same row as q in Sigma_M y(c), and the image of a
     at F0 reads in Sigma_M y(c). *)
  Definition row_fact : Prop :=
    forall v a p x,
      (exists s0, sortS v (t_att V Ty Sym Fk1 Att1 Empty_set Empty_set Obj a p) = Some s0) ->
      talg_nf Fk1_eq_dec Gen_eq_dec TI (rd1 v p) = Some x ->
      forall q, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (rd1 v p) = tr_ok q ->
      exists r0 F0, sat_repr TI x = Some r0 /\
        map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r0 = tr_ok F0 /\
        talg_nf Fk2_eq_dec Gen_eq_dec (sgt_out_tables o) F0
          = talg_nf Fk2_eq_dec Gen_eq_dec (sgt_out_tables o) q /\
        forall img, map_att_img Att1_eq_dec M a = Some img ->
          exists w, trans_x Fk2_eq_dec Gen_eq_dec (sgt_out_tables o)
            (subst1 V_eq_dec (ai_var img) F0
               (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img))) = ta_ok w.

  Lemma att_row_of : att_shape -> row_fact -> att_row.
  Proof.
    intros Hsh Hrf v a p img r x Hso Ei Ep Ex.
    pose proof (trans_phi V_eq_dec Fk1_eq_dec Att1_eq_dec M v g
                  (fun a0 i0 H0 => proj1 (Hsh a0 i0 H0)) p r Ep) as Hq.
    destruct (Hrf v a p x Hso Ex _ Hq) as [r0 [F0 [H1 [H2 [H3 H4]]]]].
    exists r0, F0. split; [exact H1|]. split; [exact H2|]. split; [exact H3|].
    exact (H4 img Ei).
  Qed.

  (* br_commute from map_wf and row_fact. *)
  Lemma br_commute_of_row_fact {Cls : Type} (java_tys : list (Ty * Cls))
        (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V) :
    map_wf java_tys obj_test fk_var M -> row_fact ->
    br_commute V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.
  Proof.
    intros Hwf Hrf.
    pose proof (att_shape_of_wf (Gen := Gen) (Sk := Sk) Att1_eq_dec java_tys obj_test fk_var M Hwf)
      as Hsh.
    exact (br_commute_of Hsh (att_row_of Hsh Hrf)).
  Qed.
End Reduce.
