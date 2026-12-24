(* Helper for ecl_s_where_q: the WHERE
   equations of the composite block are well sorted over its frozen
   declarations D. w1 (renamed Q1 equations) by renaming; w2 (Q2
   equations carried over by qc_trans) by following each path of Q2
   through Q1's foreign-key transforms. Nothing here is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_transform Spec.rel_query Spec.eval_query_check
  Spec.eval_query_comp.
From CqlCoq Require Proofs.base_term_type Proofs.sort_with_check_agree
  Proofs.eval_query_comp_core Proofs.base_mapping_check.
From CqlCoq Require Import Proofs.eval_comp_law_s_where_q_terms
  Proofs.eval_comp_law_s_where_q_iso.
Set Warnings "-register-all".

Lemma ecl_s_where_q_dedup_id {V X : Type}
    (V_eq_dec : forall x z : V, {x = z} + {x <> z}) (l : list (V * X)) :
  forall seen, NoDup (map fst l) -> (forall x, In x (map fst l) -> ~ In x seen) ->
  Spec.eval_query_comp.qc_dedup V_eq_dec seen l = l.
Proof.
  induction l as [|[x s] l IH]; intros seen Hnd Hs; cbn; [reflexivity|].
  inversion Hnd as [|? ? Hx Hnd']; subst.
  destruct (Spec.base_term_type.mem_dec V_eq_dec x seen) eqn:Em.
  - exfalso. apply (Hs x (or_introl eq_refl)).
    clear -Em. induction seen as [|a seen IHs]; cbn in Em; [discriminate|].
    destruct (V_eq_dec x a) as [->|_]; [left; reflexivity|right; auto].
  - f_equal. apply IH; [exact Hnd'|].
    intros z Hz [<-|Hz']; [exact (Hx Hz)|]. exact (Hs z (or_intror Hz) Hz').
Qed.

Section W.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}.
  Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
          (nm : nat -> V) (y : V)
          (ent1_cmp : V * En1 -> V * En1 -> comparison)
          (ent2_cmp : V * En2 -> V * En2 -> comparison)
          (entT_cmp : V * Ty -> V * Ty -> comparison)
          (hs_order : list V -> list V)
          (V_eq_dec    : forall x z : V,    {x = z} + {x <> z})
          (Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z})
          (Sym_eq_dec  : forall x z : Sym,  {x = z} + {x <> z})
          (En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z})
          (Fk2_eq_dec  : forall x z : Fk2,  {x = z} + {x <> z})
          (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
          (En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}).
  Context (Q1 : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
          (Q2 : Spec.rel_query.query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
          (e : En3) (b2 : Spec.rel_query.q_block V Ty En2 Sym Fk2 Att2 Obj)
          (ps : list ((V * V) * (En1 + Ty)))
          (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls).

  Local Abbreviation Dfz b :=
    (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls java_tys
       (Spec.rel_query.q_src Q1) b).
  Local Abbreviation ISO := (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps).

  Hypothesis Hsrc : Spec.rel_query.q_src Q2 = Spec.rel_query.q_dst Q1.
  Hypothesis Hinj : forall i j, nm i = nm j -> i = j.
  Hypothesis Hns1 : forall ty, ~ In ty (Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q1)))).
  Hypothesis Hns2 : forall ty, ~ In ty (Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.rel_query.q_dst Q1)))).
  Hypothesis Hsks1 : forall e' b, Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b ->
    Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b) = [].
  Hypothesis Hnd1 : forall e' b, Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b ->
    NoDup (map fst (Spec.rel_query.qb_from b)).
  Hypothesis Hgen1 : forall e' b, Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b ->
    forall x en, In (x, en) (Spec.rel_query.qb_gens_of (Spec.rel_query.qb_from b)) ->
    In en (Spec.base_schema.sch_ens (Spec.rel_query.q_src Q1)).
  Hypothesis HfkT : forall k e1 e2 Tk,
    assoc_lookup Fk2_eq_dec k
      (Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q1)) = Some (e1, e2) ->
    Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k = inl Tk ->
    exists b_e1 b_e2,
      Spec.rel_query.q_block_of En2_eq_dec Q1 e1 = Some b_e1
      /\ Spec.rel_query.q_block_of En2_eq_dec Q1 e2 = Some b_e2
      /\ (forall w s, has_sort obj_test (Dfz b_e2) [] [] w s -> forall w',
            Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk w = inl w' ->
            has_sort obj_test (Dfz b_e1) [] [] w' s).
  Hypothesis Hb2 : Spec.rel_query.q_block_of En3_eq_dec Q2 e = Some b2.
  Hypothesis Hnd2 : NoDup (map fst (Spec.rel_query.qb_from b2)).
  Hypothesis Hsk2 : Spec.rel_query.qb_sks_of (Spec.rel_query.qb_from b2) = [].
  Hypothesis Hps : Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
                     En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
                     En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps.
  Hypothesis HDg : forall w en,
    maps_to (Spec.rel_query.qb_gens_of (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps))
      w en -> maps_to (td_gens D) w en.
  Hypothesis HDf : td_fks D = Spec.base_schema.sch_fks (Spec.rel_query.q_src Q1).
  Hypothesis HDe : td_ens D = Spec.base_schema.sch_ens (Spec.rel_query.q_src Q1).

  (* Renaming a term of the frozen block of e' with the fresh names of
     the Q2 variable v: e'. *)
  Lemma ecl_s_where_q_ren v e' b1 do_sk
      (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls) :
    In (v, inl e') (Spec.rel_query.qb_from b2) ->
    Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b1 ->
    (forall u w, f u = inl w ->
       Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u = Some w) ->
    forall t s, has_sort obj_test (Dfz b1) [] [] t s -> forall t',
      Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
        do_sk f t = inl t' ->
      has_sort obj_test D [] [] t' s.
  Proof.
    intros Hv Hb1 Hf.
    apply ecl_s_where_q_rename.
    - exact Hns1.
    - cbn. symmetry. exact HDf.
    - cbn. symmetry. exact HDe.
    - intros g en w Hm Hw. apply HDg.
      apply (ecl_s_where_q_iso_maps nm y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
               En2_eq_dec En3_eq_dec Q1 Q2 e b2 ps Hb2 Hps Hnd2 Hsk2 Hinj v e' b1 g en w).
      + apply ecl_s_where_q_gens_in. exact Hv.
      + exact Hb1.
      + exact (Hnd1 _ _ Hb1).
      + exact (Hsks1 _ _ Hb1).
      + exact (Proofs.base_term_type.maps_to_in _ _ _ Hm).
      + exact (Hf _ _ Hw).
  Qed.

  (* The equations w1: Q1's WHERE equations renamed. *)
  Hypothesis Hsort1 : forall e' b1, Spec.rel_query.q_block_of En2_eq_dec Q1 e' = Some b1 ->
    forall w, In w (Spec.rel_query.qb_where b1) -> exists s,
      has_sort obj_test (Dfz b1) [] [] (Spec.base_instance.ieq_lhs w) s
      /\ has_sort obj_test (Dfz b1) [] [] (Spec.base_instance.ieq_rhs w) s.

  Lemma ecl_s_where_q_w1 w1 :
    Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      ent2_cmp V_eq_dec En2_eq_dec Q1 e ISO b2 = inl w1 ->
    forall q, In q w1 -> exists s,
      has_sort obj_test D [] [] (Spec.base_instance.ieq_lhs q) s
      /\ has_sort obj_test D [] [] (Spec.base_instance.ieq_rhs q) s.
  Proof.
    intros H q Hq.
    unfold Spec.eval_query_comp.qc_q1_eqs in H.
    destruct (Spec.eval_query_comp.qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
                En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec Q1 b2)
      as [gbs|er] eqn:Egb; [|discriminate H].
    match type of H with
    | match ?m with _ => _ end = _ => destruct m as [ls|er] eqn:Els; [|discriminate H]
    end.
    injection H as <-.
    apply in_concat in Hq as (L & HL & Hq).
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Els _ HL) as (pb & Hpb & EL).
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ EL _ Hq) as (q0 & Hq0 & Eq).
    unfold Spec.eval_query_comp.qc_gen_blocks in Egb.
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Egb _ Hpb)
      as ([v e'] & Hp & Ef).
    cbv beta in Ef. unfold Spec.eval_query_comp.qc_q1_block in Ef.
    destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 (snd (v, e'))) as [b1|]
      eqn:Eb; [|discriminate Ef].
    injection Ef as <-. cbn [fst snd] in Eb, Hq0, Eq.
    pose proof (ecl_s_where_q_sorted_gen V_eq_dec _ _ _ Hp) as Hv. cbn [fst snd] in Hv.
    destruct (Hsort1 _ _ Eb q0 Hq0) as (s & Hl & Hr).
    unfold Spec.eval_query_comp.qc_rename_eq in Eq.
    match type of Eq with
    | match ?m with _ => _ end = _ => destruct m as [l'|er] eqn:El; [|discriminate Eq]
    end.
    match type of Eq with
    | match ?m with _ => _ end = _ => destruct m as [r'|er] eqn:Er; [|discriminate Eq]
    end.
    injection Eq as <-. exists s. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
    split.
    - eapply (ecl_s_where_q_ren v e' b1 true _ Hv Eb); [|exact Hl|exact El].
      intros u w Hw. cbv beta in Hw.
      destruct (Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u);
        [injection Hw as ->; reflexivity|discriminate Hw].
    - eapply (ecl_s_where_q_ren v e' b1 true _ Hv Eb); [|exact Hr|exact Er].
      intros u w Hw. cbv beta in Hw.
      destruct (Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO v u);
        [injection Hw as ->; reflexivity|discriminate Hw].
  Qed.

  (* Paths of Q2 through Q1's foreign-key transforms. *)
  Lemma ecl_s_where_q_path (D2 : term_decls Ty En2 Sym Fk2 Att2 V V Cls) :
    td_fks D2 = Spec.base_schema.sch_fks (Spec.rel_query.q_dst Q1) ->
    (forall g en, maps_to (td_gens D2) g en -> In (g, inl en) (Spec.rel_query.qb_from b2)) ->
    forall t enn, has_sort obj_test D2 [] [] t (s_en enn) -> forall ks ts,
    Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj t = Some ks ->
    Spec.eval_query_comp.qc_compose V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      En2_eq_dec Fk2_eq_dec Q1 ks enn = inl ts ->
    Spec.eval_query_comp.qc_src_en V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      Fk2_eq_dec Q1 ks enn = inl enn
    /\ exists g eg bg,
      Spec.eval_query_comp.qc_gens2 V Ty Sym Fk2 Att2 Obj t = [g]
      /\ In (g, inl eg) (Spec.rel_query.qb_from b2)
      /\ Spec.rel_query.q_block_of En2_eq_dec Q1 eg = Some bg
      /\ forall bn, Spec.rel_query.q_block_of En2_eq_dec Q1 enn = Some bn ->
         forall w s, has_sort obj_test (Dfz bn) [] [] w s -> forall z,
         Spec.eval_query_comp.qc_apply V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
           Obj Cls V_eq_dec ts w = inl z ->
         has_sort obj_test (Dfz bg) [] [] z s.
  Proof.
    intros HDf2 HDg2 t.
    induction t as [x|f args|a t IH|k t IH|g|sk|o ty]; intros enn Hs ks ts Hp Hc;
      cbn in Hp; try discriminate Hp.
    - inversion Hs; subst.
      exfalso. exact (Proofs.sort_with_check_agree.swc_maps_nil _ _ H1).
    - destruct (Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj t) as [l|] eqn:El;
        [|discriminate Hp].
      injection Hp as <-.
      inversion Hs; subst.
      match goal with H : maps_to (td_fks D2) k _ |- _ => rename H into Hk end.
      match goal with H : has_sort _ _ _ _ t _ |- _ => rename H into Ha end.
      rewrite HDf2 in Hk.
      pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hk) as Hlk.
      cbn in Hc. rewrite Hlk in Hc.
      destruct (Spec.eval_query_comp.qc_compose V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
                  Fk3 Att3 Obj Cls En2_eq_dec Fk2_eq_dec Q1 l en1) as [ts'|er] eqn:Ec;
        [|discriminate Hc].
      destruct (Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q1 k) as [Tk|m]
        eqn:ET; [|discriminate Hc].
      injection Hc as <-.
      destruct (IH en1 Ha l ts' eq_refl Ec) as (_ & g & eg & bg & Hg & Hin & Hbg & Hap).
      split.
      + cbn. rewrite Hlk. reflexivity.
      + exists g, eg, bg. split; [exact Hg|]. split; [exact Hin|]. split; [exact Hbg|].
        intros bn Hbn w s Hw z Hz.
        destruct (HfkT k en1 enn Tk Hlk ET) as (b_e1 & b_e2 & Hb1 & Hb2' & Hstep).
        rewrite Hbn in Hb2'. injection Hb2' as <-.
        cbn in Hz.
        destruct (Spec.base_transform.tf_apply V_eq_dec V_eq_dec Tk w) as [w'|m] eqn:Ew;
          [|discriminate Hz].
        exact (Hap b_e1 Hb1 w' s (Hstep w s Hw w' Ew) z Hz).
    - injection Hp as <-.
      inversion Hs; subst.
      match goal with H : maps_to (td_gens D2) g _ |- _ => rename H into Hg end.
      cbn in Hc.
      destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 enn) as [bg|] eqn:Ebg;
        [|discriminate Hc].
      injection Hc as <-.
      split; [reflexivity|].
      exists g, enn, bg. split; [reflexivity|]. split; [exact (HDg2 _ _ Hg)|].
      split; [exact Ebg|].
      intros bn Hbn w s Hw z Hz. injection Hbn as <-. cbn in Hz. injection Hz as <-.
      exact Hw.
  Qed.

  Lemma ecl_s_where_q_q2_has_sort t s :
    Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 b2 t
      = type_ok s ->
    has_sort obj_test
      (Build_term_decls
         (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.rel_query.q_src Q2)))
         java_tys
         (Spec.base_schema.sch_ens (Spec.rel_query.q_src Q2))
         (Spec.base_schema.sch_atts (Spec.rel_query.q_src Q2))
         (Spec.base_schema.sch_fks (Spec.rel_query.q_src Q2))
         (Spec.rel_query.qb_gens_of
            (Spec.eval_query_comp.qc_dedup V_eq_dec [] (Spec.rel_query.qb_from b2)))
         (Spec.rel_query.qb_sks_of
            (Spec.eval_query_comp.qc_dedup V_eq_dec [] (Spec.rel_query.qb_from b2))))
      [] [] t s.
  Proof.
    intro H. unfold Spec.eval_query_comp.qc_q2_type in H.
    exact (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
                    obj_test _ [] [] V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                    Att2_eq_dec V_eq_dec V_eq_dec t s) H).
  Qed.

  Lemma ecl_s_where_q_trans t enn bn u en_u x :
    Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 b2 t
      = type_ok (s_en enn) ->
    Spec.rel_query.q_block_of En2_eq_dec Q1 enn = Some bn ->
    In (u, inl en_u) (Spec.rel_query.qb_from bn) ->
    Spec.eval_query_comp.qc_trans V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Q1 Q2 e ISO u t = inl x ->
    has_sort obj_test D [] [] x (s_en en_u).
  Proof.
    intros Hty Hbn Hu Hx.
    pose proof (ecl_s_where_q_q2_has_sort _ _ Hty) as Hs.
    unfold Spec.eval_query_comp.qc_trans in Hx.
    destruct (Spec.eval_query_comp.qc_path V Ty Sym Fk2 Att2 Obj t) as [ks|] eqn:Ep;
      [|discriminate Hx].
    unfold Spec.eval_query_comp.qc_q2_block in Hx. rewrite Hb2 in Hx.
    rewrite Hty in Hx.
    destruct (Spec.eval_query_comp.qc_compose V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
                Att3 Obj Cls En2_eq_dec Fk2_eq_dec Q1 ks enn) as [ts|er] eqn:Ec;
      [|discriminate Hx].
    pose proof (fun H1 H2 => ecl_s_where_q_path _ H1 H2 t enn Hs ks ts Ep Ec) as HP.
    destruct (HP ltac:(cbn; rewrite Hsrc; reflexivity)
                ltac:(intros g en Hg; cbn in Hg;
                      apply (ecl_s_where_q_dedup_in V_eq_dec _ []);
                      apply ecl_s_where_q_gens_in;
                      exact (Proofs.base_term_type.maps_to_in _ _ _ Hg))) as (Hsrc_en & g & eg & bg & Hg & Hgin & Hbg & Hap).
    rewrite Hsrc_en in Hx.
    unfold Spec.eval_query_comp.qc_q1_block in Hx. rewrite Hbn in Hx.
    assert (Hmu : maps_to (Spec.rel_query.qb_from bn) u (inl en_u))
      by exact (ecl_s_where_q_nodup_maps _ _ _ (Hnd1 _ _ Hbn) Hu).
    rewrite (Proofs.base_term_type.maps_to_lookup V_eq_dec _ _ _ Hmu) in Hx.
    destruct (Spec.eval_query_comp.qc_apply V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
                Att3 Obj Cls V_eq_dec ts (t_gen V Ty Sym Fk1 Att1 V V Obj u)) as [z|er] eqn:Ez; [|discriminate Hx].
    assert (Hu' : has_sort obj_test (Dfz bn) [] [] (t_gen V Ty Sym Fk1 Att1 V V Obj u) (s_en en_u)).
    { apply hs_gen.
      - cbn. apply ecl_s_where_q_nodup_maps.
        + apply ecl_s_where_q_nodup_gens. exact (Hnd1 _ _ Hbn).
        + apply ecl_s_where_q_gens_in. exact Hu.
      - cbn. apply (Hgen1 _ _ Hbn u). apply ecl_s_where_q_gens_in. exact Hu. }
    pose proof (Hap bn Hbn _ _ Hu' z Ez) as Hz.
    assert (Hget : Spec.eval_query_comp.qc_get0 V Ty Sym Fk2 Att2 Obj V_eq_dec t = Some g)
      by (unfold Spec.eval_query_comp.qc_get0; rewrite Hg; reflexivity).
    rewrite Hget in Hx.
    eapply (ecl_s_where_q_ren g eg bg false _ Hgin Hbg); [|exact Hz|exact Hx].
    intros u' w Hw. cbv beta in Hw.
    destruct (Spec.eval_query_comp.qc_iso_fwd V V_eq_dec ISO g u');
      [injection Hw as ->; reflexivity|discriminate Hw].
  Qed.

  (* The equations w2: Q2's WHERE equations carried over. *)
  Hypothesis Hsort2 : forall w, In w (Spec.rel_query.qb_where b2) -> exists s,
    Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 b2
      (Spec.base_instance.ieq_lhs w) = type_ok s
    /\ Spec.eval_query_comp.qc_q2_type V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys
      obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Q2 b2
      (Spec.base_instance.ieq_rhs w) = type_ok s.

  Lemma ecl_s_where_q_q2eq q l :
    In q (Spec.rel_query.qb_where b2) ->
    Spec.eval_query_comp.qc_q2_eq V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Q1 Q2 e b2 ISO q = inl l ->
    forall q', In q' l -> exists s,
      has_sort obj_test D [] [] (Spec.base_instance.ieq_lhs q') s
      /\ has_sort obj_test D [] [] (Spec.base_instance.ieq_rhs q') s.
  Proof.
    intros Hq H q' Hq'.
    destruct (Hsort2 q Hq) as (s & Hl & Hr).
    unfold Spec.eval_query_comp.qc_q2_eq in H. cbv zeta in H. rewrite Hl in H.
    destruct s as [ty|enn].
    - exfalso. pose proof (ecl_s_where_q_q2_has_sort _ _ Hl) as Hs.
      apply Proofs.base_mapping_check.has_sort_declared in Hs. cbn in Hs.
      rewrite Hsrc in Hs. exact (Hns2 _ Hs).
    - unfold Spec.eval_query_comp.qc_q1_block in H.
      destruct (Spec.rel_query.q_block_of En2_eq_dec Q1 enn) as [b1|] eqn:Eb;
        [|discriminate H].
      destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ H _ Hq') as (u & Hu & Eu).
      cbv beta in Eu.
      match type of Eu with
      | match ?m with _ => _ end = _ => destruct m as [xl|er] eqn:Exl; [|discriminate Eu]
      end.
      match type of Eu with
      | match ?m with _ => _ end = _ => destruct m as [xr|er] eqn:Exr; [|discriminate Eu]
      end.
      injection Eu as <-.
      assert (Hin : exists en_u, In (u, inl en_u) (Spec.rel_query.qb_from b1)).
      { apply in_app_or in Hu as [Hu|Hu].
        - apply in_map_iff in Hu as ([u' en_u] & Eu' & Hp). cbn in Eu'. subst u'.
          exists en_u. apply ecl_s_where_q_gens_in in Hp.
          exact (ecl_s_where_q_dedup_in V_eq_dec _ _ _ Hp).
        - exfalso. apply in_map_iff in Hu as ([u' ty] & _ & Hp).
          apply ecl_s_where_q_sks_in in Hp.
          apply (ecl_s_where_q_dedup_in V_eq_dec) in Hp.
          apply ecl_s_where_q_sks_in in Hp. rewrite (Hsks1 _ _ Eb) in Hp. exact Hp. }
      destruct Hin as (en_u & Hin).
      exists (s_en en_u). cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
      split.
      + exact (ecl_s_where_q_trans _ _ _ _ _ _ Hl Eb Hin Exl).
      + exact (ecl_s_where_q_trans _ _ _ _ _ _ Hr Eb Hin Exr).
  Qed.

  Lemma ecl_s_where_q_w2 w2 :
    Spec.eval_query_comp.qc_q2_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls
      java_tys obj_test y hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Q1 Q2 e ISO b2 = inl w2 ->
    forall q, In q w2 -> exists s,
      has_sort obj_test D [] [] (Spec.base_instance.ieq_lhs q) s
      /\ has_sort obj_test D [] [] (Spec.base_instance.ieq_rhs q) s.
  Proof.
    intros H q Hq. unfold Spec.eval_query_comp.qc_q2_eqs in H.
    match type of H with
    | match ?m with _ => _ end = _ => destruct m as [ls|er] eqn:Els; [|discriminate H]
    end.
    injection H as <-.
    apply in_concat in Hq as (L & HL & Hq).
    destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Els _ HL) as (q0 & Hq0 & E0).
    exact (ecl_s_where_q_q2eq q0 L Hq0 E0 q Hq).
  Qed.

End W.
