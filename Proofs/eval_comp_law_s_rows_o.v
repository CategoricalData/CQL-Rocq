(* Step ecl_s_rows_o of eval-comp-law.
   The rows of the composite run Q at each entity e are the full tuples of
   the composite block of e whose WHERE holds under provability: the block
   step (ecl_s_block) on the composite block, with the WHERE typing step
   (ecl_s_where_q) turning "question_ok" into the pair of answers_right. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop.
From CqlCoq Require Proofs.eval_query_comp_decl Proofs.eval_query_comp_core.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

(* A first-match lookup returns the value of an entry whose key occurs
   only with that value. *)
Lemma ro_kl_det {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  In (k, v) l -> (forall k' v', In (k', v') l -> k' = k -> v' = v) ->
  Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros Hin Huniq; [destruct Hin|].
  cbn [Spec.base_saturate.key_lookup].
  destruct (dec k k') as [Hk|Hk].
  - subst k'. cbn. rewrite (Huniq k v' (or_introl eq_refl) eq_refl).
    reflexivity.
  - cbn. destruct Hin as [Heq|Hin].
    + injection Heq as Heq1 _. exfalso. apply Hk. symmetry. exact Heq1.
    + apply IH; [exact Hin|].
      intros k'' v'' Hi Hk''. exact (Huniq k'' v'' (or_intror Hi) Hk'').
Qed.

(* A map of an injective function keeps NoDup. *)
Lemma ro_nodup_map_inj {A B : Type} (f : A -> B) (l : list A) :
  (forall x y, f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intro Hf. induction l as [|a l IH]; intro H; [constructor|].
  apply NoDup_cons_iff in H as [Hn Hnd]. cbn. constructor.
  - intro Hin. apply in_map_iff in Hin as [x [Hx Hxl]].
    apply Hf in Hx. subst x. apply Hn. exact Hxl.
  - apply IH. exact Hnd.
Qed.

Lemma ro_fst_combine {A B : Type} (l1 : list A) (l2 : list B) :
  length l1 = length l2 -> map fst (combine l1 l2) = l1.
Proof.
  revert l2. induction l1 as [|a l1 IH]; intros [|b l2] H;
    cbn in *; try discriminate; [reflexivity|].
  f_equal. apply IH. injection H as H. exact H.
Qed.

(* The entry of an entity in a finished ev_ens was run for that entity. *)
Lemma ro_ens_fst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (a : En2)
    (p : En2 * (list V * list (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj))) :
  (fun e0 => E.ev_bind (E.ev_of_option (q_block_of En2_eq_dec Q e0)
                          (E.es_no_block e0))
               (fun b => E.ev_bind
                  (E.ev_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                     V_eq_dec En1_eq_dec T q e0 b)
                  (fun pr => E.ev_ok (e0, pr)))) a = E.ev_ok p ->
  fst p = a.
Proof.
  intro H. cbn beta in H.
  apply ecl_bind_inv in H as [bq [_ H]]. cbn beta in H.
  apply ecl_bind_inv in H as [pr [_ H]]. cbn beta in H.
  injection H as <-. reflexivity.
Qed.

(* Both sides of the eqs are carried over by a pointwise implication. *)
Lemma ro_eqs_mono {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P1 P2 : term V Ty Sym Fk1 Att1 Gen Sk Obj -> term V Ty Sym Fk1 Att1 Gen Sk Obj
             -> Prop)
    (from : list (V * (En1 + Ty))) (eqs : list (q_eq V Ty Sym Fk1 Att1 Obj))
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  (forall l r', P1 l r' -> P2 l r') ->
  ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T P1
    from eqs r ->
  ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T P2
    from eqs r.
Proof.
  intros Hm H. unfold ecl_eqs_hold in *. intros eq Hin.
  destruct (H eq Hin) as [l [r' [A [B C]]]].
  exists l, r'. split; [exact A|]. split; [exact B|]. apply Hm. exact C.
Qed.

Lemma ecl_s_rows_o_proof : ecl_s_rows_o.
Proof.
  unfold ecl_s_rows_o, ecl_l_rows_o.
  intros Hblk Hwhere.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2
    qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  intros Hsrc Hnm HQ1 HQ2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans
    Hrun Hrun1 Hread Hrun2.
  pose proof (Hwhere V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk
    Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q
    o o1 T2 A2 o12 Hsrc Hnm HQ1 HQ2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans
    Hrun Hrun1 Hread Hrun2) as HW.
  unfold ecl_rows_char. intros e He.
  assert (Hsd : q_src Q = q_src Q1 /\ q_dst Q = q_dst Q2).
  { pose proof Proofs.eval_query_comp_core.query_comp_src_dst_proof as Hsdp.
    unfold Spec.eval_query_comp.query_comp_src_dst in Hsdp.
    eapply Hsdp; exact Hqc. }
  rewrite <- (proj2 Hsd) in He.
  (* the run of Q *)
  unfold E.eval_inst in Hrun.
  apply ecl_bind_inv in Hrun as [ens [Hens Hrun]]. cbn zeta beta in Hrun.
  apply ecl_bind_inv in Hrun as [fks [_ Hrun]]. cbn beta in Hrun.
  apply ecl_bind_inv in Hrun as [atts [_ Hrun]]. cbn beta in Hrun.
  injection Hrun as <-.
  unfold E.ev_ens in Hens.
  destruct (ecl_map_all _ _ _ Hens e He) as [b0 [Hf0 Hb0]].
  pose proof (ro_ens_fst V_eq_dec En1_eq_dec En3_eq_dec T q Q e b0 Hf0)
    as Hfst0.
  destruct b0 as [e0 [vs rs]]. cbn in Hfst0. subst e0.
  (* the block of e and its run *)
  pose proof Hf0 as Hc. cbn beta in Hc.
  apply ecl_bind_inv in Hc as [bq0 [Hbq0 Hc]].
  destruct (q_block_of En3_eq_dec Q e) as [bq|] eqn:Eb; cbn in Hbq0;
    [|discriminate].
  injection Hbq0 as <-.
  cbn beta in Hc. apply ecl_bind_inv in Hc as [pr' [Hev Hc]]. cbn beta in Hc.
  inversion Hc; subst.
  (* the lookup of e in the output *)
  assert (Hkl : Spec.base_saturate.key_lookup En3_eq_dec e ens = Some (vs, rs)).
  { apply ro_kl_det; [exact Hb0|].
    intros k' v' Hi Hk. subst k'.
    destruct (ecl_map_in _ _ _ Hens (e, v') Hi) as [a [Ha Hfa]].
    pose proof (ro_ens_fst V_eq_dec En1_eq_dec En3_eq_dec T q Q a (e, v') Hfa)
      as Hfa'.
    cbn in Hfa'. subst a.
    cbn beta in Hfa. rewrite Eb in Hfa.
    apply ecl_bind_inv in Hfa as [bq1 [Hb1 Hc1]]. cbn in Hb1.
    injection Hb1 as Hb1e. subst bq1.
    cbn beta in Hc1. apply ecl_bind_inv in Hc1 as [pr1 [Hev1 Hc1]].
    cbn beta in Hc1. inversion Hc1; subst.
    congruence. }
  exists bq. split; [reflexivity|].
  cbn [Spec.eval_comp_law.ecl_out_view Spec.eval_comp_law.vw_rows
       Spec.eval_inst.evo_ens].
  rewrite Hkl. cbn [snd].
  (* the block's FROM has no repeated names: a composite block *)
  assert (Hnd : NoDup (map fst (qb_from bq))).
  { pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Q1 Q2 Q e bq Hqc Eb) as Hd.
    unfold Spec.eval_query_comp.qc_block_decl in Hd.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [b2|er2] eqn:G2; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [ps|er3] eqn:G3; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w1|er4] eqn:G4; [|discriminate]
    end.
    match type of Hd with
    | (match ?m with _ => _ end) = _ =>
        destruct m as [w2|er5] eqn:G5; [|discriminate]
    end.
    injection Hd as Hbe.
    rewrite <- Hbe. cbn [Spec.rel_query.qb_from].
    unfold Spec.eval_query_comp.qc_from_of, Spec.eval_query_comp.qc_names.
    rewrite (ro_fst_combine (map nm (seq 0 (length ps))) (map snd ps));
      [|rewrite !length_map, length_seq; reflexivity].
    apply ro_nodup_map_inj; [exact Hnm | apply seq_NoDup]. }
  (* the typing step gives the WHERE of the block *)
  intros r.
  refine (Hblk V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec
    En1_eq_dec T q e bq vs rs
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage I)) [])
    Hev Hnd ?[Hp] r).
  intros Hne r0 Hfit.
  refine (ro_eqs_mono V_eq_dec T _ _ _ _ _ ?[Hm]
    (HW e bq Eb Hne r0 Hfit)).
  intros l r' Hok.
  pose proof (Hans [] l r' Hok) as [HA HB].
  split; [exact HA|].
  intros Hp Hn. exact (HB Hn Hp).
Qed.

Print Assumptions ecl_s_rows_o_proof.
