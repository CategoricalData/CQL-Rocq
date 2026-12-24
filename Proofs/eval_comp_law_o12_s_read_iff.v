(* Step ecl_o12_read_iff of eval-comp-law.
   On a tuple z over T2, the WHERE test (ev_trans1 on T2, then the
   question of Q1 on I) holds iff each WHERE equation holds in the model
   o1. Both sides of a WHERE equation are well sorted entity terms of
   the frozen block of Q2 over the empty typeside; by induction on the
   term, ev_trans1 reads them to a chain of foreign keys on a row of o1,
   eval_intoX of that chain is the row ecl_o12_sem finds, and the
   question on entity sorts is row equality. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_typeside Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.eval_query_check
  Proofs.sort_with_check_agree Proofs.eval_inst_valid_parta
  Proofs.eval_inst_valid_fks.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_o12_iface.
From CqlCoq Require Import Proofs.eval_comp_law_s_where_q2.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma rdi_kl_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v : maps_to l k v -> key_lookup dec k l = Some v.
Proof.
  intros (l1 & l2 & -> & Hn).
  induction l1 as [|[k' v'] l1 IH]; cbn.
  - destruct (dec k k) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
  - destruct (dec k k') as [e|n].
    + exfalso. subst k'. apply (Hn v'). left. reflexivity.
    + apply IH. intros w Hw. apply (Hn w). right. exact Hw.
Qed.

Section RI.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls Val : Type}.
Local Abbreviation R := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation Y := (talg_gen Sk Att1).
Context (obj_test : Cls -> Obj -> obj_verdict)
        (V_eq_dec : forall x y : V, {x = y} + {x <> y})
        (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
        (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
        (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
        (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
        (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}).
Context (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
        (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
        (A : talg V Ty Sym Sk Att1 Obj)
        (T2 : sat_tables V Ty En2 Sym Fk2 Att2 R Y Obj)
        (view : ecl_view En2 Fk2 Att2 R Val)
        (z : eval_row V Ty En3 Sym Fk2 Att2 R Y Obj)
        (done : list V)
        (D : term_decls Ty En2 Sym Fk2 Att2 V V Cls).

Local Abbreviation intoX :=
  (E.eval_intoX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
     Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A).
Local Abbreviation fkf :=
  (E.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
     Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A).
Local Abbreviation trans1 :=
  (E.ev_trans1 V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 R Y Obj V_eq_dec T2 z done).
Local Abbreviation sem :=
  (ecl_o12_sem view (fun _ : V => None) (ecl_o12_genv V_eq_dec T2 z)).

Hypothesis Hrep : forall a j, In j (sat_en En2_eq_dec T2 a) ->
  exists r, sat_repr T2 j = Some (t_gen r) /\ In r (vw_rows view a).
Hypothesis Hfk : forall k a b r,
  key_lookup Fk2_eq_dec k (sch_fks (q_dst Q1)) = Some (a, b) ->
  In a (sch_ens (q_dst Q1)) -> In r (vw_rows view a) ->
  exists z', vw_fk view r k = Some z' /\ In z' (vw_rows view b)
             /\ fkf k r = ev_ok z'.
Hypothesis Hsk : td_sks D = [].
Hypothesis Hatts : td_atts D = [].
Hypothesis Hsorts : sig_sorts (td_sig D) = [].
Hypothesis Hfks : td_fks D = sch_fks (q_dst Q1).
Hypothesis Hens : td_ens D = sch_ens (q_dst Q1).
Hypothesis Hgen : forall g en, maps_to (td_gens D) g en ->
  exists j, assoc_lookup V_eq_dec g (er_cells z) = Some (inl j)
            /\ In j (sat_en En2_eq_dec T2 en) /\ In g done.

Lemma rdi_term (t : term V Ty Sym Fk2 Att2 V V Obj) :
  forall s, has_sort obj_test D [] [] t s ->
  exists en x u, s = s_en en /\ In en (sch_ens (q_dst Q1)) /\
    trans1 t = ev_ok (Some u) /\ sem t = Some x /\ In x (vw_rows view en) /\
    intoX u = ev_ok x /\
    E.eval_at_type V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj u = Some false.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 V V Obj
    (fun t => forall s, has_sort obj_test D [] [] t s ->
      exists en x u, s = s_en en /\ In en (sch_ens (q_dst Q1)) /\
        trans1 t = ev_ok (Some u) /\ sem t = Some x /\ In x (vw_rows view en) /\
        intoX u = ev_ok x /\
        E.eval_at_type V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj u = Some false)
    _ _ _ _ _ _ _ t); clear t.
  - intros x s H. inversion H; subst;
      match goal with Hm : maps_to [] _ _ |- _ =>
        destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - intros f args IH s H.
    inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
    destruct Hm as (l1 & l2 & Hl & _).
    assert (Hs : sig_syms (td_sig D) = sig_syms (td_sig D)) by reflexivity.
    exfalso. clear - Hl Hsorts Hd.
    unfold sort_declared, sig_has_sort in Hd. cbn in Hd. rewrite Hsorts in Hd.
    exact Hd.
  - intros a arg IH s H. inversion H; subst.
    match goal with Hm : maps_to (td_atts D) _ _ |- _ =>
      rewrite Hatts in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - intros k arg IH s H.
    inversion H as [| | | | |k' arg' en1 en2 Hm Ha Hd| |]; subst.
    destruct (IH _ Ha) as (en & x & u & Hs & Hen & Htr & Hsem & Hrow & Hix & _).
    injection Hs as Hs'. subst en.
    rewrite Hfks in Hm.
    pose proof (rdi_kl_maps Fk2_eq_dec _ _ _ Hm) as Hkl.
    destruct (Hfk k en1 en2 x Hkl Hen Hrow) as (z' & Hfz & Hz'rows & Hef).
    exists en2, z', (t_fk k u).
    unfold sort_declared in Hd; cbn in Hd; rewrite Hens in Hd.
    refine (conj eq_refl (conj Hd (conj _ (conj _ (conj Hz'rows (conj _ eq_refl)))))).
    + cbn [E.ev_trans1]. rewrite Htr. reflexivity.
    + change (match sem arg with Some r => vw_fk view r k | None => None end = Some z').
      rewrite Hsem. exact Hfz.
    + cbn [E.eval_intoX]. rewrite Hix. cbn [E.ev_bind]. exact Hef.
  - intros g s H.
    inversion H as [| | | | | |g' en Hm Hd|]; subst.
    destruct (Hgen _ _ Hm) as (j & Hc & Hj & Hin).
    destruct (Hrep _ _ Hj) as (r & Hr & Hrows).
    exists en, r, (t_gen r). unfold sort_declared in Hd; cbn in Hd; rewrite Hens in Hd.
    refine (conj eq_refl (conj Hd (conj _ (conj _ (conj Hrows (conj eq_refl eq_refl)))))).
    + cbn [E.ev_trans1]. unfold E.ev_mem, E.ev_cell_row, E.ev_cell, E.ev_repr.
      rewrite (Proofs.eval_inst_valid_parta.evp_mem_in V_eq_dec g done Hin).
      unfold E.ev_of_option. rewrite Hc. cbn [E.ev_bind]. rewrite Hr. reflexivity.
    + unfold ecl_o12_sem. cbn [term_fold]. unfold ecl_o12_genv.
      rewrite Hc, Hr. reflexivity.
  - intros s0 s H. inversion H; subst.
    match goal with Hm : maps_to (td_sks D) _ _ |- _ =>
      rewrite Hsk in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - intros o ty s H.
    inversion H as [| |o' ty' c Hm Hc Hd| | | | |]; subst.
    unfold sort_declared, sig_has_sort in Hd. cbn in Hd. rewrite Hsorts in Hd.
    exact (False_ind _ Hd).
Qed.

Variable P : term V Ty Sym Fk2 Att2 R Y Obj -> term V Ty Sym Fk2 Att2 R Y Obj -> Prop.
Hypothesis HP : forall u u' x y,
  E.eval_at_type V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj u = Some false ->
  intoX u = ev_ok x -> intoX u' = ev_ok y -> (P u u' <-> x = y).

Lemma rdi_iff (from : list (V * (En2 + Ty)))
    (eqs : list (q_eq V Ty Sym Fk2 Att2 Obj))
    (Hws : forall w, In w eqs -> exists s0,
       has_sort obj_test D [] [] (ieq_lhs w) s0 /\
       has_sort obj_test D [] [] (ieq_rhs w) s0) :
  (forall w, In w eqs -> exists l r',
     trans1 (ieq_lhs w) = ev_ok (Some l) /\ trans1 (ieq_rhs w) = ev_ok (Some r')
     /\ P l r') <->
  (forall w, In w eqs -> sem (ieq_lhs w) = sem (ieq_rhs w)).
Proof.
  split.
  - intros H w Hw.
    destruct (Hws w Hw) as (s0 & Hl & Hr).
    destruct (H w Hw) as (l & r' & El & Er & Hp).
    destruct (rdi_term _ _ Hl) as (en & x & u & _ & _ & El' & Sl & _ & Il & Al).
    destruct (rdi_term _ _ Hr) as (en' & y & u' & _ & _ & Er' & Sr & _ & Ir & _).
    rewrite El in El'. inversion El'; subst.
    rewrite Er in Er'. inversion Er'; subst.
    pose proof (proj1 (HP _ _ _ _ Al Il Ir) Hp) as ->.
    rewrite Sl, Sr. reflexivity.
  - intros H w Hw.
    destruct (Hws w Hw) as (s0 & Hl & Hr).
    destruct (rdi_term _ _ Hl) as (en & x & u & _ & _ & El' & Sl & _ & Il & Al).
    destruct (rdi_term _ _ Hr) as (en' & y & u' & _ & _ & Er' & Sr & _ & Ir & _).
    exists u, u'. split; [exact El'|]. split; [exact Er'|].
    apply (proj2 (HP _ _ _ _ Al Il Ir)).
    pose proof (H w Hw) as Hq. rewrite Sl, Sr in Hq. congruence.
Qed.

End RI.

Theorem ecl_o12_read_iff_proof : ecl_o12_read_iff.
Proof.
  unfold ecl_o12_read_iff.
  intros Ht2 Hfk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12 e b2 z Hb Hen Hne Hfit.
  pose proof (Ht2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as [Hrep0 _].
  pose proof (Hfk0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as Hfk.
  unfold ecl_query_ok in Hqok2.
  destruct Hqok2 as (Hts & Hwf1 & Hwf2 & Hdr & Hchk & Hsks2 & Hnd2).
  pose proof (Hsorted := proj1 (proj2
    (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3
       Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk)))).
  destruct (Hsorted e b2 Hb) as (_ & _ & Hws).
  pose proof (Hsk' := Hsks2 e b2 Hb).
  pose proof (Hnd' := Hnd2 e b2 Hb).
  set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En2 Sym Fk2 Att2 Obj Cls
               java_tys (q_src Q2) b2).
  assert (Hrep' : forall a j, In j (sat_en En2_eq_dec T2 a) ->
    exists r, sat_repr T2 j = Some (t_gen r) /\
      In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) a)).
  { intros a j Hj. destruct (Hrep0 a j Hj) as (r & H1 & H2 & _).
    exists r. split; assumption. }
  assert (Hsk0 : td_sks D1 = []) by exact Hsk'.
  assert (Hatts0 : td_atts D1 = []).
  { change (sch_atts (q_src Q2) = []). rewrite Hsrc. exact (proj2 Hts2). }
  assert (Hsorts0 : sig_sorts (td_sig D1) = []).
  { change (sig_sorts (ts_sig (sch_ts (q_src Q2))) = []).
    rewrite Hsrc, (proj1 Hts2). reflexivity. }
  assert (Hfks0 : td_fks D1 = sch_fks (q_dst Q1)).
  { change (sch_fks (q_src Q2) = sch_fks (q_dst Q1)). rewrite Hsrc. reflexivity. }
  assert (Hens0 : td_ens D1 = sch_ens (q_dst Q1)).
  { change (sch_ens (q_src Q2) = sch_ens (q_dst Q1)). rewrite Hsrc. reflexivity. }
  assert (Hgen0 : forall g en, maps_to (td_gens D1) g en ->
    exists j, assoc_lookup V_eq_dec g (er_cells z) = Some (inl j)
              /\ In j (sat_en En2_eq_dec T2 en) /\ In g (rev (map fst (qb_from b2)))).
  { intros g en Hm.
    pose proof (wq_gens_in _ _ _ (wq_maps_in _ _ _ Hm)) as Hin.
    destruct (wq_cells V_eq_dec En2_eq_dec T2 (qb_from b2) e z Hnd' Hfit g en Hin)
      as (x & Hc & Hx).
    exists x. split; [exact Hc|]. split; [exact Hx|].
    apply -> in_rev. exact (in_map fst _ _ Hin). }
  assert (Hws' : forall w, In w (qb_where b2) -> exists s0,
      has_sort obj_test D1 [] [] (ieq_lhs w) s0 /\ has_sort obj_test D1 [] [] (ieq_rhs w) s0).
  { intros w Hw. destruct (Hws w Hw) as (s0 & Hsl & Hsr).
    unfold Spec.eval_query_check.q_frozen_type in Hsl, Hsr.
    exists s0. split.
    - exact (proj1 (Proofs.base_term_type.term_type_correct_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl).
    - exact (proj1 (Proofs.base_term_type.term_type_correct_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr). }
  unfold ecl_eqs_hold.
  refine (rdi_iff (Val := talg_term V Ty Sym Sk Att1 Obj) obj_test V_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q1 T A T2
    (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
    z (rev (map fst (qb_from b2))) D1 Hrep' Hfk Hsk0 Hatts0 Hsorts0 Hfks0 Hens0
    Hgen0 _ _ (qb_from b2) (qb_where b2) Hws').
  intros u u' xr yr Hat Hx Hy0.
  cbv beta iota delta [E.eval_question].
  rewrite Hat, Hx, Hy0.
  assert (Hiff : E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec xr yr
    = true <-> xr = yr)
    by exact (Proofs.eval_inst_valid_fks.evf_row_eqb_iff V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      xr yr).
  destruct (E.eval_row_eqb V Ty Sym Fk1 Att1 En2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec xr yr) eqn:Eb.
  - split; [intros _; apply Hiff; reflexivity|intros _; reflexivity].
  - split; [intro H; discriminate H|intro H; apply Hiff in H; discriminate H].
Qed.
Print Assumptions ecl_o12_read_iff_proof.
