(* Step ecl_o12_img of eval-comp-law.
   eval_fk Q2 T2 A2 k s: the images of the FROM variables of e''s block are
   typed entity terms of the frozen instance of e's block; a typed entity
   term is evaluated by ev_trans2 on a fitting tuple s to a row number of
   T2 whose representative is the term's denotation in o1's model. *)

From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.base_transform Spec.eval_query_check.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_o12_iface
  Proofs.eval_comp_law_s_where_q2 Proofs.eval_comp_law_s_read.
From CqlCoq Require Proofs.eval_query_check Proofs.eval_inst_valid_fks
  Proofs.eval_inst_valid_parta Proofs.eval_inst_valid_rows
  Proofs.base_term_type Proofs.sort_with_check_agree Proofs.base_saturate.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma o12img_kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Section Term.
Context {V Ty Sym En Fk Att Gen Sk Obj Cls En3 Fk3 Att3 Att' Val R Y : Type}.
Context (obj_test : Cls -> Obj -> obj_verdict)
        (V_eq_dec : forall x y : V, {x = y} + {x <> y})
        (En_eq_dec : forall x y : En, {x = y} + {x <> y})
        (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
        (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
        (Y_eq_dec : forall x y : Y, {x = y} + {x <> y})
        (D : term_decls Ty En Sym Fk Att V V Cls)
        (T2 : sat_tables V Ty En Sym Fk Att R Y Obj)
        (A2 : talg V Ty Sym Y Att Obj)
        (s : eval_row V Ty En3 Sym Fk Att R Y Obj)
        (view : ecl_view En Fk Att' R Val).

Hypothesis Hcells : forall g en, maps_to (td_gens D) g en ->
  exists n, assoc_lookup V_eq_dec g (er_cells s) = Some (inl n)
            /\ In n (sat_en En_eq_dec T2 en).
Hypothesis HT1 : forall a n, In n (sat_en En_eq_dec T2 a) ->
  exists r, sat_repr T2 n = Some (t_gen r : term V Ty Sym Fk Att R Y Obj)
            /\ In r (vw_rows view a).
Hypothesis HF : forall k a b n r, maps_to (td_fks D) k (a, b) ->
  In a (td_ens D) ->
  sat_repr T2 n = Some (t_gen r : term V Ty Sym Fk Att R Y Obj) ->
  In r (vw_rows view a) ->
  exists z j', vw_fk view r k = Some z /\ In z (vw_rows view b)
    /\ sat_fk Fk_eq_dec T2 k n = Some j'
    /\ sat_repr T2 j' = Some (t_gen z : term V Ty Sym Fk Att R Y Obj)
    /\ In j' (sat_en En_eq_dec T2 b).

Lemma o12img_term :
  forall (t : term V Ty Sym Fk Att V V Obj) s0, has_sort obj_test D [] [] t s0 ->
  forall en, s0 = s_en en ->
  In en (td_ens D) /\ exists n r,
    E.ev_trans2 V Ty Sym En Fk Att En3 Fk3 Att3 R Y Obj V_eq_dec Fk_eq_dec
      Att_eq_dec Y_eq_dec T2 A2 s t = E.ev_ok (inl n)
    /\ In n (sat_en En_eq_dec T2 en)
    /\ sat_repr T2 n = Some (t_gen r : term V Ty Sym Fk Att R Y Obj)
    /\ In r (vw_rows view en)
    /\ ecl_o12_sem view (fun _ => None) (ecl_o12_genv V_eq_dec T2 s) t = Some r.
Proof.
  intros t s0 H.
  induction H as [x ty Hm|x en0 Hm|o ty c Hm Ho Hd|f args dom cod Hm HF2 Hd
    |a arg en0 ty Hm Ha IH Hd|k arg en1 en2 Hm Ha IH Hd|g en0 Hm Hd|sk ty Hm Hd];
    intros en Een; try discriminate Een.
  - destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm).
  - injection Een as <-.
    destruct (IH en1 eq_refl) as (Hen1 & n & r & E1 & H1 & H2 & H3 & H4).
    destruct (HF k en1 en2 n r Hm Hen1 H2 H3) as (z & j' & Hz & Hzr & Hj & Hr & Hs).
    split; [exact Hd|].
    exists j', z.
    refine (conj _ (conj Hs (conj Hr (conj Hzr _)))).
    + cbn [E.ev_trans2]. rewrite E1. cbn. rewrite Hj. reflexivity.
    + unfold ecl_o12_sem in H4 |- *. cbn [term_fold]. rewrite H4. exact Hz.
  - injection Een as <-.
    destruct (Hcells g en0 Hm) as (n & Hc & Hn).
    destruct (HT1 en0 n Hn) as (r & Hr & Hrr).
    split; [exact Hd|].
    exists n, r. refine (conj _ (conj Hn (conj Hr (conj Hrr _)))).
    + cbn [E.ev_trans2]. unfold E.ev_cell. rewrite Hc. reflexivity.
    + unfold ecl_o12_sem. cbn [term_fold]. unfold ecl_o12_genv. rewrite Hc, Hr. reflexivity.
Qed.
End Term.

Section Rowid.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
        (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
        (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
        (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
        (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
        (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
        (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
        (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
        (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).
Context (o1 : eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
        (T2 : sat_tables V Ty En2 Sym Fk2 Att2
                 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
                 (talg_gen Sk Att1) Obj)
        (A2 : talg V Ty Sym (talg_gen Sk Att1) Att2 Obj).

Lemma o12img_rowid :
  ecl_read V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl (T2, A2) ->
  forall j z,
  sat_repr T2 j = Some (t_gen z : term V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj) ->
  ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 z = Some j.
Proof.
  intros Hread j z Hr.
  unfold ecl_read, ecl_tables in Hread.
  destruct (ecl_fks V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) as [fks'|e0]
    eqn:Ef; [|discriminate Hread].
  injection Hread as HT2 _.
  assert (HR2 : sat_rows T2 = map (fun p => (fst p, (E.er_en (snd p), (t_gen (snd p) : term V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)))) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1))
    by (rewrite <- HT2; reflexivity).
  unfold sat_repr in Hr.
  destruct (Spec.base_saturate.key_lookup Nat.eq_dec j (sat_rows T2)) as [[en tm]|] eqn:Ek;
    [|discriminate Hr].
  apply Proofs.base_saturate.key_lookup_in in Ek.
  rewrite HR2 in Ek. apply in_map_iff in Ek as [[j3 r] [Er Hin]].
  cbn in Er. injection Er as <- <- <-. injection Hr as Hr. try (injection Hr as Hr). subst.
  unfold ecl_numbered in Hin. unfold ecl_row_id.
  apply (ecl_read_s_number_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (ecl_rows o1) (ecl_rows o1) 0 _ _) in Hin.
  destruct Hin as [k [_ [_ Hid]]]. exact Hid.
Qed.
End Rowid.

Lemma o12img_gens_rev {V Ty En : Type} (from : list (V * (En + Ty))) g en :
  In (g, inl en) from -> In (g, en) (qb_gens_of from).
Proof.
  induction from as [|[x [e|t]] from IH]; cbn; [intros []|..].
  - intros [H|H]; [injection H as <- <-; left; reflexivity|right; exact (IH H)].
  - intros [H|H]; [discriminate H|exact (IH H)].
Qed.

Lemma o12img_sks_nil {V Ty En : Type} (from : list (V * (En + Ty))) :
  qb_sks_of from = [] -> forall p, In p from -> exists en, snd p = inl en.
Proof.
  induction from as [|[x [e|t]] from IH]; cbn; intros Hs p Hp.
  - destruct Hp.
  - destruct Hp as [<-|Hp]; [exists e; reflexivity|exact (IH Hs p Hp)].
  - discriminate Hs.
Qed.

Lemma o12img_f2_in {A B : Type} (R : A -> B -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 R l1 l2 -> forall x, In x l1 -> exists y, In y l2 /\ R x y.
Proof.
  induction 1 as [|a b l l' Hr H IH]; intros x Hx; [destruct Hx|].
  destruct Hx as [<-|Hx].
  - exists b. split; [left; reflexivity|exact Hr].
  - destruct (IH x Hx) as (y & Hy & Hy'). exists y. split; [right; exact Hy|exact Hy'].
Qed.

Lemma o12img_ex {V En Ty X : Type} (SE : En -> nat -> Prop)
    (R : V -> V * (nat + X) -> Prop)
    (HR : forall v c, R v c -> fst c = v)
    (G : list (V * (En + Ty)))
    (Hper : forall v en c, In (v, inl en) G -> R v c ->
              exists n, snd c = inl n /\ SE en n) :
  forall from, (forall p, In p from -> In p G) ->
  (forall p, In p from -> exists en, snd p = inl en) ->
  forall cells, Forall2 R (map fst from) cells ->
  exists xs, Forall2 (fun p x => exists en, snd p = inl en /\ SE en x) from xs
    /\ cells = combine (map fst from) (map (fun n => inl n : nat + X) xs).
Proof.
  induction from as [|[v0 sp] from IH]; intros Hsub Hinl cells HF; cbn in HF.
  - inversion HF; subst. exists []. split; [constructor|reflexivity].
  - inversion HF as [|v c vs cl Hr HF' Ev Ec]; subst.
    destruct (Hinl (v0, sp) (or_introl eq_refl)) as [en Hen]. cbn in Hen. subst sp.
    destruct (Hper v0 en c (Hsub _ (or_introl eq_refl)) Hr) as (n & Hn & Hs).
    destruct (IH (fun q Hq => Hsub q (or_intror Hq))
                 (fun q Hq => Hinl q (or_intror Hq)) cl HF') as (xs & F & E).
    exists (n :: xs). split.
    + constructor; [exists en; split; [reflexivity|exact Hs]|exact F].
    + cbn. rewrite <- E. pose proof (HR _ _ Hr) as Hf.
      destruct c as [cv cc]. cbn in Hf, Hn. subst. reflexivity.
Qed.

Check @o12img_term.
Check @o12img_rowid.

Theorem ecl_o12_img_proof : ecl_o12_img.
Proof.
  unfold ecl_o12_img.
  intros Ht2 Hfk1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12.
  intros k e e' b s z Hk He Hb Hfit Hz.
  pose proof (Ht2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as [HT1 HT2].
  pose proof (Hfk1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as Hfk1'.
  pose proof (Proofs.eval_comp_law_s_read.ecl_s_read_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12) as [Hsat _].
  set (view := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) in *.
  unfold ecl_query_ok in Hqok2.
  destruct Hqok2 as (Hts & Hwf1 & Hwf2 & Hdr & Hchk & Hsks2 & Hnd2).
  assert (Hk' : assoc_lookup Fk3_eq_dec k (sch_fks (q_dst Q2)) = Some (e, e')).
  { rewrite <- o12img_kl_al. exact Hk. }
  destruct (Proofs.eval_inst_valid_fks.evf_fk_decomp _ _ _ _ _ _ Q2 T2 A2 k s z e e'
    Hz Hk') as (t & b2 & cells & Et & Eb2 & HFc & Ez).
  pose proof Et as Et0. unfold q_fk_transform in Et0. rewrite Hk', Eb2, Hb in Et0.
  destruct (q_fk_of Fk3_eq_dec Q2 k) as [c|] eqn:Ec; [|discriminate Et0].
  injection Et0 as Et0.
  assert (Hst : Spec.base_transform.tf_src t = qb_frozen (q_src Q2) b2) by (rewrite <- Et0; reflexivity).
  assert (Hdt : Spec.base_transform.tf_dst t = qb_frozen (q_src Q2) b) by (rewrite <- Et0; reflexivity).
  destruct (proj2 (proj2 (Proofs.eval_query_check.eqc_ok_validated_proof V Ty En2 Sym
    Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
    En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    d_of2 qfuel fk_dv2 Q2 Hchk)) k
    (ex_intro _ c (Proofs.eval_inst_valid_fks.evf_assoc_in _ _ _ _ Ec)) e e' Hk')
    as (t' & Et' & Hgt & _ & _).
  rewrite Et in Et'. injection Et' as Et'. subst t'.
  set (D := Spec.base_transform_shape.tsh_decls java_tys t).
  assert (Hcells : forall g en, maps_to (td_gens D) g en ->
    exists n, assoc_lookup V_eq_dec g (er_cells s) = Some (inl n)
              /\ In n (sat_en En2_eq_dec T2 en)).
  { intros g en Hm. apply Proofs.eval_comp_law_s_where_q2.wq_maps_in in Hm.
    change (In (g, en) (inst_gens (Spec.base_transform.tf_dst t))) in Hm. rewrite Hdt in Hm.
    change (In (g, en) (qb_gens_of (qb_from b))) in Hm.
    destruct (Proofs.eval_comp_law_s_where_q2.wq_cells V_eq_dec En2_eq_dec T2
      (qb_from b) e s (Hnd2 e b Hb) Hfit g en
      (Proofs.eval_comp_law_s_where_q2.wq_gens_in _ _ _ Hm)) as (x & Hc & Hx).
    exists x. split; assumption. }
  assert (HT1' : forall a n, In n (sat_en En2_eq_dec T2 a) ->
    exists r, sat_repr T2 n = Some (t_gen r : term V Ty Sym Fk2 Att2
        (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)
      /\ In r (vw_rows view a)).
  { intros a n Hn. destruct (HT1 a n Hn) as (r & H1 & H2 & _). exists r. split; assumption. }
  assert (HF' : forall k0 a b0 n r, maps_to (td_fks D) k0 (a, b0) ->
    In a (td_ens D) ->
    sat_repr T2 n = Some (t_gen r : term V Ty Sym Fk2 Att2
        (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj) ->
    In r (vw_rows view a) ->
    exists z0 j', vw_fk view r k0 = Some z0 /\ In z0 (vw_rows view b0)
      /\ sat_fk Fk2_eq_dec T2 k0 n = Some j'
      /\ sat_repr T2 j' = Some (t_gen z0 : term V Ty Sym Fk2 Att2
          (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)
      /\ In j' (sat_en En2_eq_dec T2 b0)).
  { intros k0 a b0 n r Hm Ha Hn Hr.
    assert (Hm' : maps_to (sch_fks (q_dst Q1)) k0 (a, b0)).
    { change (maps_to (sch_fks (inst_sch (Spec.base_transform.tf_dst t))) k0 (a, b0)) in Hm.
      rewrite Hdt in Hm. cbn in Hm. rewrite Hsrc in Hm. exact Hm. }
    assert (Ha' : In a (sch_ens (q_dst Q1))).
    { change (In a (sch_ens (inst_sch (Spec.base_transform.tf_dst t)))) in Ha.
      rewrite Hdt in Ha. cbn in Ha. rewrite Hsrc in Ha. exact Ha. }
    pose proof (Proofs.base_term_type.maps_to_lookup Fk2_eq_dec _ _ _ Hm') as Hl.
    assert (Hl2 : Spec.base_saturate.key_lookup Fk2_eq_dec k0 (sch_fks (q_dst Q1))
                  = Some (a, b0)) by (rewrite o12img_kl_al; exact Hl).
    destruct (Hfk1' k0 a b0 r Hl2 Ha' Hr) as (z0 & Hz0 & Hzb & _).
    destruct (HT2 n r k0 z0 Hn Hz0) as (j' & Hj & Hjr).
    exists z0, j'.
    refine (conj Hz0 (conj Hzb (conj Hj (conj Hjr _)))).
    apply (proj2 (Hsat b0 j')). exists z0. split; [exact Hzb|].
    exact (o12img_rowid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 T2 A2 Hread j' z0 Hjr). }
  pose (CR := @Proofs.eval_inst_valid_fks.evf_cell_ok V Ty Sym En2 Fk2 Att2 En3
    Fk3 Att3 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj
    V_eq_dec Fk2_eq_dec Att2_eq_dec (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
    T2 A2 s t).
  change (Forall2 CR (map fst (qb_from b2)) cells) in HFc.
  (* the image of one FROM variable of b2 *)
  assert (Hper : forall v en cc, In (v, inl en) (qb_from b2) ->
    CR v cc ->
    exists n u r, assoc_lookup V_eq_dec v (Spec.base_transform.tf_gens t) = Some u
      /\ snd cc = inl n /\ In n (sat_en En2_eq_dec T2 en)
      /\ sat_repr T2 n = Some (t_gen r : term V Ty Sym Fk2 Att2
          (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)
      /\ In r (vw_rows view en)
      /\ ecl_o12_sem view (fun _ => None) (ecl_o12_genv V_eq_dec T2 s) u = Some r).
  { intros v en cc Hin (Hfst & u & Hu & Htr).
    assert (Hgen : In (v, en) (inst_gens (Spec.base_transform.tf_src t))).
    { rewrite Hst. exact (o12img_gens_rev _ _ _ Hin). }
    destruct (Hgt v en Hgen) as (u0 & Hu0 & Hty).
    assert (Hmem : E.ev_mem V V_eq_dec v (map fst (inst_gens (Spec.base_transform.tf_src t))) = true).
    { unfold E.ev_mem. apply Proofs.eval_inst_valid_parta.evp_mem_in.
      apply in_map_iff. exists (v, en). split; [reflexivity|exact Hgen]. }
    rewrite Hmem in Hu. cbn iota in Hu. rewrite Hu0 in Hu. injection Hu as Hu1. subst u0.
    unfold Spec.eval_query_check.q_tf_dst_type,
      Spec.base_transform_check.tfc_dst_type,
      Spec.base_transform_shape.tsh_type in Hty.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hty) as HS.
    destruct (o12img_term (Fk3:=Fk3) (Att3:=Att3) obj_test V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) D T2 A2 s view Hcells HT1' HF'
      _ _ HS en eq_refl) as (_ & n & r & E1 & H1 & H2 & H3 & H4).
    rewrite E1 in Htr. injection Htr as Htr.
    exists n, u, r. repeat split; try assumption. rewrite <- Htr. reflexivity. }
  assert (Hinl : forall p, In p (qb_from b2) -> exists en, snd p = inl en).
  { exact (o12img_sks_nil _ (Hsks2 e' b2 Eb2)). }
  assert (Hnd2' := Hnd2 e' b2 Eb2).
  pose proof HFc as HFc0.
  destruct (o12img_ex (fun en n => In n (sat_en En2_eq_dec T2 en))
    (CR)
    (fun v c H => proj1 H) (qb_from b2)
    (fun v en c Hin Hr => match Hper v en c Hin Hr with
       | ex_intro _ n (ex_intro _ _ (ex_intro _ _ (conj _ (conj Hn (conj Hs _)))))
           => ex_intro _ n (conj Hn Hs) end)
    (qb_from b2) (fun p Hp => Hp) Hinl cells HFc)
    as (xs & Hxs & Hcl).
  subst z. cbn [er_cells].
  refine (ex_intro _ t (ex_intro _ b2 (conj Et (conj Eb2 (conj _ _))))).
  - exists xs. split; [exact Hxs|]. rewrite Hcl. reflexivity.
  - intros v en Hin.
    destruct (o12img_f2_in _ _ _ HFc v (in_map fst _ _ Hin)) as (c0 & Hc & Hrc).
    destruct (Hper v en c0 Hin Hrc) as (n & u & r & Hu & Hcn & Hn & Hsr & Hr & Hsem).
    exists u, r. refine (conj Hu (conj _ (conj Hsem Hr))).
    unfold ecl_o12_genv. 
    assert (Hlk : assoc_lookup V_eq_dec v (rev cells) = Some (snd c0)).
    { destruct c0 as [cv cc]. cbn in Hcn |- *.
      pose proof (proj1 Hrc) as Hf. cbn in Hf. subst cv.
      apply Proofs.eval_inst_valid_rows.evr_lookup_nodup.
      - rewrite map_rev. apply NoDup_rev.
        assert (Hm : map fst cells = map fst (qb_from b2)).
        { clear - HFc. induction HFc as [|x y l l' Hr H IH]; [reflexivity|].
          cbn. f_equal; [exact (proj1 Hr)|exact IH]. }
        rewrite Hm. exact Hnd2'.
      - apply in_rev. rewrite rev_involutive. exact Hc. }
    cbn [E.er_cells]. rewrite Hlk, Hcn, Hsr. reflexivity.
Qed.

Print Assumptions ecl_o12_img_proof.
