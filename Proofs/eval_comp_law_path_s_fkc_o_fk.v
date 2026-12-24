(* Step ecl_fkc_o_fk of Proofs/eval_comp_law_path_iface.v.
   Route: the o fk of r is eval_fk Q (as in eval_comp_law_o12_s_o1_fks.v);
   its cells are read off qc_fk (a fold over the FROM of e'). *)

From Stdlib Require Import List PeanoNat Lia Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law Spec.base_transform.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_comp_law_path_iface Proofs.eval_comp_law_o12_s_o1_fks
  Proofs.eval_inst_valid_fks.
From CqlCoq Require Proofs.eval_types Proofs.eval_comp_law_s_split
  Proofs.eval_query_comp_core Proofs.eval_query_comp.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

(* A successful fold whose step appends to the two lists of the state. *)
Lemma fkcof_fold {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A X Y B : Type}
  {f : (list X * list Y) -> A ->
       (list X * list Y) + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {R : A -> B -> Prop} {hx : B -> list X} {hy : B -> list Y}
  {l : list A} {s s' : list X * list Y} :
  Spec.eval_query_comp.qc_fold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls f s l = inl s' ->
  (forall s0 x s1, f s0 x = inl s1 -> exists b, R x b /\
       fst s1 = fst s0 ++ hx b /\ snd s1 = snd s0 ++ hy b) ->
  exists bs, Forall2 R l bs /\ fst s' = fst s ++ concat (map hx bs)
             /\ snd s' = snd s ++ concat (map hy bs).
Proof.
  revert s. induction l as [|a l IH]; simpl; intros s H Hs.
  - injection H as <-. exists []. split; [constructor|].
    rewrite !app_nil_r. split; reflexivity.
  - destruct (f s a) as [s0|er] eqn:E; [|discriminate H].
    destruct (Hs _ _ _ E) as [b [Hb [Hg1 Hg2]]].
    destruct (IH _ H Hs) as [bs [HF [Hg1' Hg2']]].
    exists (b :: bs). split; [constructor; assumption|].
    simpl. rewrite Hg1', Hg2', Hg1, Hg2, <- !app_assoc. split; reflexivity.
Qed.

(* Lookup in the entity part built by a matched fold. *)
Definition fkcof_hg {V En1 Ty P X : Type} (b : ((V * (En1 + Ty)) * P) * X) : list (V * X) :=
  match snd (fst (fst b)) with
  | inl _ => [(fst (fst (fst b)), snd b)]
  | inr _ => []
  end.

Lemma fkcof_assoc_g {V En1 Ty P X : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (R : (V * (En1 + Ty)) -> (((V * (En1 + Ty)) * P) * X) -> Prop)
    (HR : forall ws b, R ws b -> fst (fst b) = ws)
    (l : list (V * (En1 + Ty))) bs :
  Forall2 R l bs -> NoDup (map fst l) ->
  forall w en, In (w, inl en) l ->
  exists p x, In (((w, inl en), p), x) bs /\
    Spec.base_term_type.assoc_lookup dec w (concat (map fkcof_hg bs)) = Some x.
Proof.
  intro HF. induction HF as [|a b l bs Hab HF IH]; intros Hn w en Hin; [destruct Hin|].
  pose proof (HR _ _ Hab) as Ea.
  destruct b as [[a' p] x]. cbn [fst] in Ea. subst a'.
  inversion Hn as [|? ? Hk Hn']; subst.
  destruct Hin as [Hin|Hin].
  - subst a. exists p, x. split; [left; reflexivity|].
    simpl. destruct (dec w w) as [_|n]; [reflexivity | congruence].
  - destruct (IH Hn' w en Hin) as [p' [x' [Hi Ha]]].
    exists p', x'. split; [right; exact Hi|].
    simpl. unfold fkcof_hg at 1. cbn [fst snd].
    destruct (snd a) as [e0|t0]; simpl.
    + destruct (dec w (fst a)) as [E|E]; [|exact Ha].
      exfalso. apply Hk. rewrite <- E. apply in_map_iff.
      exists (w, inl en). split; [reflexivity | exact Hin].
    + exact Ha.
Qed.

Lemma fkcof_fold3 {V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls A X Y : Type}
  {f : (list X * list Y) -> A ->
       (list X * list Y) + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  {l : list A} {s s' : list X * list Y} :
  Spec.eval_query_comp.qc_fold V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls f s l = inl s' ->
  (forall s0 x s1, f s0 x = inl s1 -> exists b, f ([], []) x = inl b /\
       fst s1 = fst s0 ++ fst b /\ snd s1 = snd s0 ++ snd b) ->
  exists bs, Forall2 (fun x b => f ([], []) x = inl b) l bs
             /\ fst s' = fst s ++ concat (map fst bs).
Proof.
  intros H Hs.
  destruct (fkcof_fold (R := fun x b => f ([], []) x = inl b) (hx := fst) (hy := snd)
              H Hs) as [bs [HF [H1 _]]].
  exists bs. split; assumption.
Qed.

Lemma fkcof_assoc_h {V En1 Ty X Y : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (R : (V * (En1 + Ty)) -> (list (V * X) * Y) -> Prop)
    (HR1 : forall ws b, R ws b -> fst b = [] \/ exists xv, fst b = [(fst ws, xv)])
    (HR2 : forall ws b en, R ws b -> snd ws = inl en -> exists xv, fst b = [(fst ws, xv)])
    (l : list (V * (En1 + Ty))) bs :
  Forall2 R l bs -> NoDup (map fst l) ->
  forall w en, In (w, inl en) l ->
  exists b x, R (w, inl en) b /\ fst b = [(w, x)] /\
    Spec.base_term_type.assoc_lookup dec w (concat (map fst bs)) = Some x.
Proof.
  intro HF. induction HF as [|a b l bs Hab HF IH]; intros Hn w en Hin; [destruct Hin|].
  inversion Hn as [|? ? Hk Hn']; subst.
  destruct Hin as [Hin|Hin].
  - subst a. destruct (HR2 _ _ en Hab eq_refl) as [xv Hxv]. cbn [fst] in Hxv.
    exists b, xv. split; [exact Hab|]. split; [exact Hxv|].
    simpl. rewrite Hxv. simpl. destruct (dec w w) as [_|n]; [reflexivity | congruence].
  - destruct (IH Hn' w en Hin) as [b' [x' [Hb' [Hf Ha]]]].
    exists b', x'. split; [exact Hb'|]. split; [exact Hf|].
    simpl. destruct (HR1 _ _ Hab) as [E|[xv E]]; rewrite E; simpl; [exact Ha|].
    destruct (dec w (fst a)) as [E2|E2]; [|exact Ha].
    exfalso. apply Hk. rewrite <- E2. apply in_map_iff.
    exists (w, inl en). split; [reflexivity | exact Hin].
Qed.

Lemma fkcof_map_snd_combine {A B : Type} (l : list A) (l' : list B) :
  length l = length l' -> map snd (combine l l') = l'.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] H; simpl in *;
    try discriminate; [reflexivity|].
  rewrite IH; [reflexivity | congruence].
Qed.

Lemma fkcof_ev_mem {V : Type} (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (g : V) (l : list V) : In g l -> E.ev_mem V V_eq_dec g l = true.
Proof.
  unfold E.ev_mem. intro H. apply existsb_exists. exists g. split; [exact H|].
  destruct (V_eq_dec g g) as [_|n]; [reflexivity|exfalso; apply n; reflexivity].
Qed.

(* iso lookups *)
Lemma fkcof_fwd_in {V : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (L : list ((V * V) * V)) v u w :
  Spec.eval_query_comp.qc_iso_fwd V dec L v u = Some w -> In ((v, u), w) L.
Proof.
  induction L as [|[[a b] w0] L IH]; simpl; [discriminate|].
  destruct (dec a v) as [E1|E1]; [|intro H; right; exact (IH H)].
  destruct (dec b u) as [E2|E2]; [|intro H; right; exact (IH H)].
  intro H. injection H as <-. left. subst. reflexivity.
Qed.

Lemma fkcof_bwd_in {V : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (L : list ((V * V) * V)) p w :
  NoDup (map snd L) -> In (p, w) L ->
  Spec.eval_query_comp.qc_iso_bwd V dec L w = Some p.
Proof.
  induction L as [|[p0 w0] L IH]; [intros _ []|].
  intros Hn Hi. simpl in Hn. inversion Hn as [|? ? Hk Hn']; subst.
  simpl. destruct (dec w w0) as [E|E].
  - destruct Hi as [Hi|Hi].
    + injection Hi as <- <-. reflexivity.
    + exfalso. apply Hk. subst w0. apply in_map_iff. exists (p, w). split; [reflexivity|exact Hi].
  - destruct Hi as [Hi|Hi]; [injection Hi as _ <-; congruence|].
    exact (IH Hn' Hi).
Qed.

Import CqlCoq.Proofs.eval_comp_law_s_split.

Section FkcStruct.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.

  Lemma fkcof_struct (e : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
      (ps : list ((V * V) * (En1 + Ty))) :
    (forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
       NoDup (map fst (qb_from b1)) /\ qb_sks_of (qb_from b1) = []) ->
    q_block_of En3_eq_dec Q2 e = Some b2 ->
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
    NoDup (map fst (qb_from b2)) -> qb_sks_of (qb_from b2) = [] ->
    NoDup (map fst ps) /\
    (forall v e' b1, In (v, inl e') (qb_from b2) ->
       q_block_of En2_eq_dec Q1 e' = Some b1 ->
       forall u s, In ((v, u), s) ps <-> In (u, s) (qb_from b1)).
  Proof.
    intros HQ1 Hb2 Hbp HF2 Hsk2.
    destruct (ecs_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
                ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec
                Q1 Q2 e b2 ps Hb2 Hbp HF2 Hsk2)
      as [gbs [Hpsdef [Hgnd [Hgb Hgc]]]].
    set (F2 := qb_from b2) in *.
    assert (Hq1in : forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
              forall u s, In (u, s) (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp
                                       V_eq_dec b1) <-> In (u, s) (qb_from b1)).
    { intros e' b1 Hb1 u s. destruct (HQ1 e' b1 Hb1) as [Hn Hs].
      split; intro H.
      - exact (Permutation_in _ (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec b1 Hn Hs) H).
      - exact (Permutation_in _ (Permutation_sym
                 (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec b1 Hn Hs)) H). }
    assert (Hps : NoDup (map fst ps)).
    { rewrite Hpsdef. apply ecs_psA_nodup; [exact Hgnd|].
      intros pb Hp. destruct (Hgb pb Hp) as [Hq _].
      destruct (HQ1 _ _ Hq) as [Hn Hs].
      apply (Permutation_NoDup (l := map fst (qb_from (snd pb)))).
      - apply Permutation_map. apply Permutation_sym.
        exact (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec _ Hn Hs).
      - exact Hn. }
    assert (Hpin : forall v u s, In ((v, u), s) ps <->
              exists pb, In pb gbs /\ fst (fst pb) = v /\
                In (u, s) (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec (snd pb))).
    { intros v u s. rewrite Hpsdef. apply ecs_psA_in. }
    split; [exact Hps|].
    intros v e' b1 Hin Hb1 u s. split.
    - intro H. apply Hpin in H as [pb [Hp [Hv Hi]]].
      destruct (Hgb pb Hp) as [Hq Hf]. rewrite Hv in Hf.
      assert (Ee : snd (fst pb) = e').
      { pose proof (ecs_in_nodup_eq F2 v (inl (snd (fst pb))) (inl e') HF2 Hf Hin) as E.
        congruence. }
      rewrite Ee in Hq. pose proof Hb1 as Hb1c. rewrite Hq in Hb1c.
      assert (Eb : snd pb = b1) by congruence.
      rewrite Eb in Hi. exact (proj1 (Hq1in _ _ Hb1 u s) Hi).
    - intro H. apply Hpin.
      destruct (Hgc v e' Hin) as [b1' Hp].
      destruct (Hgb _ Hp) as [Hq _]. simpl in Hq.
      assert (Eb : b1' = b1) by congruence. subst b1'.
      exists ((v, e'), b1). split; [exact Hp|]. split; [reflexivity|].
      exact (proj2 (Hq1in _ _ Hb1 u s) H).
  Qed.
End FkcStruct.

Lemma fkcof_f2_fst {B C : Type} (R : B -> B * C -> Prop)
    (HP : forall a p, R a p -> fst p = a) (l : list B) cs :
  Forall2 R l cs -> map fst cs = l.
Proof.
  intro HF. induction HF as [|a p l cs H HF IH]; simpl; [reflexivity|].
  rewrite IH. f_equal. exact (HP _ _ H).
Qed.

Theorem ecl_fkc_o_fk_proof : ecl_fkc_o_fk.
Proof.
  unfold ecl_fkc_o_fk.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hctx.
  destruct Hctx as [Hsrc [Hinj [Hok1 [Hok2 [Hqc [Hets1 [Hets2 [Hets3 [Hsks
    [HsI [Hinst [Hans [Hrun [Hrun1 [Hread Hrun2]]]]]]]]]]]]]]].
  intros k e e' b b2 ps r b' b2' ps' t2 Hk Hblk Hr Hb' Hb2' Hps' Hfrom' Ht2.
  destruct Hblk as [Hb [Hb2 [Hps [Hfrom [Hfit Hsub]]]]].
  assert (Hsd : q_src Q = q_src Q1 /\ q_dst Q = q_dst Q2).
  { pose proof Proofs.eval_query_comp_core.query_comp_src_dst_proof as Hsdp.
    unfold Spec.eval_query_comp.query_comp_src_dst in Hsdp.
    eapply Hsdp; exact Hqc. }
  pose proof (Proofs.eval_query_comp.query_comp_fks_proof V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q k e e' Hqc
    ltac:(rewrite <- o1fks_kl_assoc; exact Hk)) as [c [Hdecl Hqfk]].
  (* the run of Q *)
  unfold E.eval_inst in Hrun.
  apply ecl_bind_inv in Hrun as [ens [Hens Hrun]]. cbn zeta beta in Hrun.
  apply ecl_bind_inv in Hrun as [fks [Hfks Hrun]]. cbn beta in Hrun.
  apply ecl_bind_inv in Hrun as [atts [_ Hrun]]. cbn beta in Hrun.
  injection Hrun as Eo.
  assert (Hevo_ens : evo_ens o = ens) by (rewrite <- Eo; reflexivity).
  assert (Hevo_fks : evo_fks o = combine (concat (map (fun p => snd (snd p)) ens)) fks)
    by (rewrite <- Eo; reflexivity).
  unfold ecl_out_view in Hr. cbn [vw_rows] in Hr. rewrite Hevo_ens in Hr.
  destruct (key_lookup En3_eq_dec e ens) as [[pl rs]|] eqn:Ep; [|destruct Hr].
  cbn [snd] in Hr.
  pose proof (o1fks_kl_in _ _ _ _ Ep) as Hin_ap.
  assert (Hrows : In r (concat (map (fun p => snd (snd p)) ens))).
  { apply in_concat. exists rs. split; [|exact Hr].
    apply in_map_iff. exists (e, (pl, rs)). split; [reflexivity | exact Hin_ap]. }
  pose proof (o1fks_ens_en V_eq_dec En1_eq_dec En3_eq_dec T q Q ens Hens
    e pl rs r Hin_ap Hr) as Hena.
  pose proof (ecl_map_forall2 _ _ _ Hfks) as HF2.
  destruct (o1fks_lookup_combine (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) _ _ _ HF2
    r Hrows) as [lr [Hlr HPr]].
  pose proof (o1fks_kl_in _ _ _ _ Hk) as Hk_in.
  pose proof Hk as Hk'. rewrite o1fks_kl_assoc in Hk'.
  assert (Hkin : In k (map fst (filter (fun p => if En3_eq_dec (fst (snd p)) (er_en r)
                    then true else false) (sch_fks (q_dst Q))))).
  { apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
    apply filter_In. split; [rewrite (proj2 Hsd); exact Hk_in|].
    cbn [fst snd]. rewrite Hena.
    destruct (En3_eq_dec e e) as [_|n]; [reflexivity | exfalso; apply n; reflexivity]. }
  destruct (evf_map_key Fk3_eq_dec
    (fun k0 => E.eval_fk V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec
       Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Sk_eq_dec Q T A k0 r)
    _ _ HPr k Hkin) as [z [Hz Hal]].
  assert (Hlr' : key_lookup (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) r (evo_fks o)
    = Some lr) by (rewrite Hevo_fks; exact Hlr).
  exists z.
  assert (Hvw : vw_fk (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o) r k = Some z).
  { unfold ecl_out_view. cbn [vw_fk]. rewrite Hlr'.
    rewrite o1fks_kl_assoc. exact Hal. }
  split; [exact Hvw|].
  assert (Hk3 : assoc_lookup Fk3_eq_dec k (sch_fks (q_dst Q)) = Some (e, e'))
    by (rewrite (proj2 Hsd); exact Hk').
  destruct (evf_fk_decomp V_eq_dec Fk1_eq_dec Att1_eq_dec En3_eq_dec Fk3_eq_dec
    Sk_eq_dec Q T A k r z e e' Hz Hk3) as [t [bb [cells [Htr [Hbb [Hcells Hzc]]]]]].
  rewrite Hb' in Hbb. injection Hbb as <-.
  assert (Hmf : map fst cells = map fst (qb_from b')).
  { refine (fkcof_f2_fst _ _ _ _ Hcells).
    intros a p H. exact (proj1 H). }
  split.
  { exists cells. split; [exact Hzc | exact Hmf]. }
  intros v e'' b1 u img Hv Hb1 Hu Himg.
  destruct Hok1 as [_ [_ [_ [_ [_ [Hs1 Hn1]]]]]].
  destruct Hok2 as [_ [_ [_ [_ [_ [Hs2 Hn2]]]]]].
  destruct (fkcof_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
              ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec
              Q1 Q2 e' b2' ps'
              (fun e0 b0 H => conj (Hn1 e0 b0 H) (Hs1 e0 b0 H)) Hb2' Hps'
              (Hn2 e' b2' Hb2') (Hs2 e' b2' Hb2')) as [Hpsnd HK].
  apply in_map_iff in Hu as [[u0 s0] [Eu Hu0]]. cbn [fst] in Eu. subst u0.
  destruct (ecs_all_inl _ (Hs1 e'' b1 Hb1) (u, s0) Hu0) as [en0 Hs0].
  cbn [snd] in Hs0. subst s0.
  pose proof (proj2 (HK v e'' b1 Hv Hb1 u (inl en0)) Hu0) as Hpi.
  destruct (ecs_pos_fwd V Ty En1 nm V_eq_dec ps' Hpsnd v u (inl en0) Hpi)
    as [w [Hw Hfw]].
  assert (Hnames : NoDup (Spec.eval_query_comp.qc_names V nm (length ps'))).
  { unfold Spec.eval_query_comp.qc_names.
    apply ecs_nodup_map_inj; [exact Hinj | apply seq_NoDup]. }
  assert (Hiso_nd : NoDup (map snd (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps'))).
  { unfold Spec.eval_query_comp.qc_iso_of. rewrite map_rev. apply NoDup_rev.
    rewrite fkcof_map_snd_combine; [exact Hnames|].
    unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_map, length_seq.
    reflexivity. }
  assert (Hbwd : Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
                   (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') w = Some (v, u)).
  { apply fkcof_bwd_in; [exact Hiso_nd|]. exact (fkcof_fwd_in _ _ _ _ _ Hfw). }
  (* the clause *)
  unfold Spec.eval_query_comp.qc_fk_decl in Hdecl.
  rewrite Hps, Hps' in Hdecl.
  assert (Hpp : e = e' -> ps = ps').
  { intro E. subst e'. rewrite Hps in Hps'. injection Hps' as ->. reflexivity. }
  assert (Htabs : assoc_lookup En3_eq_dec e'
      [(e, Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps);
       (e', Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')]
      = Some (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')
    /\ assoc_lookup En3_eq_dec e
      [(e, Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps);
       (e', Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')]
      = Some (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps)).
  { split; simpl.
    - destruct (En3_eq_dec e' e) as [E|E].
      + rewrite (Hpp (eq_sym E)). reflexivity.
      + destruct (En3_eq_dec e' e') as [_|n]; [reflexivity | congruence].
    - destruct (En3_eq_dec e e) as [_|n]; [reflexivity | congruence]. }
  unfold Spec.eval_query_comp.qc_fk in Hdecl.
  destruct (q_fk_of Fk3_eq_dec Q2 k) as [h|] eqn:Hh; [|discriminate Hdecl].
  rewrite (proj1 Htabs) in Hdecl.
  rewrite (proj2 Htabs) in Hdecl.
  unfold Spec.eval_query_comp.qc_q2_block in Hdecl. rewrite Hb2' in Hdecl.
  cbv beta iota zeta in Hdecl.
  apply Proofs.eval_query_comp_core.qc_bind_inv in Hdecl as [[gs ss] [Hfold Hc]].
  injection Hc as Hc.
  destruct (fkcof_fold3 Hfold
    ltac:(intros s0 [w0 srt] s1 H; revert H; cbv beta; cbn [fst snd];
          destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
          [|intro H; discriminate H];
          intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
          destruct srt as [a|a]; injection H as <-; cbn [fst snd];
          [exists ([(w0, x)], []) | exists ([], [(w0, x)])];
          (split; [rewrite Hx; reflexivity | split; cbn [fst snd]; rewrite ?app_nil_r; reflexivity])))
    as [bs [HF Hgs]].
  lazymatch type of HF with Forall2 ?R _ _ => set (RR := R) in HF end.
  assert (HR1 : forall ws b, RR ws b -> fst b = [] \/ exists xv, fst b = [(fst ws, xv)]).
  { intros [w0 srt] bq H; unfold RR in H; revert H; cbv beta; cbn [fst snd];
    destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
    [|intro H; discriminate H];
    intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
    destruct srt as [a|a]; injection H as <-; cbn [fst snd];
    [right; eexists; reflexivity | left; reflexivity]. }
  assert (HR2 : forall ws b en, RR ws b -> snd ws = inl en -> exists xv, fst b = [(fst ws, xv)]).
  { intros [w0 srt] bq en H Hs; unfold RR in H; revert H; cbv beta; cbn [fst snd] in *;
    destruct (Spec.eval_query_comp.qc_iso_bwd V V_eq_dec (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) w0) as [[p1 p2]|] eqn:Hb0;
    [|intro H; discriminate H];
    intro H; apply Proofs.eval_query_comp_core.qc_bind_inv in H as [x [Hx H]];
    destruct srt as [a|a]; [injection H as <-; cbn [fst snd]; eexists; reflexivity | discriminate Hs]. }
  destruct (fkcof_assoc_h V_eq_dec RR HR1 HR2 _ bs HF
    (ecs_names_nodup V Ty En1 nm ps' Hinj) w en0 Hw) as [bw [x [HRb [Hfb Hasg]]]].
  assert (Hgx : assoc_lookup V_eq_dec w (qk_gens c) = Some x).
  { rewrite <- Hc. cbn [qk_gens]. cbn [fst] in Hgs. rewrite Hgs. exact Hasg. }
  assert (Ha2 : assoc_lookup V_eq_dec v (qb_from b2') = Some (inl e'')).
  { exact (ecs_lookup_in V_eq_dec v (inl e'') (qb_from b2') (Hn2 e' b2' Hb2') Hv). }
  assert (Hgi : assoc_lookup V_eq_dec v (qk_gens h) = Some img).
  { unfold q_fk_transform in Ht2. rewrite Hk', Hb2', Hb2, Hh in Ht2.
    injection Ht2 as <-. unfold tf_gen_img in Himg. cbn [tf_gens] in Himg. exact Himg. }
  unfold RR in HRb. cbv beta in HRb. cbn [fst snd] in HRb.
  change (Spec.eval_query_comp.st_iso V Ty En1 Sym Fk1 Att1 Obj (Spec.eval_query_comp.qc_st_of V Ty En1 Sym Fk1 Att1 Obj nm ps')) with (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') in HRb.
  rewrite Hbwd in HRb. rewrite Ha2, Hgi in HRb.
  lazymatch type of HRb with (match ?M with inl _ => _ | inr _ => _ end) = _ =>
    destruct M as [x1|er] eqn:Hqt end; [|discriminate HRb].
  injection HRb as <-. cbn [fst] in Hfb. inversion Hfb; subst x1. clear Hfb.
  exists w, x. split; [exact Hfw|]. split; [exact Hqt|].
  intros c0 Hev.
  unfold q_fk_transform in Htr. rewrite Hk3, Hb', Hb, Hqfk in Htr.
  injection Htr as <-.
  assert (Hwin : In w (map fst (qb_from b'))).
  { rewrite Hfrom'. apply in_map_iff. exists (w, inl en0). split; [reflexivity | exact Hw]. }
  destruct (ecl_pth_f2_in_l _ _ _ w Hcells Hwin) as [[pw pc] [Hpin [Hpf [u1 [Hu1 Hev1]]]]].
  cbn [fst snd] in Hpf, Hev1. subst pw.
  assert (Hgin : In w (map fst (qb_gens_of (qb_from b')))).
  { apply in_map_iff. exists (w, en0). split; [reflexivity|].
    apply ecs_gens_in. rewrite Hfrom'. exact Hw. }
  cbn [tf_src qb_frozen inst_gens tf_gens] in Hu1.
  rewrite (fkcof_ev_mem V_eq_dec _ _ Hgin) in Hu1.
  assert (Hux : u1 = x).
  { pose proof (eq_trans (eq_sym Hu1) Hgx) as E. injection E as E. exact E. }
  subst u1.
  rewrite Hev1 in Hev. injection Hev as <-.
  rewrite Hzc. cbn [E.er_cells].
  apply ecs_lookup_rev; [|exact Hpin].
  rewrite Hmf, Hfrom'. exact (ecs_names_nodup V Ty En1 nm ps' Hinj).
Qed.

Print Assumptions ecl_fkc_o_fk_proof.
