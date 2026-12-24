(* Step ecl_cv_F_sort of eval-comp-law (co-eval half). *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_term_type.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound Spec.base_saturate_correct Proofs.sigma_pw_trans_sort Proofs.eval_query_check.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.base_saturate Proofs.eval_comp_law_s_split.
Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".

Lemma cv_F_sort_bwd_in {V : Type} (dec : forall x y : V, {x = y} + {x <> y})
    (L : list ((V * V) * V)) p w :
  NoDup (map snd L) -> In (p, w) L ->
  Spec.eval_query_comp.qc_iso_bwd V dec L w = Some p.
Proof.
  induction L as [|[p' w'] L IH]; simpl; intros Hn Hi; [destruct Hi|].
  inversion Hn as [|? ? Hk Hn']; subst.
  destruct (dec w w') as [E|E].
  - destruct Hi as [Hi|Hi].
    + injection Hi as <- _. reflexivity.
    + exfalso. apply Hk. subst w'. apply in_map_iff. exists (p, w). split; [reflexivity|exact Hi].
  - apply IH; [exact Hn'|]. destruct Hi as [Hi|Hi]; [|exact Hi].
    injection Hi as <- <-. exfalso. apply E. reflexivity.
Qed.

Lemma cv_F_sort_map_snd_combine {A B : Type} (l : list A) (l' : list B) :
  length l = length l' -> map snd (combine l l') = l'.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] H; simpl in *;
    try discriminate; [reflexivity|].
  rewrite IH; [reflexivity | injection H as H; exact H].
Qed.

Lemma cv_F_sort_iso {V Ty En1 : Type} (nm : nat -> V)
    (dec : forall x y : V, {x = y} + {x <> y})
    (Hinj : forall i j, nm i = nm j -> i = j)
    (ps : list ((V * V) * (En1 + Ty))) w s :
  In (w, s) (Spec.eval_query_comp.qc_from_of V Ty En1 nm ps) ->
  exists p, In (p, s) ps /\
    Spec.eval_query_comp.qc_iso_bwd V dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w
      = Some p.
Proof.
  intro H. unfold Spec.eval_query_comp.qc_from_of in H.
  destruct (Proofs.eval_comp_law_s_split.ecs_nth_combine _ _ _ _ H) as [i [Hw Hs]].
  rewrite nth_error_map in Hs.
  destruct (nth_error ps i) as [[p s']|] eqn:Hi; [|discriminate].
  simpl in Hs. injection Hs as <-.
  exists p. split; [apply nth_error_In with i; exact Hi|].
  assert (Hlen : length (map fst ps) = length (Spec.eval_query_comp.qc_names V nm (length ps))).
  { unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_map, length_seq. reflexivity. }
  apply cv_F_sort_bwd_in.
  - unfold Spec.eval_query_comp.qc_iso_of. rewrite map_rev. apply NoDup_rev.
    rewrite cv_F_sort_map_snd_combine; [|exact Hlen].
    unfold Spec.eval_query_comp.qc_names.
    apply Proofs.eval_comp_law_s_split.ecs_nodup_map_inj; [exact Hinj | apply seq_NoDup].
  - unfold Spec.eval_query_comp.qc_iso_of. apply (proj1 (in_rev _ _)).
    apply (Proofs.eval_comp_law_s_split.ecs_in_combine_nth _ _ i); [|exact Hw].
    rewrite nth_error_map, Hi. reflexivity.
Qed.

Lemma cv_F_sort_struct
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (nm : nat -> V) (y : V)
    (ent1_cmp : V * En1 -> V * En1 -> comparison)
    (ent2_cmp : V * En2 -> V * En2 -> comparison)
    (entT_cmp : V * Ty -> V * Ty -> comparison)
    (hs_order : list V -> list V)
    (V_eq_dec : forall x z : V, {x = z} + {x <> z})
    (Ty_eq_dec : forall x z : Ty, {x = z} + {x <> z})
    (En2_eq_dec : forall x z : En2, {x = z} + {x <> z})
    (Sym_eq_dec : forall x z : Sym, {x = z} + {x <> z})
    (Fk2_eq_dec : forall x z : Fk2, {x = z} + {x <> z})
    (Att2_eq_dec : forall x z : Att2, {x = z} + {x <> z})
    (En3_eq_dec : forall x z : En3, {x = z} + {x <> z})
    (Fk3_eq_dec : forall x z : Fk3, {x = z} + {x <> z})
    (Att3_eq_dec : forall x z : Att3, {x = z} + {x <> z})
    (Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj)
    (Q : query V Ty En1 Sym Fk1 Att1 En3 Fk3 Att3 Obj)
    (Hinj : forall i j, nm i = nm j -> i = j)
    (HQC : Spec.eval_query_comp.query_comp java_tys obj_test nm y ent1_cmp ent2_cmp
      entT_cmp hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 = inl Q)
    (Hs1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b -> qb_sks_of (qb_from b) = [])
    (Hn1 : forall e b, q_block_of En2_eq_dec Q1 e = Some b -> NoDup (map fst (qb_from b)))
    (Hs2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b -> qb_sks_of (qb_from b) = [])
    (Hn2 : forall e b, q_block_of En3_eq_dec Q2 e = Some b -> NoDup (map fst (qb_from b)))
    (t : En3) (b : q_block V Ty En1 Sym Fk1 Att1 Obj) (w : V) (en : En1) :
  q_block_of En3_eq_dec Q t = Some b ->
  In (w, en) (qb_gens_of (qb_from b)) ->
  exists ps b2 v2 v1 e' b1,
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 t = inl ps /\
    Spec.eval_query_comp.qc_iso_bwd V V_eq_dec
      (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) w = Some (v2, v1) /\
    q_block_of En3_eq_dec Q2 t = Some b2 /\
    In (v2, e') (qb_gens_of (qb_from b2)) /\
    q_block_of En2_eq_dec Q1 e' = Some b1 /\
    In (v1, en) (qb_gens_of (qb_from b1)).
Proof.
  intros Hb Hw.
  pose proof (Proofs.eval_query_comp_decl.query_comp_blocks_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Q1 Q2 Q t b HQC Hb) as Hd.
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
  injection Hd as <-.
  unfold Spec.eval_query_comp.qc_q2_block in G2.
  match type of G2 with
  | (match ?m with _ => _ end) = _ =>
      destruct m as [c|] eqn:Gq2; [|discriminate]
  end.
  injection G2 as <-.
  cbn [qb_from] in Hw.
  apply Proofs.eval_comp_law_s_split.ecs_gens_in in Hw.
  destruct (cv_F_sort_iso nm V_eq_dec Hinj ps w (inl en) Hw) as [[v2 v1] [Hps Hbw]].
  destruct (Proofs.eval_comp_law_s_split.ecs_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2
    En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec
    En3_eq_dec Q1 Q2 t c ps Gq2 G3 (Hn2 _ _ Gq2) (Hs2 _ _ Gq2))
    as (gbs & Hpsg & _ & Hgb & _).
  unfold Proofs.eval_query_comp_decl.qcd_psA in Hpsg.
  rewrite Hpsg in Hps.
  apply Proofs.eval_comp_law_s_split.ecs_psA_in in Hps.
  destruct Hps as [[[v2' e'] b1] [Hpb [Hv Hin]]].
  simpl in Hv, Hin. subst v2'.
  destruct (Hgb _ Hpb) as [Hq1 Hfr]. simpl in Hq1, Hfr.
  exists ps, c, v2, v1, e', b1.
  repeat split; try assumption.
  - apply Proofs.eval_comp_law_s_split.ecs_gens_in. exact Hfr.
  - apply Proofs.eval_comp_law_s_split.ecs_gens_in.
    eapply Permutation_in; [|exact Hin].
    apply Proofs.eval_comp_law_s_split.ecs_q1_vars_perm.
    + exact (Hn1 _ _ Hq1).
    + exact (Hs1 _ _ Hq1).
Qed.

Section CvFSortOkPres.
  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_F_sort_ok_pres o d fuel order reduction require fast XJ XQ
      (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok (Spec.eval_coeval.cv_out_pres out).
  Proof.
    unfold Spec.eval_coeval.coeval_tables.
    destruct (Spec.eval_coeval_check.coeval_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                XJ XQ JS JT JA Q) as [h t|t h|[P|e]] eqn:HCK;
      try (intro H; discriminate H).
    intro H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [Spec.eval_coeval.cv_out_pres].
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [if ?x then _ else _] =>
              destruct x; try discriminate HCK end).
    injection HCK as HP. exact HP.
  Qed.
End CvFSortOkPres.

Arguments cv_F_sort_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.


Lemma cv_F_sort_kl {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros Hn Hi; [destruct Hi|].
  inversion Hn as [|? ? Hk Hn']; subst.
  destruct (dec k k') as [E|E].
  - subst k'. destruct Hi as [Hi|Hi].
    + injection Hi as <-. reflexivity.
    + exfalso. apply Hk. apply in_map_iff. exists (k, v). split; [reflexivity|exact Hi].
  - apply IH; [exact Hn'|]. destruct Hi as [Hi|Hi]; [|exact Hi].
    injection Hi as <- <-. exfalso. apply E. reflexivity.
Qed.

Lemma cv_F_sort_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  In (k, v) l -> (forall v', In (k, v') l -> v' = v) ->
  Spec.base_term_type.assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros Hi Hu; [destruct Hi|].
  destruct (dec k k') as [E|E].
  - subst k'. f_equal. apply Hu. left. reflexivity.
  - apply IH.
    + destruct Hi as [Hi|Hi]; [|exact Hi]. injection Hi as <- <-. exfalso. apply E. reflexivity.
    + intros v'' Hv. apply Hu. right. exact Hv.
Qed.

Lemma cv_F_sort_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en r :
  In (x, (en, r)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en, rows_of. apply in_map_iff.
  exists (x, r). split; [reflexivity|]. apply in_map_iff.
  exists (x, (en, r)). split; [reflexivity|]. apply filter_In. split; [exact H|].
  simpl. destruct (En_eq_dec en en) as [|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma cv_F_sort_en_gen {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gend : forall x y : Gen, {x = y} + {x <> y})
    (Skd : forall x y : Sk, {x = y} + {x <> y})
    (Objd : forall x y : Obj, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) g e :
  Spec.base_term_type.assoc_lookup Gend g (inst_gens P) = Some e ->
  Spec.base_saturate_correct.pres_en_term Vd Tyd Symd Fkd Attd Gend Skd Objd End P e (t_gen g).
Proof.
  intro H. unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of,
    Spec.base_saturate_correct.col_theory.
  cbn [Spec.base_decide_cong.kb_sort].
  rewrite Proofs.sigma_pw_trans_sort.ks_gen.
  assert (Eg' : Spec.base_term_type.assoc_lookup Gend g (col_gens (inst_collage P)) = Some e)
    by exact H.
  rewrite Eg'. reflexivity.
Qed.

Lemma cv_F_sort_uniq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (L : list ((V * nat * En2) * En1))
    (Hin : forall g en, In (g, en) L -> exists v j t b, g = (v, j, t) /\
        q_block_of En2_eq_dec Q t = Some b /\ In (v, en) (qb_gens_of (qb_from b)))
    (Hn : forall t b, q_block_of En2_eq_dec Q t = Some b -> NoDup (map fst (qb_from b)))
    g e1 e2 : In (g, e1) L -> In (g, e2) L -> e1 = e2.
Proof.
  intros H1 H2.
  destruct (Hin _ _ H1) as (v & j & t & b & E & Hb & Hg).
  destruct (Hin _ _ H2) as (v' & j' & t' & b' & E' & Hb' & Hg').
  rewrite E in E'. injection E' as <- <- <-.
  rewrite Hb in Hb'. injection Hb' as <-.
  apply Proofs.eval_comp_law_s_split.ecs_gens_in in Hg.
  apply Proofs.eval_comp_law_s_split.ecs_gens_in in Hg'.
  pose proof (Proofs.eval_comp_law_s_split.ecs_in_nodup_eq _ _ _ _ (Hn _ _ Hb) Hg Hg') as H.
  injection H as H. exact H.
Qed.

Theorem ecl_cv_F_sort_proof : ecl_cv_F_sort.
Proof.
  unfold ecl_cv_F_sort.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx.
  cbv zeta.
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hsrc & Hnm & Hqok1 & Hqok2 & Hqc & Hts1 & Hts2 & Hts3 & Hsks
    & Hsch & Hinst & Hdc & Hd2 & Hd1 & Hcoc & Hco2 & Hco1).
  destruct Hqok1 as (_ & _ & _ & _ & _ & Hs1 & Hn1).
  destruct Hqok2 as (_ & _ & _ & _ & Hchk2 & Hs2 & Hn2).
  pose proof (cv_F_sort_ok_pres o dc fuel orderc reduction require fast XJc XQc
    (inst_sch IJ) JT JA Q oc Hcoc) as HPc.
  pose proof (cv_F_sort_ok_pres o d2 fuel order2 reduction require fast XJ2 XQ2
    (inst_sch IJ) JT JA Q2 o2 Hco2) as HP2.
  pose proof (cv_F_sort_ok_pres o d1 fuel order1 reduction require fast XJ1 XQ1
    (inst_sch (Spec.eval_coeval.cv_out_pres o2))
    (Spec.eval_coeval.cv_out_tables o2) (Spec.eval_coeval.cv_out_talg o2) Q1 o1 Hco1) as HP1.
  pose proof (Proofs.eval_coeval_sat_presents.eval_coeval_sat_presents_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Sk_eq_dec Obj_eq_dec
    o d2 fuel order2 reduction require fast XJ2 XQ2 (inst_sch IJ) JT JA Q2 o2
    Hd2 Hco2) as SP2.
  cbv zeta in SP2.
  destruct SP2 as (SP2a & _ & _ & _ & _ & SP2g).
  intros g en Hg.
  destruct g as [[w j3] t3].
  destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ HPc _ _ Hg) as (v & j & t & b & E & Ht & Hj & Hb & Hw).
  injection E as <- <- <-.
  destruct (cv_F_sort_struct java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    En3_eq_dec Fk3_eq_dec Att3_eq_dec Q1 Q2 Q Hnm Hqc Hs1 Hn1 Hs2 Hn2 t3 b w en Hb Hw)
    as (ps & b2 & v2 & v1 & e' & b1 & Hbp & Hbw & Hb2 & Hg2 & Hb1 & Hg1).
  assert (Hg2in : In ((v2, j3, t3), e') (inst_gens (Spec.eval_coeval.cv_out_pres o2))).
  { exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 v2 j3 t3 b2 e' Ht Hj Hb2 Hg2). }
  assert (Hu2 : forall g0 e1 e2, In (g0, e1) (inst_gens (Spec.eval_coeval.cv_out_pres o2)) ->
                  In (g0, e2) (inst_gens (Spec.eval_coeval.cv_out_pres o2)) -> e1 = e2).
  { eapply cv_F_sort_uniq with (Q := Q2); [|exact Hn2].
    intros g0 en0 H0.
    destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2 _ _ H0)
      as (v0 & j0 & t0 & b0 & E0 & _ & _ & Hb0 & Hg0).
    exists v0, j0, t0, b0. auto. }
  assert (Hen2 : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
                   Fk2_eq_dec Att2_eq_dec
                   (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En3_eq_dec)
                   (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En3_eq_dec Sk_eq_dec Att3_eq_dec)
                   Obj_eq_dec En2_eq_dec (Spec.eval_coeval.cv_out_pres o2) e'
                   (t_gen (v2, j3, t3))).
  { apply cv_F_sort_en_gen. apply cv_F_sort_assoc; [exact Hg2in|].
    intros e2 H2. exact (Hu2 _ _ _ H2 Hg2in). }
  destruct (SP2g _ _ Hen2) as (x & r & Hsg & Hrow & _).
  pose proof (cv_F_sort_kl Nat.eq_dec _ x (e', r) SP2a Hrow) as Hkl.
  unfold ecl_cv_F. rewrite Hbp. cbv iota. rewrite Hbw. cbv iota.
  rewrite Hsg. cbv iota. rewrite Hkl. cbv iota.
  assert (He' : In e' (sch_ens (inst_sch (Spec.eval_coeval.cv_out_pres o2)))).
  { rewrite (Proofs.eval_coeval_chain_pres.cep_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP2).
    destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2
      En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec
      Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel
      fk_dv2 false Q2 (or_introl Hchk2)) as (_ & Hsorted & _).
    exact (proj1 (Hsorted _ _ Hb2) v2 e' Hg2). }
  assert (Hg1in : In ((v1, x, e'), en) (inst_gens (Spec.eval_coeval.cv_out_pres o1))).
  { exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 v1 x e' b1 en He'
      (cv_F_sort_sat_en En2_eq_dec _ x e' r Hrow) Hb1 Hg1). }
  assert (Hu1 : forall g0 e1 e2, In (g0, e1) (inst_gens (Spec.eval_coeval.cv_out_pres o1)) ->
                  In (g0, e2) (inst_gens (Spec.eval_coeval.cv_out_pres o1)) -> e1 = e2).
  { eapply cv_F_sort_uniq with (Q := Q1); [|exact Hn1].
    intros g0 en0 H0.
    destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP1 _ _ H0)
      as (v0 & j0 & t0 & b0 & E0 & _ & _ & Hb0 & Hg0).
    exists v0, j0, t0, b0. auto. }
  apply cv_F_sort_en_gen. apply cv_F_sort_assoc; [exact Hg1in|].
  intros e2 H2. exact (Hu1 _ _ _ H2 Hg1in).
Qed.

Print Assumptions ecl_cv_F_sort_proof.
