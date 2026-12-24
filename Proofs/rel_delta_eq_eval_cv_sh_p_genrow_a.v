(* Helpers for rdec_sh_p_genrow (Proofs/rel_delta_eq_eval_cv_sh_iface.v):
   numbering lookups, first-entry lists, the one-step shift on path
   terms, and the shift-respects-rows fact on y(t) (after yb_main of
   Proofs/ytab_nf_compose_b.v). *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.base_transform
  Spec.pi_repr.
From CqlCoq Require Spec.pi_inst Spec.pi_coquery Spec.prov_eq_transform_cong
  Spec.delta_inst.
From CqlCoq Require Proofs.base_saturate_correct Proofs.pi_repr
  Proofs.prov_eq_transform_cong Proofs.ytab_nf_compose_b Proofs.pi_coquery.

Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ---- numbering ---- *)

Lemma pga_numbered_ge {A : Type} (l : list A) : forall n m a,
  In (m, a) (Spec.pi_coquery.cq_numbered n l) -> n <= m.
Proof.
  induction l as [|x l IH]; intros n m a H; [destruct H|].
  unfold Spec.pi_coquery.cq_numbered in H. cbn [length seq combine] in H.
  destruct H as [E|H]; [injection E as -> _; lia|].
  specialize (IH (S n) m a H). lia.
Qed.

Lemma pga_numbered_in {A : Type} (l : list A) : forall n m a,
  In (m, a) (Spec.pi_coquery.cq_numbered n l) -> In a l.
Proof.
  intros n m a H. apply (in_map snd) in H.
  rewrite Proofs.pi_coquery.cq_numbered_snd in H. exact H.
Qed.

Lemma pga_index_of_numbered {En1 : Type} (D : forall x y : En1, {x = y} + {x <> y})
    (l : list (Spec.delta_inst.delta_row En1 * En1)) : forall n m r en,
  NoDup (map fst l) ->
  In (m, (r, en)) (Spec.pi_coquery.cq_numbered n l) ->
  Spec.pi_coquery.cq_index_row En1 D r l n = Some m.
Proof.
  induction l as [|[r' en'] l IH]; intros n m r en Hnd H; [destruct H|].
  unfold Spec.pi_coquery.cq_numbered in H. cbn [length seq combine] in H.
  cbn [Spec.pi_coquery.cq_index_row].
  cbn [map fst] in Hnd. apply NoDup_cons_iff in Hnd as [Hn Hnd].
  destruct H as [E|H].
  - injection E as -> -> ->.
    destruct (Spec.delta_inst.delta_row_eq_dec D r r) as [_|N]; [reflexivity|congruence].
  - destruct (Spec.delta_inst.delta_row_eq_dec D r r') as [->|N].
    + exfalso. apply Hn. apply (pga_numbered_in l (S n) m) in H.
      apply (in_map fst) in H. exact H.
    + exact (IH (S n) m r en Hnd H).
Qed.

Lemma pga_index_unique {En1 : Type} (D : forall x y : En1, {x = y} + {x <> y})
    (l : list (Spec.delta_inst.delta_row En1 * En1)) : forall n m r,
  Spec.pi_coquery.cq_index_row En1 D r l n = Some m ->
  exists en, In (m, (r, en)) (Spec.pi_coquery.cq_numbered n l).
Proof.
  induction l as [|[r' en'] l IH]; intros n m r H; [discriminate H|].
  cbn [Spec.pi_coquery.cq_index_row] in H.
  unfold Spec.pi_coquery.cq_numbered. cbn [length seq combine].
  destruct (Spec.delta_inst.delta_row_eq_dec D r r') as [->|N].
  - injection H as <-. exists en'. left. reflexivity.
  - destruct (IH (S n) m r H) as [en Hen]. exists en. right. exact Hen.
Qed.

Section CqMap.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

Lemma pga_assoc_numbered {A B : Type} (Vd : forall x y : V, {x = y} + {x <> y})
    (gen_name : nat -> V) (Hg : forall n m, gen_name n = gen_name m -> n = m)
    (f : nat * A -> Spec.pi_coquery.cq_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj (V * B))
    (Hf : forall nr y, f nr = Spec.pi_coquery.cq_ok y -> fst y = gen_name (fst nr)) :
  forall (l : list A) n gens m a,
  Spec.pi_coquery.cq_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj f
    (Spec.pi_coquery.cq_numbered n l) = Spec.pi_coquery.cq_ok gens ->
  In (m, a) (Spec.pi_coquery.cq_numbered n l) ->
  exists y, f (m, a) = Spec.pi_coquery.cq_ok y /\
    assoc_lookup Vd (gen_name m) gens = Some (snd y).
Proof.
  induction l as [|a0 l IH]; intros n gens m a H Hin; [destruct Hin|].
  unfold Spec.pi_coquery.cq_numbered in H, Hin. cbn [length seq combine] in H, Hin.
  cbn [Spec.pi_coquery.cq_map] in H.
  apply Proofs.pi_coquery.bind_inv in H as [y0 [Hy0 H]].
  apply Proofs.pi_coquery.bind_inv in H as [ys [Hys H]].
  injection H as <-.
  pose proof (Hf _ _ Hy0) as E0. destruct y0 as [v0 b0]. cbn in E0. subst v0.
  destruct Hin as [E|Hin].
  - injection E as -> ->. exists (gen_name m, b0). split; [exact Hy0|].
    cbn. destruct (Vd (gen_name m) (gen_name m)) as [_|N]; [reflexivity|congruence].
  - pose proof (pga_numbered_ge l (S n) m a Hin) as Hge.
    destruct (IH (S n) ys m a Hys Hin) as [y [Hy Hl]].
    exists y. split; [exact Hy|]. cbn.
    destruct (Vd (gen_name m) (gen_name n)) as [E|_]; [apply Hg in E; lia|exact Hl].
Qed.

End CqMap.

(* ---- first entries ---- *)

Lemma pga_first_lookup {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y}) :
  forall (l : list (K * X)) seen b,
  In b (Spec.pi_coquery.cq_first_go Kd fst seen l) ->
  key_lookup Kd (fst b) l = Some (snd b).
Proof.
  induction l as [|[k0 x0] l IH]; intros seen b H; [destruct H|].
  cbn [Spec.pi_coquery.cq_first_go] in H. cbn [key_lookup].
  destruct (existsb _ seen) eqn:Hs.
  - pose proof (Proofs.pi_coquery.first_go_not_seen Kd fst l seen b H) as Hn.
    destruct (Kd (fst b) k0) as [E|_]; [|exact (IH seen b H)].
    exfalso. apply Hn. rewrite E.
    exact (proj1 (Proofs.pi_coquery.existsb_key_in Kd _ _) Hs).
  - destruct H as [E|H].
    + subst b. cbn. destruct (Kd k0 k0) as [_|N]; [reflexivity|congruence].
    + pose proof (Proofs.pi_coquery.first_go_not_seen Kd fst l _ b H) as Hn.
      destruct (Kd (fst b) k0) as [E|_]; [|exact (IH _ b H)].
      exfalso. apply Hn. left. cbn. congruence.
Qed.

(* ---- the shift of a path term ---- *)

Lemma pga_shift0 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type} (k : Fk2) :
  forall q : list Fk2,
  Spec.pi_coquery.cq_shift0 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj k
    (fk_path q (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt))
  = Spec.pi_coquery.cq_ok (fk_path (k :: q) (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt)).
Proof.
  intro q. induction q as [|k' q IH] using rev_ind.
  - reflexivity.
  - rewrite Proofs.pi_repr.pr_fk_path_snoc. cbn [Spec.pi_coquery.cq_shift0].
    rewrite IH. cbn [Spec.pi_coquery.cq_bind].
    change (k :: q ++ [k']) with ((k :: q) ++ [k']).
    rewrite Proofs.pi_repr.pr_fk_path_snoc. reflexivity.
Qed.

(* ---- one step along a foreign key, read in y(t) ---- *)

Section FC.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
Local Abbreviation COL := (collage V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation ed := empty_set_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

Variable d : decider V Ty En Sym Fk Att unit Empty_set Obj COL.
Variable fuel : nat.
Hypothesis Hd : forall (Z : COL) (q : question_fn V Ty En Sym Fk Att unit Empty_set Obj),
  d fuel Z = built_ok q ->
  answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
    Obj_eq_dec En_eq_dec (col_theory Z) q.

Lemma pga_presents (S : SCH) (t : En) (YT : TAB) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
    Obj_eq_dec En_eq_dec (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t) YT.
Proof.
  intro HT.
  apply (Proofs.ytab_nf_compose_b.yb_presents V Ty En Sym Fk Att Obj V_eq_dec
           Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel
           S t YT HT).
  intros Z q _ Hq. exact (Hd Z q Hq).
Qed.

Lemma pga_fc (S : SCH) (t t1 te : En) (YT YT1 : TAB) (k : Fk) (p : list Fk)
    (x2 : nat) (rep : TM) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t1 = rr_ok YT1 ->
  key_lookup Fk_eq_dec k (sch_fks S) = Some (t, t1) ->
  fk_path_end En_eq_dec Fk_eq_dec S t1 p = Some te ->
  talg_nf Fk_eq_dec ud YT1 (fk_path p gen) = Some x2 ->
  sat_repr YT1 x2 = Some rep ->
  exists q, rep = fk_path q gen /\
    talg_nf Fk_eq_dec ud YT (fk_path (k :: q) gen)
    = talg_nf Fk_eq_dec ud YT (fk_path (k :: p) gen).
Proof.
  intros HT HT1 Hk Hp Hx2 Hrep.
  assert (Hk1 : fk_path_end En_eq_dec Fk_eq_dec S t [k] = Some t1).
  { cbn [fk_path_end]. rewrite Hk.
    destruct (En_eq_dec t t) as [_|N]; [reflexivity|exfalso; apply N; reflexivity]. }
  pose proof (pga_presents S t1 YT1 HT1) as SP1.
  pose proof (pga_presents S t YT HT) as SP.
  destruct SP1 as [ND1 [_ [Tm1 [_ _]]]].
  destruct (Tm1 te (fk_path p gen)
              (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                 S t1 p te Hp))
    as [x' [r [Hx [Hinr Hpr]]]].
  rewrite <- (Proofs.ytab_nf_compose_b.yb_nf V Ty En Sym Fk Att Obj Fk_eq_dec) in Hx.
  rewrite Hx2 in Hx. injection Hx as <-.
  assert (Er : sat_repr YT1 x2 = Some r).
  { unfold sat_repr.
    rewrite (Proofs.ytab_nf_compose_b.yb_kl_in _ _ _ ND1 Hinr). reflexivity. }
  rewrite Er in Hrep. injection Hrep as <-.
  destruct (Proofs.ytab_nf_compose_b.yb_path_row V Ty En Sym Fk Att Obj Fk_eq_dec
              En_eq_dec d fuel S t1 YT1 x2 te r HT1 Hinr) as [q [-> Hq]].
  exists q. split; [reflexivity|].
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof V Ty En Sym
              Fk Att unit Empty_set unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec ud ed ud ed Obj_eq_dec En_eq_dec
              (Proofs.ytab_nf_compose_b.yb_tf V Ty En Sym Fk Att Obj S t t1 [k])
              eq_refl
              (Proofs.ytab_nf_compose_b.yb_tf_valid V Ty En Sym Fk Att Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                 S t t1 [k] Hk1)
              _ _ Hpr) as [u [u' [Hu [Hu' Huu]]]].
  rewrite Proofs.ytab_nf_compose_b.yb_tf_apply in Hu, Hu'.
  injection Hu as <-. injection Hu' as <-.
  cbn [Proofs.ytab_nf_compose_b.yb_tf tf_dst app] in Huu.
  assert (HL : fk_path_end En_eq_dec Fk_eq_dec S t (k :: q) = Some te).
  { change (k :: q) with ([k] ++ q).
    rewrite Proofs.ytab_nf_compose_b.yb_fpe_app, Hk1. exact Hq. }
  assert (HR : fk_path_end En_eq_dec Fk_eq_dec S t (k :: p) = Some te).
  { change (k :: p) with ([k] ++ p).
    rewrite Proofs.ytab_nf_compose_b.yb_fpe_app, Hk1. exact Hp. }
  destruct SP as [_ [_ [Tt [Dist _]]]].
  destruct (Tt te _ (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                 S t _ te HL)) as [x1 [r1 [Hx1 [Hin1 Hp1]]]].
  destruct (Tt te _ (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                 S t _ te HR)) as [x3 [r3 [Hx3 [Hin3 Hp3]]]].
  assert (E13 : x1 = x3).
  { apply (Dist x1 x3 te te r1 r3 Hin1 Hin3).
    unfold pres_provable in *.
    eapply pv_trans; [apply pv_symm; exact Hp1|].
    eapply pv_trans; [apply pv_symm; exact Huu|exact Hp3]. }
  rewrite <- (Proofs.ytab_nf_compose_b.yb_nf V Ty En Sym Fk Att Obj Fk_eq_dec) in Hx1, Hx3.
  rewrite Hx1, Hx3, E13. reflexivity.
Qed.

Lemma pga_nf_row (S : SCH) (t1 te : En) (YT1 : TAB) (p : list Fk) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t1 = rr_ok YT1 ->
  fk_path_end En_eq_dec Fk_eq_dec S t1 p = Some te ->
  exists x2, talg_nf Fk_eq_dec ud YT1 (fk_path p gen) = Some x2 /\
    In x2 (sat_en En_eq_dec YT1 te).
Proof.
  intros HT Hp.
  destruct (pga_presents S t1 YT1 HT) as [_ [_ [Tm _]]].
  destruct (Tm te (fk_path p gen)
              (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                 S t1 p te Hp))
    as [x' [r [Hx [Hin _]]]].
  exists x'. split.
  - rewrite (Proofs.ytab_nf_compose_b.yb_nf V Ty En Sym Fk Att Obj Fk_eq_dec). exact Hx.
  - unfold sat_en, rows_of. apply in_map_iff. exists (x', r). split; [reflexivity|].
    apply in_map_iff. exists (x', (te, r)). split; [reflexivity|].
    apply filter_In. split; [exact Hin|]. cbn.
    destruct (En_eq_dec te te) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
Qed.

Lemma pga_row_path (S : SCH) (t te : En) (YT : TAB) (x : nat) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  In x (sat_en En_eq_dec YT te) ->
  exists p, fk_path_end En_eq_dec Fk_eq_dec S t p = Some te /\
    talg_nf Fk_eq_dec ud YT (fk_path p gen) = Some x.
Proof.
  intros HT Hx. unfold sat_en, rows_of in Hx.
  apply in_map_iff in Hx as [[x0 r] [E Hx]]. cbn in E. subst x0.
  apply in_map_iff in Hx as [[x1 [en r1]] [E Hx]]. cbn in E. injection E as -> ->.
  apply filter_In in Hx as [Hx Hf]. cbn in Hf.
  destruct (En_eq_dec en te) as [->|_]; [|discriminate Hf].
  destruct (Proofs.ytab_nf_compose_b.yb_path_row V Ty En Sym Fk Att Obj Fk_eq_dec
              En_eq_dec d fuel S t YT x te r HT Hx) as [p [-> Hp]].
  exists p. split; [exact Hp|].
  destruct (pga_presents S t YT HT) as [_ [_ [Tm [Dist _]]]].
  destruct (Tm te _ (Proofs.ytab_nf_compose_b.yb_sort V Ty En Sym Fk Att Obj V_eq_dec
                 Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec
                 S t p te Hp)) as [x' [r' [Hx' [Hin' Hpr]]]].
  rewrite (Proofs.ytab_nf_compose_b.yb_nf V Ty En Sym Fk Att Obj Fk_eq_dec), Hx'.
  f_equal. symmetry. exact (Dist x x' te te _ r' Hx Hin' Hpr).
Qed.

End FC.
