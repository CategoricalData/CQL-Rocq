(* Proofs for pi-universal-nodup, step pun_step_onto_HRG.
   Part 1: the first row of y(t)'s tables is (0, (en, t_gen g)) and the
   first nfs entry is (t_gen g, 0) (an invariant over the saturation loop,
   in the style of Proofs.pi_repr's PathInv). *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.pi_repr
  Proofs.base_saturate.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_repr
  Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_s04 Proofs.base_saturate_correct
  Proofs.base_inst_model_sound_lookup Proofs.pi_values_complete Proofs.base_term_type
  Proofs.pi_fk_path_comp_reduce Proofs.delta_functor Proofs.delta_inst_valid
  Proofs.ent_conserv_lits Proofs.declare_monotone Spec.base_decide_cong.
Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section FirstRow.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Variable S : schema V Ty En Sym Fk Att Obj.
Variable g : Gen.
Variable en0 : En.

Definition Pre (st : SS) : Prop :=
  exists l1 l2, st_rows st = (0, (en0, t_gen g)) :: l1 /\
                st_nfs st = (t_gen g, 0) :: l2.
Definition Emp (st : SS) : Prop :=
  st_rows st = [] /\ st_nfs st = [] /\ st_fresh st = 0.
Definition Qi (st : SS) : Prop := Pre st \/ Emp st.
Definition Okk (en : En) (t : TM) (st : SS) : Prop :=
  Pre st \/ (Emp st /\ en = en0 /\ t = t_gen g).

Lemma nf0_fr (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  (Pre st -> Pre st') /\ (Emp st -> st' = st).
Proof.
  rewrite nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|] eqn:EL.
  - intro H. inversion H; subst. split; auto.
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w] eqn:ES;
      intro H; try discriminate H; inversion H; subst.
    + split; [|intros (Hr & _ & _); rewrite Hr in ES;
        unfold rows_of, scan_ref in ES; cbn in ES; discriminate ES ].
      intros (l1 & l2 & R & N). exists l1, (l2 ++ [(t, x)]).
      cbn [st_rows st_nfs]. rewrite R, N. split; reflexivity.
    + split; auto.
Qed.

Lemma emp_nf0 (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  Emp st -> o = None.
Proof.
  rewrite nf0_unfold. intros H (R & N & F).
  rewrite N in H. cbn [nfs_lookup] in H. rewrite R in H.
  cbn in H. unfold rows_of in H. cbn in H. 
  inversion H; subst. reflexivity.
Qed.

Lemma nf0_rows_fr (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  st_rows st' = st_rows st /\ st_fresh st' = st_fresh st.
Proof.
  rewrite nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|] eqn:EL.
  - intro H. inversion H; subst. split; reflexivity.
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w];
      intro H; try discriminate H; inversion H; subst; split; reflexivity.
Qed.

Definition AddF (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st en t = run_ok (st', b) ->
    Okk en t st -> Pre st'.

Lemma go_fr (q : QF) (n' : nat) (IH : AddF q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n' t fs st acc = run_ok (st3, m) ->
    Pre st -> Pre st3.
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H HP.
  - rewrite go_nil in H. inversion H; subst. exact HP.
  - rewrite go_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (IH st e (t_fk fk t) st1 b Ea (or_introl HP)) as HP1.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    pose proof (nf0_fr _ _ _ _ _ _ Enf) as (F1 & _).
    exact (IHfs st2 ((fk, y) :: acc) st3 m H (F1 HP1)).
Qed.

Lemma add_fr (q : QF) : forall n, AddF q n.
Proof.
  induction n as [|n' IH]; unfold AddF; intros st en t st' b H Ht.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    assert (Ht' : Okk en t (dec1 st k)).
    { destruct Ht as [(l1 & l2 & R & N)|[(R & N & F) [E1 E2]]];
        [left; exists l1, l2; split; assumption
        |right; split; [unfold Emp; cbn [dec1 st_rows st_nfs st_fresh]; auto|auto]]. }
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + inversion H; subst st' b.
      destruct Ht' as [HP|(HE & _)].
      * exact ((proj1 (nf0_fr _ _ _ _ _ _ E1)) HP).
      * exfalso. pose proof (emp_nf0 _ _ _ _ _ _ E1 HE). discriminate.
    + revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n' t
                  (fks_from En_eq_dec Fk_eq_dec S en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst st' b.
      assert (HPn : Pre (newst st1 en t)).
      { destruct Ht' as [HP|(HE & E1' & E2')].
        - destruct ((proj1 (nf0_fr _ _ _ _ _ _ E1)) HP) as (l1 & l2 & R & N).
          exists (l1 ++ [(st_fresh st1, (en, t))]), (l2 ++ [(t, st_fresh st1)]).
          unfold newst. cbn [st_rows st_nfs]. rewrite R, N. split; reflexivity.
        - pose proof (proj2 (nf0_fr _ _ _ _ _ _ E1)) as F1.
          pose proof (proj1 (nf0_fr _ _ _ _ _ _ E1)) as _.
          pose proof (nf0_rows_fr _ _ _ _ _ _ E1) as (R1 & F1').
          pose proof (nf0_fr _ _ _ _ _ _ E1) as (_ & HEq).
          rewrite (HEq HE). subst en t.
          destruct HE as (R & N & F). cbn [dec1 st_rows st_nfs st_fresh] in R, N, F.
          exists [], []. unfold newst. cbn [st_rows st_nfs st_fresh].
          rewrite (HEq (conj R (conj N F))) in *.
          cbn [dec1 st_rows st_nfs st_fresh]. rewrite R, N, F. split; reflexivity. }
      pose proof (go_fr q n' IH t _ _ _ _ _ E3 HPn) as HP3.
      destruct HP3 as (l1 & l2 & R & N). exists l1, l2.
      unfold finst. cbn [st_rows st_nfs]. split; assumption.
Qed.

Lemma lg_fr (q : QF) (n : nat) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n gs st ch = run_ok (st', ch') ->
    Pre st -> Pre st'.
Proof.
  intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros st ch st' ch' H HP.
  - rewrite lg_nil in H. inversion H; subst. exact HP.
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st e0 (t_gen g0))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (IHgs st1 (orb ch b) st' ch' H (add_fr q n st e0 (t_gen g0) st1 b Ea (or_introl HP))).
Qed.

Lemma lg_first (q : QF) (n : nat) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n ((g, en0) :: gs) st ch = run_ok (st', ch') ->
    Qi st -> Pre st'.
Proof.
  intros gs st ch st' ch' H HQ.
  rewrite lg_cons in H. revert H.
  destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st en0 (t_gen g))
    as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
  assert (HO : Okk en0 (t_gen g) st).
  { destruct HQ as [HP|HE]; [left; exact HP|right; split; [exact HE|split; reflexivity]]. }
  exact (lg_fr q n gs st1 (orb ch b) st' ch' H (add_fr q n st en0 (t_gen g) st1 b Ea HO)).
Qed.

Lemma lr_fr (q : QF) (n : nat) (fk : Fk) (e2 : En) :
  forall rs (st : SS) ch st' ch',
    lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fk e2 rs st ch = run_ok (st', ch') ->
    Pre st -> Pre st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H HP.
  - rewrite lr_nil in H. inversion H; subst. exact HP.
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (IHrs st1 (orb ch b) st' ch' H (add_fr q n st e2 (t_fk fk r) st1 b Ea (or_introl HP))).
Qed.

Lemma lf_fr (q : QF) (n : nat) :
  forall fs (st : SS) ch st' ch',
    lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fs st ch = run_ok (st', ch') ->
    Pre st -> Pre st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H HP.
  - rewrite lf_nil in H. inversion H; subst. exact HP.
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    exact (IHfs st1 ch1 st' ch' H (lr_fr q n fk e2 _ st ch st1 ch1 Er HP)).
Qed.

Lemma loop_fr (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (gs : list (Gen * En))
    (Hgens : first_keys Gen_eq_dec (col_gens C) = (g, en0) :: gs) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q S C n rounds st = run_ok st' ->
    Qi st -> Pre st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HQ.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q S C n st)
      as [[st1 b]|w] eqn:Es; intro H; try discriminate H.
    assert (HP1 : Pre st1).
    { rewrite saturate1_eq in Es. revert Es. rewrite Hgens.
      destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n
                  ((g, en0) :: gs) st false)
        as [[sta cha]|w] eqn:Eg; intro Es; [|discriminate Es].
      exact (lf_fr q n _ sta cha st1 b Es (lg_first q n gs st false sta cha Eg HQ)). }
    destruct b.
    + exact (IHr st1 st' H (or_introl HP1)).
    + inversion H; subst. exact HP1.
Qed.

Lemma repr_first (d : decider V Ty En Sym Fk Att Gen Sk Obj
                        (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en0 = rr_ok T ->
  sat_gen Fk_eq_dec Gen_eq_dec T g = Some 0 /\ sat_repr T 0 = Some (t_gen g)
  /\ In (0, (en0, t_gen g)) (sat_rows T).
Proof.
  intro H.
  destruct (Proofs.pi_repr.pr_ok_sat En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en0 T H)
    as [_ Hs].
  unfold saturate_inst, saturate in Hs. cbn [inst_sch repr_pres] in Hs.
  revert Hs.
  destruct (sat_en_collage S (inst_collage (repr_pres S g en0))) as [Z|w];
    [|intro Hs; discriminate Hs].
  destruct (d fuel Z) as [q|why]; [|intro Hs; discriminate Hs].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q S
              (inst_collage (repr_pres S g en0)) fuel (Datatypes.S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro Hs; discriminate Hs].
  intro Hs. injection Hs as <-.
  assert (HP : Pre st).
  { refine (loop_fr q (inst_collage (repr_pres S g en0)) fuel [] _ (Datatypes.S fuel) _ _ EL _).
    - reflexivity.
    - right. unfold Emp. cbn. split; [reflexivity|split; reflexivity]. }
  destruct HP as (l1 & l2 & R & N).
  unfold sat_gen, sat_row_of, sat_repr. cbn [sat_rows sat_nfs]. rewrite R, N.
  cbn [nfs_lookup ent_term_eqb key_lookup].
  destruct (Gen_eq_dec g g) as [_|C]; [|exfalso; apply C; reflexivity].
  destruct (PeanoNat.Nat.eq_dec 0 0) as [_|C]; [|exfalso; apply C; reflexivity].
  split; [reflexivity|split; [reflexivity|left; reflexivity]].
Qed.

End FirstRow.


(* ------------------------------------------------------------------ *)
(* Part 2: a term of entity sort in J's collage is a pun_path.         *)
(* ------------------------------------------------------------------ *)

Lemma s08_fks_from_of_lookup {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj) k e e' :
  key_lookup Fk_eq_dec k (sch_fks S) = Some (e, e') ->
  In (k, e') (fks_from En_eq_dec Fk_eq_dec S e).
Proof.
  intro H. apply Proofs.pi_repr.pr_lookup_first in H.
  unfold fks_from. apply in_map_iff. exists (k, (e, e')). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn [fst snd].
  destruct (En_eq_dec e e) as [_|C]; [reflexivity|exfalso; apply C; reflexivity].
Qed.

Lemma s08_sort_path {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
  (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (JP : inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj) :
  inst_sch JP = Spec.base_mapping.map_dst M ->
  forall (u : term V Ty Sym Fk2 Att2 GenJ SkJ Obj) en,
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      (kb_syms_of (inst_collage JP)) [] u = Some (inr en) ->
    Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u en.
Proof.
  intros Hsch u.
  set (X := inst_collage JP).
  induction u as [x|f args|a u IH|k u IH|g|s|ob ty]; intros en H.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht. cbn in Hx. discriminate Hx.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
  - destruct (Proofs.base_inst_model_sound_lookup.ks_fk_inv V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec _ [] k u _ H) as (s0 & H1 & H2).
    rewrite (Proofs.base_inst_model_sound_lookup.fk_lk V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H1.
    destruct (key_lookup Fk2_eq_dec k (col_fks X))
      as [[e e']|] eqn:Hk; [|discriminate H1].
    cbn in H1. inversion H1; subst.
    apply (Proofs.pi_universal_nodup_onto.pun_path_fk En2_eq_dec Fk2_eq_dec M JP k u e en).
    + exact (IH e H2).
    + apply s08_fks_from_of_lookup. rewrite <- Hsch. exact Hk.
  - apply (Proofs.base_inst_model_sound_lookup.ks_gen_iff V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec) in H.
    rewrite (Proofs.base_inst_model_sound_lookup.gen_lk V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec) in H.
    destruct (key_lookup GenJ_eq_dec g (col_gens X))
      as [en0|] eqn:Hg; [|discriminate H].
    cbn in H. inversion H; subst.
    apply Proofs.pi_universal_nodup_onto.pun_path_gen.
    exact (Proofs.pi_values_complete.pvc_kl_maps GenJ_eq_dec _ _ _ Hg).
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
  - exfalso. destruct (Proofs.base_saturate_correct.ks_inr_shape V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec X [] _ en H) as [(x' & Ht & Hx)|[(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)]];
      try discriminate Ht.
Qed.

(* A pun_path ends at one entity. *)
Lemma s08_path_end_unique {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type}
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (JP : inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
  (u : term V Ty Sym Fk2 Att2 GenJ SkJ Obj) t1 :
  Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t1 ->
  forall t2, Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP u t2 ->
  t1 = t2.
Proof.
  induction 1 as [g t Hg|fk u t t' Hp IH Hin]; intros t2 H2;
    inversion H2 as [g' t0 Hg2|fk' u' t0 t2' Hp2 Hin2]; subst.
  - exact (Proofs.base_term_type.maps_to_fun _ _ _ _ Hg Hg2).
  - rewrite <- (IH t0 Hp2) in Hin2.
    unfold fks_from in Hin, Hin2. apply in_map_iff in Hin, Hin2.
    destruct Hin as ([k1 [a1 b1]] & E1 & I1). destruct Hin2 as ([k2 [a2 b2]] & E2 & I2).
    cbn [fst snd] in E1, E2. injection E1 as -> ->. injection E2 as -> ->.
    apply filter_In in I1, I2. destruct I1 as [I1 _]. destruct I2 as [I2 _].
    pose proof (Proofs.pi_values_complete.pvc_fk_kl Fk2_eq_dec _ _ _ I1) as K1.
    pose proof (Proofs.pi_values_complete.pvc_fk_kl Fk2_eq_dec _ _ _ I2) as K2.
    rewrite K1 in K2. injection K2 as _ ->. reflexivity.
Qed.

(* A row of the tables is listed among the rows of its entity. *)
Lemma s08_in_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x e r :
  In (x, (e, r)) (sat_rows T) -> In x (sat_en En_eq_dec T e).
Proof.
  intro H. unfold sat_en, rows_of. rewrite map_map. apply in_map_iff.
  exists (x, (e, r)). split; [reflexivity|]. apply filter_In. split; [exact H|].
  cbn [fst snd]. destruct (En_eq_dec e e) as [_|C]; [reflexivity|exfalso; apply C; reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma pun_step_onto_HRG_proof : Proofs.pi_universal_nodup_iface.pun_step_onto_HRG.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec fk_var
    dI dY fuel size M IP o dJ fuelJ JP JT JA DJ f r en
    Henum Hpi HN1 HN2 HJ Hf Hr.
  destruct HJ as (HJsch & _ & HdR & HSat & _ & HDJ).
  destruct Hpi as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & HPI).
  (* r is (en, x), x a row of J at M(en) *)
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [HgD _].
  rewrite HgD in Hr.
  apply Proofs.base_term_type.maps_to_in in Hr.
  apply (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ)) in Hr.
  destruct Hr as (Hen & en2 & x & Hmen & Hx & ->).
  destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En2 Fk2 Att2 GenJ SkJ Obj
              En2_eq_dec JT x en2 Hx) as (rx & Hrx).
  pose proof (Proofs.pi_universal_nodup_s04.pun_sat_presents V Ty Sym En2 Fk2 Att2 GenJ SkJ
    Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    GenJ_eq_dec SkJ_eq_dec Obj_eq_dec JP dJ fuelJ JT HdR HSat) as HPr.
  destruct HPr as (HN & HR & _ & HU & _).
  assert (Hrep : sat_repr JT x = Some rx).
  { unfold sat_repr. rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hrx).
    reflexivity. }
  assert (Hpath : Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP rx en2).
  { apply (s08_sort_path V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
             GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JP HJsch).
    exact (HR x en2 rx Hrx). }
  exists rx, en2. split; [exact Hrep|]. split; [exact Hpath|].
  intros h' a Hinv Hev.
  destruct Hinv as (Hpa & P & alpha & HP & Hal & HG & _).
  pose proof (s08_path_end_unique En2_eq_dec Fk2_eq_dec M JP rx _ Hpa en2 Hpath) as Ea.
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_part_facts _ _ _ _ _ _ _ _ _ _ _ _ _
              java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
              Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o (fst a) P HPI HP)
    as (_ & _ & Hrt & YA & HD).
  destruct (repr_first En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
              (Spec.base_mapping.map_dst M) tt (fst a) dY fuel (Spec.pi_inst.pp_ytab P) Hrt)
    as (Hg0 & Hr0 & Hin0).
  (* (en, 0) is a generator of Delta_M(y(t)) at en *)
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) as [HgY _].
  pose proof (fun r0 e0 => Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r0 e0 HD) as HRY.
  assert (Hm : Spec.base_term_type.maps_to
                 (inst_gens (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))) (en, 0) en).
  { rewrite HgY.
    assert (Hka : Spec.base_term_type.keys_agree (Spec.delta_inst.dlo_rows (Spec.pi_inst.pp_delta P))).
    { intros k v1 v2 H1 H2.
      apply (proj1 (HRY k v1)) in H1. apply (proj1 (HRY k v2)) in H2.
      destruct H1 as (_ & _ & x1 & _ & _ & E1). destruct H2 as (_ & _ & x2 & _ & _ & E2).
      rewrite E1 in E2. injection E2 as E2 _. exact E2. }
    apply (proj2 (Proofs.base_term_type.maps_to_iff_in_proof _ _
                    (Spec.pi_universal.pu_row_eq_dec En1_eq_dec) _ _ _ Hka)).
    { apply (proj2 (HRY (en, 0) en)). split; [exact Hen|].
      exists (fst a), 0. split; [rewrite Ea; exact Hmen|]. split; [|reflexivity].
      exact (s08_in_sat_en En2_eq_dec _ _ _ _ Hin0). } }
  destruct (HG en 0 en Hm) as (w & u' & x2 & rx2 & u1 & u2 & Hw & Hgr & Hx2 & Heq & Hu1 & Hu2 & Hpic).
  rewrite Hr0 in Hw. injection Hw as <-. cbn in Hgr. injection Hgr as <-.
  (* x2 = x: J's rows are unique up to provable equality *)
  assert (Hin2 : exists e2, In (x2, (e2, rx2)) (sat_rows JT)).
  { unfold sat_repr in Hx2.
    destruct (key_lookup PeanoNat.Nat.eq_dec x2 (sat_rows JT)) as [[e2 t2]|] eqn:Hk;
      [|discriminate Hx2].
    injection Hx2 as <-. exists e2. exact (key_lookup_in _ _ _ _ _ _ Hk). }
  destruct Hin2 as (e2 & Hin2).
  assert (Ex : x = x2).
  { refine (HU x x2 en2 e2 rx rx2 Hrx Hin2 _).
    unfold Spec.base_saturate_correct.pres_provable.
    refine (Proofs.ent_conserv_lits.ent_conserv_lits_th_with_proof
              V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
              Obj_eq_dec En2_eq_dec JP [] [rx; rx2] rx rx2 en2 _ Heq).
    unfold Spec.pi_universal.pu_th_with.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
               _ _ _ _ _ _ _ _ _ JP).
    eapply Proofs.declare_monotone.declare_monotone_sort_proof; [apply incl_nil_l|].
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
    exact (HR x en2 rx Hrx). }
  subst x2.
  exists u1, u2. split; [|split; [exact Hu2|exact Hpic]].
  unfold Spec.pi_universal.pu_flat_gen. rewrite Hev. cbn [Spec.pi_universal.pu_bind fst snd].
  rewrite HP, Hal, Hg0. cbn [fst]. rewrite Hu1. reflexivity.
Qed.

Print Assumptions pun_step_onto_HRG_proof.
