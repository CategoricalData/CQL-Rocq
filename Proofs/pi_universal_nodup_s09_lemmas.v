(* Helper lemmas for pi-universal-nodup step pun_step_onto_HRA (s09).
   (a) pun_s09_path_of_sort: a ground term of entity sort e in J's collage
       is a pun_path ending at e.
   (b) pun_s09_path_det: pun_path ends at one entity.
   (d) pun_s09_rows_eq: two rows of J's saturation whose representatives
       are pu_eq_with JP [] are one row.
   (e) pun_s09_att_lookup: Pi's attribute table entry read at att.
   Key-list helpers. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Proofs.pi_universal_nodup_iface Proofs.pi_universal_nodup_onto
  Proofs.base_saturate_correct Proofs.base_saturate Proofs.base_term_type
  Proofs.eval_id_law Proofs.ent_conserv_lits Proofs.declare_monotone
  Proofs.pi_values_complete
  Spec.base_saturate Spec.base_saturate_correct Spec.pi_universal Spec.pi_inst
  Spec.base_collage Spec.base_instance Spec.base_mapping Spec.base_term_type
  Spec.ent_conserv_lits Spec.declare_monotone.
Set Warnings "-register-all,-notation-for-abbreviation".

(* ------------------------------------------------------------------ *)
(* Key lists.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma pun_s09_kl_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l ->
  Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' w] l IH]; intros Hn Hin; [destruct Hin|].
  cbn [map fst] in Hn. inversion Hn as [|? ? Hni Hn']; subst.
  cbn. destruct Hin as [E|Hin].
  - injection E as -> ->. destruct (dec k k) as [_|n]; [reflexivity|].
    exfalso. exact (n eq_refl).
  - destruct (dec k k') as [->|_].
    + exfalso. apply Hni. apply (in_map fst _ _ Hin).
    + exact (IH Hn' Hin).
Qed.

Lemma pun_s09_kl_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  Spec.base_saturate.key_lookup dec k l = Some v ->
  Spec.base_term_type.maps_to l k v.
Proof.
  intro H. apply (Proofs.base_term_type.lk_some dec).
  rewrite <- (Proofs.eval_id_law.key_lookup_assoc dec). exact H.
Qed.

Lemma pun_s09_kl_first {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  Spec.base_saturate.key_lookup dec k l = Some v ->
  In (k, v) (Spec.base_saturate.first_keys dec l).
Proof.
  intro H. apply Proofs.base_term_type.maps_to_in.
  apply Proofs.pi_universal_nodup_onto.puo_maps_to_first_keys.
  exact (pun_s09_kl_maps dec l k v H).
Qed.

Section J.
  Variables V Ty Sym En1 Fk1 Att1 En Fk Att Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En Fk Att Obj.
  Variable JP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj.

  Lemma pun_s09_fks_from k e1 e2 :
    Spec.base_saturate.key_lookup Fk_eq_dec k
      (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)) = Some (e1, e2) ->
    In (k, e2) (Spec.base_saturate.fks_from En_eq_dec Fk_eq_dec
                  (Spec.base_mapping.map_dst M) e1).
  Proof.
    intro H. apply pun_s09_kl_first in H.
    unfold Spec.base_saturate.fks_from.
    apply in_map_iff. exists (k, (e1, e2)). split; [reflexivity|].
    apply filter_In. split; [exact H|].
    cbn [fst snd]. destruct (En_eq_dec e1 e1) as [_|n]; [reflexivity|].
    exfalso. exact (n eq_refl).
  Qed.

  (* (a) *)
  Lemma pun_s09_path_of_sort r e :
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.kb_syms_of (Spec.base_collage.inst_collage JP)) [] r
      = Some (inr e) ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP r e.
  Proof.
    intro Hsch. revert e. induction r as [| | | k u IH | g | |]; intros e H;
      destruct (Proofs.base_saturate_correct.ground_shape V Ty En Sym Fk Att Gen Sk Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ H)
        as [(k' & u' & e1 & Ht & Hk & Hu)|(g' & Ht & Hg)];
      try discriminate Ht.
    - injection Ht as <- <-.
      rewrite Proofs.base_saturate_correct.sl_fk_key in Hk.
      destruct (Spec.base_saturate.key_lookup Fk_eq_dec k
                  (Spec.base_collage.col_fks (Spec.base_collage.inst_collage JP)))
        as [[a b]|] eqn:Ek; [|discriminate Hk].
      inversion Hk; subst a b.
      apply Proofs.pi_universal_nodup_onto.pun_path_fk with (t := e1).
      + exact (IH e1 Hu).
      + apply pun_s09_fks_from.
        change (Spec.base_collage.col_fks (Spec.base_collage.inst_collage JP))
          with (Spec.base_schema.sch_fks (Spec.base_instance.inst_sch JP)) in Ek.
        rewrite Hsch in Ek. exact Ek.
    - injection Ht as <-.
      rewrite Proofs.base_saturate_correct.sl_gen_key in Hg.
      change (Spec.base_collage.col_gens (Spec.base_collage.inst_collage JP))
        with ([] ++ Spec.base_instance.inst_gens JP) in Hg.
      rewrite app_nil_l in Hg.
      destruct (Spec.base_saturate.key_lookup Gen_eq_dec g
                  (Spec.base_instance.inst_gens JP)) as [a|] eqn:Eg; [|discriminate Hg].
      inversion Hg; subst a.
      apply Proofs.pi_universal_nodup_onto.pun_path_gen.
      exact (pun_s09_kl_maps Gen_eq_dec _ _ _ Eg).
  Qed.

  (* (b) *)
  Lemma pun_s09_path_det r e1 e2 :
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP r e1 ->
    Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP r e2 ->
    e1 = e2.
  Proof.
    intro H1. revert e2.
    induction H1 as [g t Hg | fk u t t' Hu IH Hf]; intros e2 H2;
      inversion H2; subst.
    - eapply Proofs.base_term_type.maps_to_fun; eassumption.
    - match goal with Hu' : Proofs.pi_universal_nodup_onto.pun_path _ _ _ _ u ?t0 |- _ =>
        pose proof (IH t0 Hu') as <- end.
      eapply Proofs.base_saturate.fks_from_func; eassumption.
  Qed.

  (* (d) *)
  Lemma pun_s09_rows_eq JT x1 x2 r1 r2 :
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP JT ->
    Spec.base_saturate.sat_repr JT x1 = Some r1 ->
    Spec.base_saturate.sat_repr JT x2 = Some r2 ->
    Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP [] r1 r2 ->
    x1 = x2.
  Proof.
    intros HPr H1 H2 Hpe.
    destruct HPr as (HN & HR & _ & HU & _).
    unfold Spec.base_saturate.sat_repr in H1, H2.
    destruct (Spec.base_saturate.key_lookup Nat.eq_dec x1 (Spec.base_saturate.sat_rows JT))
      as [[en1 r1']|] eqn:E1; [|discriminate H1].
    destruct (Spec.base_saturate.key_lookup Nat.eq_dec x2 (Spec.base_saturate.sat_rows JT))
      as [[en2 r2']|] eqn:E2; [|discriminate H2].
    injection H1 as <-. injection H2 as <-.
    apply Proofs.base_saturate.key_lookup_in in E1.
    apply Proofs.base_saturate.key_lookup_in in E2.
    pose proof (HR x1 en1 r1' E1) as Hs0.
    refine (HU x1 x2 en1 en2 r1' r2' E1 E2 _).
    unfold Spec.base_saturate_correct.pres_provable.
    refine (Proofs.ent_conserv_lits.ent_conserv_lits_th_with_proof
              V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec En_eq_dec JP [] [r1'; r2'] r1' r2' en1 _ Hpe).
    unfold Spec.pi_universal.pu_th_with.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
               _ _ _ _ _ _ _ _ _ JP).
    eapply Proofs.declare_monotone.declare_monotone_sort_proof; [apply incl_nil_l|].
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
    exact Hs0.
  Qed.

  (* A row's representative is a pun_path to the row's entity. *)
  Lemma pun_s09_row_path JT x en :
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec JP JT ->
    In x (Spec.base_saturate.sat_en En_eq_dec JT en) ->
    exists r, Spec.base_saturate.sat_repr JT x = Some r /\
      Proofs.pi_universal_nodup_onto.pun_path En_eq_dec Fk_eq_dec M JP r en.
  Proof.
    intros Hsch HPr Hx.
    destruct (Proofs.pi_values_complete.pvc_en_rows V Ty Sym En Fk Att Gen Sk Obj
                En_eq_dec JT x en Hx) as (r & Hr).
    destruct HPr as (HN & HR & _).
    exists r. split.
    - unfold Spec.base_saturate.sat_repr.
      rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hr). reflexivity.
    - apply pun_s09_path_of_sort; [exact Hsch|].
      exact (HR x en r Hr).
  Qed.

End J.

(* ------------------------------------------------------------------ *)
(* (c) The generator of y(t) is row 0, and its representative is the   *)
(* generator itself. The first-row invariant (copied from s08's         *)
(* Section FirstRow, renamed), lifted through saturation's loops.       *)
(* ------------------------------------------------------------------ *)

Section S09FirstRow.
Import Spec.base_term Spec.base_decide Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.pi_repr Proofs.base_saturate.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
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

Definition s09_Pre (st : SS) : Prop :=
  exists l1 l2, st_rows st = (0, (en0, t_gen g)) :: l1 /\
                st_nfs st = (t_gen g, 0) :: l2.
Definition s09_Emp (st : SS) : Prop :=
  st_rows st = [] /\ st_nfs st = [] /\ st_fresh st = 0.
Definition s09_Okk (en : En) (t : TM) (st : SS) : Prop :=
  s09_Pre st \/ (s09_Emp st /\ en = en0 /\ t = t_gen g).

Lemma s09_nf0_fr (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  (s09_Pre st -> s09_Pre st') /\ (s09_Emp st -> st' = st).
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

Lemma s09_emp_nf0 (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  s09_Emp st -> o = None.
Proof.
  rewrite nf0_unfold. intros H (R & N & F).
  rewrite N in H. cbn [nfs_lookup] in H. rewrite R in H.
  cbn in H. unfold rows_of in H. cbn in H.
  inversion H; subst. reflexivity.
Qed.

Definition s09_AddF (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st en t = run_ok (st', b) ->
    s09_Okk en t st -> s09_Pre st'.

Lemma s09_go_fr (q : QF) (n' : nat) (IH : s09_AddF q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n' t fs st acc = run_ok (st3, m) ->
    s09_Pre st -> s09_Pre st3.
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
    pose proof (s09_nf0_fr _ _ _ _ _ _ Enf) as (F1 & _).
    exact (IHfs st2 ((fk, y) :: acc) st3 m H (F1 HP1)).
Qed.

Lemma s09_add_fr (q : QF) : forall n, s09_AddF q n.
Proof.
  induction n as [|n' IH]; unfold s09_AddF; intros st en t st' b H Ht.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    assert (Ht' : s09_Okk en t (dec1 st k)).
    { destruct Ht as [(l1 & l2 & R & N)|[(R & N & F) [E1 E2]]];
        [left; exists l1, l2; split; assumption
        |right; split; [unfold s09_Emp; cbn [dec1 st_rows st_nfs st_fresh]; auto|auto]]. }
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + inversion H; subst st' b.
      destruct Ht' as [HP|(HE & _)].
      * exact ((proj1 (s09_nf0_fr _ _ _ _ _ _ E1)) HP).
      * exfalso. pose proof (s09_emp_nf0 _ _ _ _ _ _ E1 HE). discriminate.
    + revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n' t
                  (fks_from En_eq_dec Fk_eq_dec S en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst st' b.
      assert (HPn : s09_Pre (newst st1 en t)).
      { destruct Ht' as [HP|(HE & E1' & E2')].
        - destruct ((proj1 (s09_nf0_fr _ _ _ _ _ _ E1)) HP) as (l1 & l2 & R & N).
          exists (l1 ++ [(st_fresh st1, (en, t))]), (l2 ++ [(t, st_fresh st1)]).
          unfold newst. cbn [st_rows st_nfs]. rewrite R, N. split; reflexivity.
        - pose proof (s09_nf0_fr _ _ _ _ _ _ E1) as (_ & HEq).
          rewrite (HEq HE). subst en t.
          destruct HE as (R & N & F). cbn [dec1 st_rows st_nfs st_fresh] in R, N, F.
          exists [], []. unfold newst. cbn [st_rows st_nfs st_fresh].
          cbn [dec1 st_rows st_nfs st_fresh]. rewrite R, N, F. split; reflexivity. }
      pose proof (s09_go_fr q n' IH t _ _ _ _ _ E3 HPn) as HP3.
      destruct HP3 as (l1 & l2 & R & N). exists l1, l2.
      unfold finst. cbn [st_rows st_nfs]. split; assumption.
Qed.

Lemma s09_lg_pre (q : QF) n : forall gs st ch st' ch',
  lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n gs st ch = run_ok (st', ch') ->
  s09_Pre st -> s09_Pre st'.
Proof.
  intro gs. induction gs as [|[g1 e1] gs IH]; intros st ch st' ch' H HP.
  - rewrite lg_nil in H. inversion H; subst. exact HP.
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st e1 (t_gen g1))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (IH st1 _ st' ch' H (s09_add_fr q n st e1 (t_gen g1) st1 b Ea (or_introl HP))).
Qed.

Lemma s09_lg_first (q : QF) n : forall gs st ch st' ch',
  lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n ((g, en0) :: gs) st ch = run_ok (st', ch') ->
  s09_Emp st -> s09_Pre st'.
Proof.
  intros gs st ch st' ch' H HE.
  rewrite lg_cons in H. revert H.
  destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st en0 (t_gen g))
    as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
  exact (s09_lg_pre q n gs st1 _ st' ch' H
           (s09_add_fr q n st en0 (t_gen g) st1 b Ea
              (or_intror (conj HE (conj eq_refl eq_refl))))).
Qed.

Lemma s09_lr_pre (q : QF) n fk e2 : forall rs st ch st' ch',
  lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fk e2 rs st ch = run_ok (st', ch') ->
  s09_Pre st -> s09_Pre st'.
Proof.
  intro rs. induction rs as [|[x r] rs IH]; intros st ch st' ch' H HP.
  - rewrite lr_nil in H. inversion H; subst. exact HP.
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    exact (IH st1 _ st' ch' H (s09_add_fr q n st e2 (t_fk fk r) st1 b Ea (or_introl HP))).
Qed.

Lemma s09_lf_pre (q : QF) n : forall fs st ch st' ch',
  lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fs st ch = run_ok (st', ch') ->
  s09_Pre st -> s09_Pre st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs IH]; intros st ch st' ch' H HP.
  - rewrite lf_nil in H. inversion H; subst. exact HP.
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    exact (IH st1 ch1 st' ch' H (s09_lr_pre q n fk e2 _ st ch st1 ch1 Er HP)).
Qed.

Lemma s09_sat1 (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) n st st' ch' :
  first_keys Gen_eq_dec (col_gens C) = [(g, en0)] ->
  saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q S C n st = run_ok (st', ch') ->
  s09_Pre st \/ s09_Emp st -> s09_Pre st'.
Proof.
  intros HC H HQ. rewrite saturate1_eq in H. rewrite HC in H. revert H.
  destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n [(g, en0)] st false)
    as [[st1 ch1]|w] eqn:Eg; intro H; [|discriminate H].
  apply (s09_lf_pre q n _ st1 ch1 st' ch' H).
  destruct HQ as [HP|HE].
  - exact (s09_lg_pre q n _ st false st1 ch1 Eg HP).
  - exact (s09_lg_first q n [] st false st1 ch1 Eg HE).
Qed.

Lemma s09_loop (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) n :
  first_keys Gen_eq_dec (col_gens C) = [(g, en0)] ->
  forall r st st',
  sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q S C n r st = run_ok st' ->
  s09_Pre st \/ s09_Emp st -> s09_Pre st'.
Proof.
  intros HC r. induction r as [|r IH]; intros st st' H HQ.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q S C n st)
      as [[st1 [|]]|w] eqn:E1; intro H; try discriminate H.
    + exact (IH st1 st' H (or_introl (s09_sat1 q C n st st1 true HC E1 HQ))).
    + inversion H; subst. exact (s09_sat1 q C n st st' false HC E1 HQ).
Qed.

End S09FirstRow.

(* (c) *)
Lemma pun_s09_gen_repr {V Ty En Sym Fk Att Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att unit Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att unit Sk Obj))
    (fuel : nat) (Sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (t : En)
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att unit Sk Obj) xg :
  Spec.pi_repr.repr_tables En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec d fuel Sc tt t
    = Spec.pi_repr.rr_ok T ->
  Spec.base_saturate.sat_gen Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec T tt = Some xg ->
  Spec.base_saturate.sat_repr T xg = Some (@Spec.base_term.t_gen V Ty Sym Fk Att unit Sk Obj tt).
Proof.
  intros HR Hg.
  apply Proofs.pi_repr.pr_ok_sat in HR. destruct HR as (_ & HS).
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS.
  match type of HS with context [match ?X with _ => _ end] =>
    destruct X as [Z|w] eqn:EZ; [|discriminate HS] end.
  match type of HS with context [match ?X with _ => _ end] =>
    destruct X as [q|w] eqn:Eq; [|discriminate HS] end.
  match type of HS with context [match ?X with _ => _ end] =>
    destruct X as [st|w] eqn:EL; [|discriminate HS] end.
  injection HS as <-.
  assert (HP : s09_Pre tt t st).
  { refine (s09_loop En_eq_dec Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec Sc tt t q _ fuel
              _ (S fuel) _ st EL _);
      [reflexivity|right; split; [reflexivity|split; reflexivity]]. }
  destruct HP as (l1 & l2 & R & N).
  unfold Spec.base_saturate.sat_gen, Spec.base_saturate.sat_row_of in Hg.
  cbn [Spec.base_saturate.sat_nfs] in Hg. rewrite N in Hg.
  cbn [Spec.base_saturate.nfs_lookup] in Hg.
  rewrite (Proofs.base_saturate.ent_term_eqb_refl Fk_eq_dec Spec.pi_inst.pi_unit_eq_dec
             (@Spec.base_term.t_gen V Ty Sym Fk Att unit Sk Obj tt) I) in Hg.
  injection Hg as <-.
  unfold Spec.base_saturate.sat_repr. cbn [Spec.base_saturate.sat_rows]. rewrite R.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* (e) Pi's attribute entries.                                          *)
(* ------------------------------------------------------------------ *)

Section S09Att.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Lemma pun_s09_att_one P j alpha p b :
    Spec.pi_inst.pi_att_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Fk2_eq_dec Att2_eq_dec P j alpha p = Spec.pi_inst.pi_ok b ->
    exists xg v,
      Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        (Spec.pi_inst.pp_ytab P) tt = Some xg
      /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf alpha) (inr (xg, fst p)) = Some v
      /\ b = (fst p, v).
  Proof.
    intro H. unfold Spec.pi_inst.pi_att_one in H. cbv zeta in H.
    match type of H with context [match ?X with _ => _ end] =>
      destruct X as [xg|] eqn:Eg; [|discriminate H] end.
    match type of H with context [match ?X with _ => _ end] =>
      destruct X as [v|] eqn:Ev; [|discriminate H] end.
    injection H as <-. exists xg, v. split; [first [exact Eg|reflexivity]|]. split; [first [exact Ev|reflexivity]|reflexivity].
  Qed.

  Lemma pun_s09_att_lookup P j alpha l vs att ty :
    Spec.pi_inst.pi_map
      (Spec.pi_inst.pi_att_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         Fk2_eq_dec Att2_eq_dec P j alpha) l = Spec.pi_inst.pi_ok vs ->
    In (att, ty) l ->
    exists xg v,
      Spec.base_saturate.sat_gen Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
        (Spec.pi_inst.pp_ytab P) tt = Some xg
      /\ Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf alpha) (inr (xg, att)) = Some v
      /\ Spec.base_saturate.key_lookup Att2_eq_dec att vs = Some v.
  Proof.
    revert vs. induction l as [|p l IH]; intros vs H Hin; [destruct Hin|].
    cbn [Spec.pi_inst.pi_map] in H.
    match type of H with context [match ?X with _ => _ end] =>
      destruct X as [b|w] eqn:Eb; [|discriminate H] end.
    match type of H with context [match ?X with _ => _ end] =>
      destruct X as [vs'|w] eqn:El; [|discriminate H] end.
    injection H as <-.
    destruct (pun_s09_att_one P j alpha p b Eb) as (xg & v & Hg & Hv & ->).
    destruct (Att2_eq_dec att (fst p)) as [Ea|Na].
    - exists xg, v. rewrite Ea. split; [exact Hg|]. split; [exact Hv|].
      cbn. destruct (Att2_eq_dec (fst p) (fst p)) as [_|n]; [reflexivity|].
      exfalso. exact (n eq_refl).
    - destruct Hin as [Ep|Hin].
      + exfalso. apply Na. subst p. reflexivity.
      + destruct (IH vs' eq_refl Hin) as (xg' & v' & Hg' & Hv' & Hk).
        exists xg', v'. split; [exact Hg'|]. split; [exact Hv'|].
        cbn. destruct (Att2_eq_dec att (fst p)) as [E|_]; [exfalso; exact (Na E)|exact Hk].
  Qed.
End S09Att.

(* A key with a value in one list has a (first) value in a list with the
   same keys. *)
Lemma pun_s09_maps_of_keys {K X Y : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l1 : list (K * X)) (l2 : list (K * Y)) k v :
  map fst l1 = map fst l2 ->
  Spec.base_term_type.assoc_lookup dec k l1 = Some v ->
  exists w, Spec.base_term_type.maps_to l2 k w.
Proof.
  intros Hk H.
  rewrite <- (Proofs.eval_id_law.key_lookup_assoc dec) in H.
  apply Proofs.base_saturate.key_lookup_in in H.
  apply (in_map fst) in H. rewrite Hk in H. apply in_map_iff in H.
  destruct H as ([k' w] & E & Hin). cbn in E. subst k'.
  destruct (Spec.base_term_type.assoc_lookup dec k l2) as [w'|] eqn:E2.
  - exists w'. exact (Proofs.base_term_type.lk_some dec _ _ _ E2).
  - exfalso. apply (Proofs.base_term_type.lk_none dec) in E2. exact (E2 w Hin).
Qed.
