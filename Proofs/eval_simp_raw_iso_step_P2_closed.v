(* Step P2_closed of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v): P2 is closed.
   Part A: the talg-level names lemma of eval_simp_raw_iso_talg.v, redone
   for equations that may be identical (then they name anything).
   Part B: reprT and names.
   Part C: the run facts and the step. *)
From Stdlib Require Import List ZArith Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify
  Proofs.base_term Proofs.base_talg_simplify Proofs.eval_simp_raw_iso_nv
  Proofs.eval_simp_raw_iso_talg.
From CqlCoq Require Spec.base_instance Spec.eval_inst Spec.eval_inst_simp
  Spec.eval_trans Spec.rel_query Spec.base_saturate Spec.base_decide.
From CqlCoq Require Import Proofs.eval_simp_raw_iso_step_fk_targets_inl.
From CqlCoq Require Proofs.eval_simp_raw_iso_step_fks_related.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

#[local] Arguments l2_define {V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec} sks0 st e b st'.
#[local] Arguments names_simpl {V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec} K0 K s t.
#[local] Arguments define_char2 {V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec} st e b st'.
#[local] Arguments defall_inv {V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec} Q eqs.
#[local] Arguments tsp_geqb_refl {Sk Att} {Att_eq_dec Sk_eq_dec} x.
#[local] Arguments tsp_rewrite_all_prop {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} P s eqs kept cl kept' cl' _ _ _ x _.
#[local] Arguments tsp_round_changed {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} A s A' s' _.
#[local] Arguments tsp_inv_step {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} sks0 A s A' s' _ _.
#[local] Arguments tsp_inv_init {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} A.
#[local] Arguments tsp_lookup_some {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y t _.
#[local] Arguments tsp_mem_iff {Ty Sk Att} {Att_eq_dec Sk_eq_dec} y sks.

Section PartA.
  Variables V Ty Sym Sk Att Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tgen := (talg_gen Sk Att).
  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att Obj).
  Local Abbreviation sub := (ts_subst V Ty Sym Sk Att Obj).
  Local Abbreviation simp := (ts_simpl Att_eq_dec Sk_eq_dec).
  Local Abbreviation look := (ts_lookup Att_eq_dec Sk_eq_dec).
  Local Abbreviation mem := (ts_mem Att_eq_dec Sk_eq_dec).
  Local Abbreviation def1 := (ts_define Att_eq_dec Sk_eq_dec).
  Local Abbreviation defall := (ts_define_all Att_eq_dec Sk_eq_dec).
  Local Abbreviation round := (ts_round V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation tinv := (tsp_inv V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec).
  Local Abbreviation good := (tsp_good V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec).
  Local Abbreviation nIn := (names_in V Ty Sym Sk Att Obj).
  Local Abbreviation keys l := (map fst l).

  (* Equations either are trivial (identical sides) or name only K. *)
  Definition HE (K : list tgen) (eqs : list (ttm * ttm)) : Prop :=
    forall l r, In (l, r) eqs -> l = r \/ (nIn K l /\ nIn K r).

  Lemma define_refl (st : list (tgen * Ty) * sub) (l : ttm) : def1 st (l, l) = (false, st).
  Proof.
    destruct (def1 st (l, l)) as [b st'] eqn:E.
    apply define_char2 in E.
    destruct E as [[-> ->]|[_ [y [r [_ [_ [Hocc H]]]]]]]; [reflexivity|].
    exfalso. cbn [fst snd] in H.
    destruct H as [[Hr Hs]|[Hr Hs]]; rewrite Hs in Hr; subst r; cbn [ts_occurs] in Hocc;
      rewrite tsp_geqb_refl in Hocc; discriminate.
  Qed.

  Definition Q2e (sks0 : list (tgen * Ty)) (st : list (tgen * Ty) * sub) : Prop :=
    good sks0 st /\
    forall z u, In (z, u) (snd st) -> nIn (keys (fst st)) u.

  Lemma l2e_defall sks0 eqs st b st' :
    HE (keys sks0) eqs ->
    Q2e sks0 st -> defall st eqs = (b, st') -> Q2e sks0 st'.
  Proof.
    intros HN Hq H. refine (defall_inv (Q2e sks0) eqs _ st b st' Hq H).
    intros st0 e b0 st0' Hq0 Hin Hd. destruct e as [l r].
    destruct (HN l r Hin) as [<-|[H1 H2]].
    - rewrite define_refl in Hd. injection Hd as <- <-. exact Hq0.
    - exact (l2_define sks0 st0 (l, r) b0 st0' H1 H2 Hq0 Hd).
  Qed.

  Definition Inv2e (sks0 : list (tgen * Ty)) (A : ta) (s : sub) : Prop :=
    tinv sks0 A s /\
    HE (keys (talg_sks A)) (talg_eqs A) /\
    (forall z u, In (z, u) s -> nIn (keys (talg_sks A)) u).

  Lemma l2e_step sks0 (A A' : ta) (s s' : sub) :
    Inv2e sks0 A s -> round A s = ts_changed A' s' -> Inv2e sks0 A' s'.
  Proof.
    intros [Hi [HE0 Hs]] H0. pose proof (tsp_round_changed A s A' s' H0) as H.
    destruct H as [Hd [cl Hr]].
    assert (HEs : HE (keys sks0) (talg_eqs A)).
    { intros l r Hin. destruct (HE0 l r Hin) as [E|[H1 H2]]; [left; exact E|right].
      destruct Hi as [[Hg _] _].
      split; intros x Hx; apply (proj2 (Hg x)); left; [exact (H1 x Hx)|exact (H2 x Hx)]. }
    assert (Hq : Q2e sks0 (talg_sks A', s')).
    { refine (l2e_defall sks0 (talg_eqs A) (talg_sks A, s) true (talg_sks A', s') HEs _ Hd).
      split; [exact (proj1 Hi)|]. exact Hs. }
    destruct Hq as [Hg' Hs']. cbn [fst snd] in Hg', Hs'.
    split; [exact (tsp_inv_step sks0 A s A' s' Hi H0)|]. split; [|exact Hs'].
    intros l r Hin.
    refine (tsp_rewrite_all_prop
              (fun x => fst x = snd x \/ (nIn (keys (talg_sks A')) (fst x) /\
                        nIn (keys (talg_sks A')) (snd x)))
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros e Hin'. destruct e as [l0 r0]. cbn [fst snd].
      destruct (HEs l0 r0 Hin') as [E|[H1 H2]].
      + left. rewrite E. reflexivity.
      + right. split.
        * exact (names_simpl _ _ _ _ (fun z Hz => proj1 (proj1 Hg' z) Hz) Hs' H1).
        * exact (names_simpl _ _ _ _ (fun z Hz => proj1 (proj1 Hg' z) Hz) Hs' H2).
  Qed.

  Lemma tn_names_end_e (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    HE (keys (talg_sks A)) (talg_eqs A) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    HE (keys (talg_sks (ts_talg R))) (talg_eqs (ts_talg R)) /\
    (forall z u, In (z, u) (ts_defs R) -> nIn (keys (talg_sks (ts_talg R))) u).
  Proof.
    intros HN H. unfold talg_simplify in H.
    pose proof (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Att_eq_dec Sk_eq_dec Obj_eq_dec (Inv2e (talg_sks A))
              (fun A1 s1 A2 s2 Hp Hr => l2e_step (talg_sks A) A1 A2 s1 s2 Hp Hr)
              (S (length (talg_sks A))) reduction A [] R) as Hall.
    assert (Hi : Inv2e (talg_sks A) A []).
    { split; [exact (tsp_inv_init A)|]. split; [exact HN|]. intros z u []. }
    destruct (Hall Hi H) as [_ Hres]. exact Hres.
  Qed.

  Lemma tn_value_names_e (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) (t : ttm) :
    HE (keys (talg_sks A)) (talg_eqs A) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    ts_value Att_eq_dec Sk_eq_dec R y = Some t ->
    nIn (keys (talg_sks (ts_talg R))) t.
  Proof.
    intros HN H Hv. unfold ts_value in Hv.
    destruct (look (ts_defs R) y) eqn:E.
    - injection Hv as <-. apply tsp_lookup_some in E.
      exact (proj2 (tn_names_end_e A reduction R HN H) _ _ E).
    - destruct (mem y (talg_sks (ts_talg R))) eqn:Em; [|discriminate].
      injection Hv as <-. apply tsp_mem_iff in Em.
      intros x [<-|[]]. exact Em.
  Qed.
End PartA.

(* ------------------------------------------------------------------ *)
(* Part B: reprT and names.                                            *)
(* ------------------------------------------------------------------ *)

Section PartB.
  Variables V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation pres := (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation nIn := (names_in V Ty Sym Sk Att1 Obj).
  Local Abbreviation nok :=
    (esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma nok_sym (P : pres) f (us : list rtm) :
    nok P (t_sym f us) = forallb (nok P) us.
  Proof.
    induction us as [|u us IH]; [reflexivity|].
    cbn [forallb]. rewrite <- IH. reflexivity.
  Qed.

  Lemma has_sk_iff (P : pres) y :
    esr_has_sk Att1_eq_dec Sk_eq_dec P y = true <->
    In y (map fst (Spec.base_instance.inst_sks P)).
  Proof.
    unfold esr_has_sk. rewrite existsb_exists, in_map_iff. split.
    - intros [p [Hp H]]. destruct (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec y (fst p)) as [e|n];
        [|discriminate]. exists p. split; [symmetry; exact e|exact Hp].
    - intros [p [<- Hp]]. exists p. split; [exact Hp|].
      destruct (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec (fst p) (fst p)) as [e|n];
        [reflexivity|exfalso; apply n; reflexivity].
  Qed.

  Lemma has_gen_iff (P : pres) r :
    esr_has_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec P r = true <->
    In r (map fst (Spec.base_instance.inst_gens P)).
  Proof.
    unfold esr_has_gen. rewrite existsb_exists, in_map_iff. split.
    - intros [p [Hp H]].
      destruct (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r (fst p)) as [e|n];
        [|discriminate]. exists p. split; [symmetry; exact e|exact Hp].
    - intros [p [<- Hp]]. exists p. split; [exact Hp|].
      destruct (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (fst p) (fst p)) as [e|n];
        [reflexivity|exfalso; apply n; reflexivity].
  Qed.

  Lemma rgo_names (P : pres) (args : list ttm) us :
    Spec.eval_inst.eval_inst = Spec.eval_inst.eval_inst ->
    rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args = inl us ->
    Forall (fun a => forall u, (Spec.eval_trans.eval_reprT a : rtm + ttm) = inl u ->
              (nok P u = true <-> nIn (map fst (Spec.base_instance.inst_sks P)) a)) args ->
    (forallb (nok P) us = true <->
     forall a, In a args -> nIn (map fst (Spec.base_instance.inst_sks P)) a).
  Proof.
    intros _. revert us. induction args as [|a args IH]; intros us H HF; cbn [rgo] in H.
    - injection H as <-. cbn. split; [intros _ a []|reflexivity].
    - destruct (Spec.eval_trans.eval_reprT a : rtm + ttm) as [u'|b] eqn:E1; [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [us'|b] eqn:E2; [|discriminate].
      injection H as <-. inversion HF as [|? ? H1 H2]; subst.
      pose proof (IH us' eq_refl H2) as IHr.
      cbn [forallb]. rewrite andb_true_iff, IHr, (H1 u' E1). split.
      + intros [Ha Hr] x [<-|Hx]; [exact Ha|exact (Hr x Hx)].
      + intros Hall. split; [apply Hall; left; reflexivity|].
        intros x Hx. apply Hall. right. exact Hx.
  Qed.

  Lemma reprT_names (P : pres) (t : ttm) u :
    (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u ->
    (nok P u = true <-> nIn (map fst (Spec.base_instance.inst_sks P)) t).
  Proof.
    revert u. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intros u H.
    - discriminate.
    - rewrite reprT_sym in H.
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [us|b] eqn:E; [|discriminate].
      injection H as <-. rewrite nok_sym.
      rewrite (rgo_names P args us eq_refl E IH).
      unfold names_in. cbn [sk_names]. split.
      + intros Hall x Hx. apply in_flat_map in Hx. destruct Hx as [a [Ha Hx]].
        exact (Hall a Ha x Hx).
      + intros Hall a Ha x Hx. apply Hall. apply in_flat_map. exists a. split; assumption.
    - cbn [Spec.eval_trans.eval_reprT] in H. injection H as <-.
      cbn [nok]. rewrite has_sk_iff. unfold names_in. cbn [sk_names]. split.
      + intros Hin x [<-|[]]. exact Hin.
      + intros Hall. apply Hall. left. reflexivity.
    - cbn [Spec.eval_trans.eval_reprT] in H. injection H as <-.
      cbn [nok]. unfold names_in. cbn [sk_names]. split; [intros _ x []|reflexivity].
  Qed.

  Lemma rgo_inj (args args' : list ttm) us :
    rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args = inl us ->
    rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args' = inl us ->
    Forall (fun a => forall b u, (Spec.eval_trans.eval_reprT a : rtm + ttm) = inl u ->
              (Spec.eval_trans.eval_reprT b : rtm + ttm) = inl u -> a = b) args ->
    args = args'.
  Proof.
    revert args' us. induction args as [|a args IH]; intros args' us H H' HF; cbn [rgo] in H.
    - injection H as <-. destruct args' as [|b args']; [reflexivity|].
      cbn [rgo] in H'. destruct (Spec.eval_trans.eval_reprT b : rtm + ttm); [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args'); discriminate.
    - destruct (Spec.eval_trans.eval_reprT a : rtm + ttm) as [u'|b] eqn:E1; [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [us'|b] eqn:E2; [|discriminate].
      injection H as <-. destruct args' as [|b args']; cbn [rgo] in H'; [discriminate|].
      destruct (Spec.eval_trans.eval_reprT b : rtm + ttm) as [v'|c] eqn:E3; [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args') as [vs'|c] eqn:E4; [|discriminate].
      injection H' as Hv Hvs. subst v' vs'.
      inversion HF as [|? ? H1 H2]; subst.
      f_equal; [exact (H1 b u' E1 E3)|exact (IH args' us' eq_refl E4 H2)].
  Qed.

  Lemma reprT_inj (t r : ttm) u :
    (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u ->
    (Spec.eval_trans.eval_reprT r : rtm + ttm) = inl u -> t = r.
  Proof.
    revert r u. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intros r u H H'.
    - discriminate.
    - rewrite reprT_sym in H.
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [us|b] eqn:E; [|discriminate].
      injection H as <-.
      destruct r as [x|g args'|a0 r0|k0 r0|g0|z|o ty];
        try (match goal with a : Empty_set |- _ => destruct a end).
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
      + rewrite reprT_sym in H'.
        destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args') as [us'|b] eqn:E'; [|discriminate].
        injection H' as Hg Hus. subst g us'.
        f_equal. refine (rgo_inj args args' us E E' _).
        revert IH. apply Forall_impl. intros a Ha b u0 H1 H2. exact (Ha b u0 H1 H2).
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
    - cbn [Spec.eval_trans.eval_reprT] in H. injection H as <-.
      destruct r as [x|g args'|a0 r0|k0 r0|g0|z'|o ty];
        try (match goal with a : Empty_set |- _ => destruct a end).
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
      + rewrite reprT_sym in H'.
        destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args') as [us'|b]; [|discriminate].
        discriminate.
      + cbn [Spec.eval_trans.eval_reprT] in H'. injection H' as H'. subst. reflexivity.
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
    - cbn [Spec.eval_trans.eval_reprT] in H. injection H as <-.
      destruct r as [x|g args'|a0 r0|k0 r0|g0|z'|o' ty'];
        try (match goal with a : Empty_set |- _ => destruct a end).
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
      + rewrite reprT_sym in H'.
        destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args') as [us'|b]; [|discriminate].
        discriminate.
      + cbn [Spec.eval_trans.eval_reprT] in H'. discriminate.
      + cbn [Spec.eval_trans.eval_reprT] in H'. injection H' as H'. subst. reflexivity.
  Qed.
End PartB.

(* ------------------------------------------------------------------ *)
(* Part C: run-level facts.                                            *)
(* ------------------------------------------------------------------ *)

Section PartC.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (talg_gen Sk Att1).
  Local Abbreviation rtm := (term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation ieq := (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation pres := (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation eo := (Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation nIn := (names_in V Ty Sym Sk Att1 Obj).
  Local Abbreviation nok :=
    (esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ieqs :=
    (Spec.eval_trans.eval_inst_eqs (En1 := En1) V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation keep :=
    (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation row_eqs :=
    (Spec.eval_trans.eval_row_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation rprT := (Spec.eval_trans.eval_reprT (V := V) (Ty := Ty) (Sym := Sym)
       (Fk1 := Fk1) (Att1 := Att1) (En2 := En2) (Fk2 := Fk2) (Att2 := Att2) (Gen := Gen)
       (Sk := Sk) (Obj := Obj)).

  Lemma esm_rev {A B : Type} (f : A -> B + ttm) (l : list A) (xs : list B) (x : B) :
    Spec.eval_trans.eval_sum_map f l = inl xs -> In x xs ->
    exists a, In a l /\ f a = inl x.
  Proof.
    induction l as [|a l IH] in xs |- *; cbn [Spec.eval_trans.eval_sum_map].
    - intros H Hx. injection H as <-. contradiction.
    - intros H Hx.
      destruct (f a) as [b0|w] eqn:Hfa; [|discriminate H].
      destruct (Spec.eval_trans.eval_sum_map f l) as [bs'|w'] eqn:Hl; [|discriminate H].
      injection H as <-.
      destruct Hx as [->|Hx].
      + exists a. split; [left; reflexivity | exact Hfa].
      + destruct (IH bs' eq_refl Hx) as [a' [Ha' Hf]].
        exists a'. split; [right; exact Ha' | exact Hf].
  Qed.

  Lemma keep_in (l r : rtm) (x : ieq) :
    In x (keep l r) ->
    x = Spec.base_instance.Build_inst_eq l r /\ l <> r.
  Proof.
    unfold Spec.eval_trans.eval_keep.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec l r) eqn:E.
    - intros [].
    - intros [<-|[]]. split; [reflexivity|]. intros ->.
      rewrite (proj2 (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r r) eq_refl) in E.
      discriminate E.
  Qed.

  Lemma keep_same (l r : rtm) : l = r -> keep l r = [].
  Proof.
    intros ->. unfold Spec.eval_trans.eval_keep.
    rewrite (proj2 (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r r) eq_refl).
    reflexivity.
  Qed.

  Lemma map_comb {A B : Type}
      (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
      (l : list A) (bs : list B) :
    Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs ->
    forall a b, In (a, b) (combine l bs) -> In a l /\ f a = Spec.eval_inst.ev_ok b.
  Proof.
    induction l as [|a0 l IH] in bs |- *; cbn [Spec.eval_inst.ev_map].
    - intros H a b Hin. destruct bs; cbn in Hin; contradiction.
    - intros H a b Hin.
      destruct (f a0) as [b0|w] eqn:Hfa; [|discriminate H].
      destruct (Spec.eval_inst.ev_map f l) as [bs'|w'] eqn:Hl; [|discriminate H].
      injection H as <-. cbn [combine] in Hin.
      destruct Hin as [Heq|Hin].
      + injection Heq as <- <-. split; [left; reflexivity | exact Hfa].
      + destruct (IH bs' eq_refl a b Hin) as [H1 H2].
        split; [right; exact H1 | exact H2].
  Qed.

  Lemma f2_r {X Y : Type} (P : X -> Y -> Prop) (l1 : list X) (l2 : list Y) :
    Forall2 P l1 l2 -> forall y, In y l2 -> exists x, In x l1 /\ P x y.
  Proof.
    intros H. induction H as [|x0 y0 l1 l2 Hp Hr IH]; intros y Hy; [contradiction|].
    destruct Hy as [<-|Hy].
    - exists x0. split; [left; reflexivity | exact Hp].
    - destruct (IH y Hy) as [x [Hx Hpx]]. exists x. split; [right; exact Hx | exact Hpx].
  Qed.

  Lemma rows_gens (o : eo) (r : row) :
    In r (List.concat (map (fun p => snd (snd p)) (Spec.eval_inst.evo_ens o))) ->
    In r (map fst (Spec.eval_trans.eval_inst_gens o)).
  Proof.
    intros H. apply in_concat in H as [l [Hl Hr]].
    apply in_map_iff in Hl as [p [<- Hp]].
    unfold Spec.eval_trans.eval_inst_gens. apply in_map_iff.
    exists (r, fst p). split; [reflexivity|].
    apply in_concat. exists (map (fun r0 => (r0, fst p)) (snd (snd p))). split.
    - apply in_map_iff. exists p. split; [reflexivity | exact Hp].
    - apply in_map_iff. exists r. split; [reflexivity | exact Hr].
  Qed.

  (* a foreign-key equation of the raw run is in its equation list *)
  Lemma fk_eq_in (ens : list (En2 * (list V * list row))) (rows : list row)
      (fks : list (list (Fk2 * row))) (atts : list (list (Att2 * ttm)))
      (A : talg V Ty Sym Sk Att1 Obj) (e : list ieq) r kys k y :
    length atts = length rows ->
    ieqs (Spec.eval_inst.mk_eval_out ens (combine rows fks) (combine rows atts) A) = inl e ->
    In (r, kys) (combine rows fks) -> In (k, y) kys ->
    In (Spec.base_instance.Build_inst_eq (t_fk k (t_gen r)) (t_gen y)) e.
  Proof.
    intros Latts H Hr Hky.
    destruct (combine_partner _ _ _ r kys Latts Hr) as [z Hz].
    unfold Spec.eval_trans.eval_inst_eqs in H.
    cbn [Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts Spec.eval_inst.evo_ens
         Spec.eval_inst.evo_talg] in H.
    apply split_inl in H as [g2 [E2 Hrest]].
    apply split_inl in Hrest as [g3 [E3 Heq]].
    injection Heq as <-.
    destruct (sum_map_in (a := ((r, kys), (r, z))) E2 Hz) as [x [Hx Hxg2]].
    cbn beta in Hx.
    unfold Spec.eval_trans.eval_row_eqs in Hx.
    cbn [fst snd] in Hx.
    apply split_inl in Hx as [ag [_ Hx]].
    injection Hx as Hx.
    apply in_or_app. left. apply in_concat. exists x. split; [exact Hxg2 |].
    rewrite <- Hx. apply in_or_app. left. apply in_concat.
    refine (ex_intro _ _ (conj (in_map _ _ _ Hky) ?[Hi])).
    cbn [fst snd Spec.eval_trans.eval_keep term_eqb].
    left. reflexivity.
  Qed.


  Local Abbreviation reprT_names' :=
    (reprT_names V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation has_gen_iff' :=
    (has_gen_iff V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation reprT_inj' := (reprT_inj V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation HEt := (HE V Ty Sym Sk Att1 Obj).
  Local Abbreviation tvn :=
    (tn_value_names_e V Ty Sym Sk Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
       Sk_eq_dec Obj_eq_dec).
  Local Abbreviation simp := (ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tables := (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation KR := (fun R : simp => map fst (talg_sks (ts_talg R))).
  Local Abbreviation simplify :=
    (talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation intoY :=
    (Spec.eval_inst_simp.eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec).

  Lemma keep_nil (l r : rtm) : keep l r = [] -> l = r.
  Proof.
    unfold Spec.eval_trans.eval_keep.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec)
      (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) Obj_eq_dec l r) eqn:E; [|discriminate].
    intros _. exact (proj1 (term_eqb_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l r) E).
  Qed.

  Lemma HN_of_closed (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (o : eo) (e : list ieq) :
    ieqs o = inl e ->
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (Spec.eval_trans.eval_inst_pres Q o e) = true ->
    HEt (map fst (talg_sks (Spec.eval_inst.evo_talg o))) (talg_eqs (Spec.eval_inst.evo_talg o)).
  Proof.
    intros H Hc l r Hlr.
    unfold Spec.eval_trans.eval_inst_eqs in H.
    apply split_inl in H as [g2 [E2 Hrest]].
    apply split_inl in Hrest as [g3 [E3 Heq]].
    injection Heq as <-.
    destruct (sum_map_in (a := (l, r)) E3 Hlr) as [x [Hx Hxg3]].
    cbn beta in Hx. cbn [fst snd] in Hx.
    destruct (Spec.eval_trans.eval_reprT l : rtm + ttm) as [l'|b] eqn:El; [|discriminate].
    destruct (Spec.eval_trans.eval_reprT r : rtm + ttm) as [r'|b] eqn:Er; [|discriminate].
    injection Hx as <-.
    destruct (keep l' r') as [|x0 xs] eqn:Ek.
    - left. pose proof (keep_nil l' r' Ek) as Hlr'. subst r'. exact (reprT_inj' l r l' El Er).
    - right.
      assert (Hin : In x0 (keep l' r')) by (rewrite Ek; left; reflexivity).
      destruct (keep_in l' r' x0 Hin) as [-> _].
      assert (HI : In (Spec.base_instance.Build_inst_eq l' r') (List.concat g2 ++ List.concat g3)).
      { apply in_or_app. right. apply in_concat. exists (Spec.base_instance.Build_inst_eq l' r' :: xs). split; [exact Hxg3|left; reflexivity]. }
      unfold esr_closed in Hc. rewrite forallb_forall in Hc.
      specialize (Hc _ HI).
      apply andb_prop in Hc as [H1 H2].
      cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in H1, H2.
      split.
      + exact (proj1 (reprT_names' _ l l' El) H1).
      + exact (proj1 (reprT_names' _ r r' Er) H2).
  Qed.

  Lemma val_names (A : talg V Ty Sym Sk Att1 Obj) reduction (R : simp) (y : talg_gen Sk Att1) t :
    HEt (map fst (talg_sks A)) (talg_eqs A) ->
    simplify A reduction = ts_ok R ->
    ts_value Att1_eq_dec Sk_eq_dec R y = Some t -> nIn (KR R) t.
  Proof. intros HN Hs Hv. exact (tvn A reduction R y t HN Hs Hv). Qed.

  Lemma intoY_names (A : talg V Ty Sym Sk Att1 Obj) reduction (R : simp) (T : tables) (t : tm) :
    HEt (map fst (talg_sks A)) (talg_eqs A) ->
    simplify A reduction = ts_ok R ->
    forall v, intoY T R t = Spec.eval_inst.ev_ok v -> nIn (KR R) v.
  Proof.
    intros HN Hs. revert t.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall v, intoY T R t = Spec.eval_inst.ev_ok v -> nIn (KR R) v)
      _ _ _ _ _ _ _);
      [intros x|intros f args IH|intros a arg _|intros k arg _|intros g|intros s|intros o ty];
      intros v H.
    - cbn [Spec.eval_inst_simp.eis_intoY] in H. injection H as <-.
      intros z Hz. cbn in Hz. contradiction.
    - cbn [Spec.eval_inst_simp.eis_intoY] in H.
      apply bind_ok_inv in H as [args' [Hgo H]]. injection H as <-.
      enough (Hf : Forall (nIn (KR R)) args').
      { intros z Hz. cbn [sk_names] in Hz. apply in_flat_map in Hz as [a [Ha Hz]].
        exact (proj1 (Forall_forall _ _) Hf a Ha z Hz). }
      revert args' Hgo. induction IH as [|u us Hu Hus IHus]; intros args' Hgo.
      + cbn in Hgo. injection Hgo as <-. constructor.
      + cbn in Hgo.
        apply bind_ok_inv in Hgo as [u' [Hu' Hgo]].
        apply bind_ok_inv in Hgo as [us' [Hus' Hgo]].
        injection Hgo as <-. constructor; [exact (Hu u' Hu') | exact (IHus us' Hus')].
    - cbn [Spec.eval_inst_simp.eis_intoY] in H.
      apply bind_ok_inv in H as [x [_ H]].
      unfold Spec.eval_inst_simp.eis_att_value, Spec.eval_inst.ev_of_option in H.
      destruct (ts_att_value Att1_eq_dec Sk_eq_dec R x a) as [t|] eqn:E; [|discriminate].
      injection H as <-. exact (val_names A reduction R _ t HN Hs E).
    - cbn [Spec.eval_inst_simp.eis_intoY] in H. discriminate H.
    - cbn [Spec.eval_inst_simp.eis_intoY] in H. discriminate H.
    - cbn [Spec.eval_inst_simp.eis_intoY] in H.
      unfold Spec.eval_inst_simp.eis_sk_value, Spec.eval_inst.ev_of_option in H.
      destruct (ts_sk_value Att1_eq_dec Sk_eq_dec R s) as [t|] eqn:E; [|discriminate].
      injection H as <-. exact (val_names A reduction R _ t HN Hs E).
    - cbn [Spec.eval_inst_simp.eis_intoY] in H. injection H as <-.
      intros z Hz. cbn in Hz. contradiction.
  Qed.

  Lemma eis_att_names (A : talg V Ty Sym Sk Att1 Obj) reduction (R : simp)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) (T : tables) a r v :
    HEt (map fst (talg_sks A)) (talg_eqs A) ->
    simplify A reduction = ts_ok R ->
    Spec.eval_inst_simp.eis_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
      Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R a r
      = Spec.eval_inst.ev_ok v -> nIn (KR R) v.
  Proof.
    intros HN Hs H. unfold Spec.eval_inst_simp.eis_att in H.
    apply bind_ok_inv in H as [ret [_ H]].
    apply bind_ok_inv in H as [x1 [_ H]].
    apply bind_ok_inv in H as [l [_ H]].
    exact (intoY_names A reduction R T l HN Hs v H).
  Qed.

  Lemma eqs_cases (o : eo) (e : list ieq) (x : ieq) :
    ieqs o = inl e -> In x e ->
    (exists pf pa, In (pf, pa) (combine (Spec.eval_inst.evo_fks o) (Spec.eval_inst.evo_atts o)) /\
       ((exists kr, In kr (snd pf) /\
           x = Spec.base_instance.Build_inst_eq (t_fk (fst kr) (t_gen (fst pf))) (t_gen (snd kr))) \/
        (exists av v, In av (snd pa) /\ (Spec.eval_trans.eval_reprT (snd av) : rtm + ttm) = inl v /\
           x = Spec.base_instance.Build_inst_eq (t_att (fst av) (t_gen (fst pa))) v)))
    \/
    (exists a b a' b', In (a, b) (talg_eqs (Spec.eval_inst.evo_talg o)) /\
       (Spec.eval_trans.eval_reprT a : rtm + ttm) = inl a' /\
       (Spec.eval_trans.eval_reprT b : rtm + ttm) = inl b' /\ a' <> b' /\
       x = Spec.base_instance.Build_inst_eq a' b').
  Proof.
    intros H Hx. unfold Spec.eval_trans.eval_inst_eqs in H.
    apply split_inl in H as [g2 [E2 Hrest]].
    apply split_inl in Hrest as [g3 [E3 Heq]].
    injection Heq as <-.
    apply in_app_or in Hx as [Hx|Hx].
    - left. apply in_concat in Hx as [l [Hl Hx]].
      destruct (esm_rev _ _ _ _ E2 Hl) as [[pf pa] [Hp Hf]].
      exists pf, pa. split; [exact Hp|].
      cbn beta in Hf. unfold Spec.eval_trans.eval_row_eqs in Hf.
      apply split_inl in Hf as [ag [Hag Hf]].
      injection Hf as <-.
      apply in_app_or in Hx as [Hx|Hx].
      + left. apply in_concat in Hx as [l' [Hl' Hx']].
        apply in_map_iff in Hl' as [kr [<- Hkr]].
        exists kr. split; [exact Hkr|].
        exact (proj1 (keep_in _ _ _ Hx')).
      + right. apply in_concat in Hx as [l' [Hl' Hx']].
        destruct (esm_rev _ _ _ _ Hag Hl') as [av [Hav Hfav]].
        cbn beta in Hfav.
        destruct (Spec.eval_trans.eval_reprT (snd av) : rtm + ttm) as [v|b] eqn:Ev; [|discriminate].
        injection Hfav as <-.
        exists av, v. split; [exact Hav|]. split; [exact Ev|].
        exact (proj1 (keep_in _ _ _ Hx')).
    - right. apply in_concat in Hx as [l [Hl Hx]].
      destruct (esm_rev _ _ _ _ E3 Hl) as [[a b] [Hab Hf]].
      cbn beta in Hf. cbn [fst snd] in Hf.
      destruct (Spec.eval_trans.eval_reprT a : rtm + ttm) as [a'|c] eqn:Ea; [|discriminate].
      destruct (Spec.eval_trans.eval_reprT b : rtm + ttm) as [b'|c] eqn:Eb; [|discriminate].
      injection Hf as <-.
      exists a, b, a', b'. repeat split; try assumption.
      + exact (proj2 (keep_in _ _ _ Hx)).
      + exact (proj1 (keep_in _ _ _ Hx)).
  Qed.


  Local Abbreviation tne :=
    (tn_names_end_e V Ty Sym Sk Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
       Sk_eq_dec Obj_eq_dec).

  Lemma core (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) (T : tables)
      (A : talg V Ty Sym Sk Att1 Obj)
      (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      reduction (R : simp) (o1 o2 : eo) (e1 e2 : list ieq) :
    simplify A reduction = ts_ok R ->
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = Spec.eval_inst.ev_ok o1 ->
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q = Spec.eval_inst.ev_ok o2 ->
    ieqs o1 = inl e1 -> ieqs o2 = inl e2 ->
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (Spec.eval_trans.eval_inst_pres Q o1 e1) = true ->
    Forall2 (fun p1 p2 =>
        fst p1 = fst p2 /\
        Forall2 (fun kr1 kr2 =>
            fst kr1 = fst kr2 /\
            (esr_row_inl (snd kr1) -> snd kr1 = snd kr2))
          (snd p1) (snd p2))
      (Spec.eval_inst.evo_fks o1) (Spec.eval_inst.evo_fks o2) ->
    (forall r kys k y, In (r, kys) (Spec.eval_inst.evo_fks o1) -> In (k, y) kys ->
       esr_row_inl y) ->
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec (Spec.eval_trans.eval_inst_pres Q o2 e2) = true.
  Proof.
    intros Hs Hraw Hsrun He1 He2 Hc Hrel Hfkt.
    pose proof (HN_of_closed Q o1 e1 He1 Hc) as HN.
    unfold Spec.eval_inst.eval_inst in Hraw.
    apply bind_ok_inv in Hraw as [ens1 [Hens1 H1]]. cbv beta zeta in H1.
    apply bind_ok_inv in H1 as [fks1 [Hfks1 H2]]. cbv beta zeta in H2.
    apply bind_ok_inv in H2 as [atts1 [Hatts1 H3]]. cbv beta zeta in H3.
    injection H3 as H3. subst o1.
    unfold Spec.eval_inst_simp.eval_inst_simp in Hsrun.
    apply bind_ok_inv in Hsrun as [ens2 [Hens2 H1']]. cbv beta zeta in H1'.
    apply bind_ok_inv in H1' as [fks2 [Hfks2 H2']]. cbv beta zeta in H2'.
    apply bind_ok_inv in H2' as [atts2 [Hatts2 H3']]. cbv beta zeta in H3'.
    injection H3' as H3'. subst o2.
    rewrite Hens1 in Hens2. injection Hens2 as Hee. subst ens2.
    apply map_len in Hatts1 as Latts1.
    cbn [Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts Spec.eval_inst.evo_ens
         Spec.eval_inst.evo_talg] in *.
    unfold esr_closed. rewrite forallb_forall. intros x Hx.
    cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_eqs] in Hx.
    destruct (eqs_cases _ _ _ He2 Hx) as
      [(pf & pa & Hp & [(kr & Hkr & ->)|(av & v & Hav & Ev & ->)])
      |(a & b & a' & b' & Hab & Ea & Eb & Hne & ->)].
    - cbn [Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts] in Hp.
      pose proof (in_combine_l _ _ _ _ Hp) as Hpf.
      destruct pf as [r kys]. destruct kr as [k y].
      cbn [fst snd Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs esr_names_ok].
      apply andb_true_intro. split.
      + apply (proj2 (has_gen_iff' _ _)).
        exact (rows_gens (Spec.eval_inst.mk_eval_out ens1 (combine _ fks2) (combine _ atts2) (ts_talg R))
                 r (in_combine_l _ _ _ _ Hpf)).
      + destruct (f2_r _ _ _ Hrel (r, kys) Hpf) as [[r1 kys1] [Hin1 [Hr1 Hk]]].
        cbn [fst snd] in Hr1, Hk.
        destruct (f2_r _ _ _ Hk (k, y) Hkr) as [[k1 y1] [Hin2 [Hk1 Hy1]]].
        cbn [fst snd] in Hk1, Hy1. subst r1 k1.
        pose proof (Hfkt r kys1 k y1 Hin1 Hin2) as Hinl.
        assert (Hyy : y1 = y) by (apply Hy1; exact Hinl). subst y1.
        pose proof (fk_eq_in _ _ _ _ _ _ _ _ _ _ Latts1 He1 Hin1 Hin2) as Heq.
        unfold esr_closed in Hc. rewrite forallb_forall in Hc.
        specialize (Hc _ Heq). apply andb_prop in Hc as [_ Hc].
        cbn [Spec.base_instance.ieq_rhs esr_names_ok] in Hc.
        exact (proj2 (has_gen_iff' _ _) (proj1 (has_gen_iff' _ _) Hc)).
    - cbn [Spec.eval_inst.evo_fks Spec.eval_inst.evo_atts] in Hp.
      pose proof (in_combine_r _ _ _ _ Hp) as Hpa.
      destruct pa as [r' avs]. destruct av as [a w].
      cbn [fst snd Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs esr_names_ok].
      apply andb_true_intro. split.
      + apply (proj2 (has_gen_iff' _ _)).
        exact (rows_gens (Spec.eval_inst.mk_eval_out ens1 (combine _ fks2) (combine _ atts2) (ts_talg R))
                 r' (in_combine_l _ _ _ _ Hpa)).
      + apply (proj2 (reprT_names' _ w v Ev)).
        destruct (map_comb _ _ _ Hatts2 r' avs Hpa) as [_ Hf].
        cbn beta in Hf.
        destruct (map_ok_in V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _ _ _ Hf (a, w) Hav) as [a0 [_ Hf2]].
        cbn beta in Hf2.
        apply bind_ok_inv in Hf2 as [w0 [Hw0 Hf3]].
        injection Hf3 as <- <-.
        exact (eis_att_names A reduction R Q T a0 r' w0 HN Hs Hw0).
    - cbn [Spec.eval_inst.evo_talg] in Hab.
      destruct (proj1 (tne A reduction R HN Hs) a b Hab) as [Hab'|[Ha Hb]].
      + subst b. rewrite Ea in Eb. injection Eb as Eb. exfalso. exact (Hne Eb).
      + cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
        apply andb_true_intro. split.
        * apply (proj2 (reprT_names' _ a a' Ea)). exact Ha.
        * apply (proj2 (reprT_names' _ b b' Eb)). exact Hb.
  Qed.

End PartC.

Lemma step_P2_closed_proof : step_P2_closed.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Q T A q reduction R o1 o2 e1 e2.
  cbv zeta.
  intros H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed.
  refine (core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Q T A q reduction R o1 o2 e1 e2 H_simp H_raw H_srun H_eqs1 H_eqs2
    H_closed _ _).
  - exact (Proofs.eval_simp_raw_iso_step_fks_related.step_fks_related_proof V Ty Sym En1 Fk1
      Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 H_raw H_srun).
  - exact (step_fk_targets_inl_proof V Ty Sym En1 Fk1
      Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      Q T A q reduction R o1 o2 e1 e2 H_raw H_eqs1 H_closed).
Qed.
