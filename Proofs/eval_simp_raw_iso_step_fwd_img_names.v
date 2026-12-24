(* step_fwd_img_names: every null image of esr_fwd names only generators
   and nulls of P2.  Part 1 below re-proves the "names" fact of
   eval_simp_raw_iso_talg.v (tn_names_end) with the weaker hypothesis that
   only A's non-identical equations name A's nulls: that is all the closed
   presentation P1 gives (an equation a = a is not listed). *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify.
From CqlCoq Require Import Proofs.base_term Proofs.base_talg_simplify
  Proofs.eval_simp_raw_iso_nv Proofs.eval_simp_raw_iso_talg.
From CqlCoq Require Spec.eval_trans.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

#[local] Arguments tsp_geqb_true {Sk Att} {Att_eq_dec Sk_eq_dec} x y.
#[local] Arguments tsp_mem_iff {Ty Sk Att} {Att_eq_dec Sk_eq_dec} y sks.
#[local] Arguments tsp_lookup_some {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} s y t _.
#[local] Arguments tsp_inv_init {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} A.
#[local] Arguments tsp_inv_step {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} sks0 A s A' s' _ _.
#[local] Arguments tsp_round_changed {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} A s A' s' _.
#[local] Arguments tsp_rewrite_all_prop {V Ty Sym Sk Att Obj} {V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec} P s eqs kept cl kept' cl' _ _ _ x _.
#[local] Arguments tsp_define_good {V Ty Sym Sk Att Obj} {Att_eq_dec Sk_eq_dec} sks0 st e b st' _ _.

Section W.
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
  Local Abbreviation def1 := (ts_define Att_eq_dec Sk_eq_dec).
  Local Abbreviation defall := (ts_define_all Att_eq_dec Sk_eq_dec).
  Local Abbreviation round := (ts_round V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation tinv := (tsp_inv V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec).
  Local Abbreviation names_in := (names_in V Ty Sym Sk Att Obj).
  Local Abbreviation keys l := (map fst l).

  Definition WE (K : list tgen) (l r : ttm) : Prop :=
    l = r \/ (names_in K l /\ names_in K r).

  Lemma w_define sks0 st e b st' :
    WE (keys sks0) (fst e) (snd e) ->
    Q2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0 st ->
    def1 st e = (b, st') -> Q2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0 st'.
  Proof.
    intros [Heq|[H1 H2]] Hq H.
    - destruct (define_char2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec st e b st' H)
        as [[_ ->]|[_ [y [r [_ [_ [Hr Hrw]]]]]]]; [exact Hq|].
      exfalso. rewrite Heq in Hrw.
      destruct Hrw as [[-> E]|[-> E]]; rewrite E in Hr;
        pose proof (proj2 (occ_names V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec y (t_sk y)) (or_introl eq_refl)) as Hc;
        rewrite Hc in Hr; discriminate.
    - exact (l2_define V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0 st e b st' H1 H2 Hq H).
  Qed.

  Lemma w_defall sks0 eqs st b st' :
    (forall l r, In (l, r) eqs -> WE (keys sks0) l r) ->
    Q2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0 st -> defall st eqs = (b, st') ->
    Q2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0 st'.
  Proof.
    intros HN Hq H.
    refine (defall_inv V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec
              (Q2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0) eqs _ st b st' Hq H).
    intros st0 e b0 st0' Hq0 Hin Hd. destruct e as [l r].
    exact (w_define sks0 st0 (l, r) b0 st0' (HN l r Hin) Hq0 Hd).
  Qed.

  Definition Inv2w (sks0 : list (tgen * Ty)) (A : ta) (s : sub) : Prop :=
    tinv sks0 A s /\
    (forall l r, In (l, r) (talg_eqs A) -> WE (keys (talg_sks A)) l r) /\
    (forall z u, In (z, u) s -> names_in (keys (talg_sks A)) u).

  Lemma w_step sks0 (A A' : ta) (s s' : sub) :
    Inv2w sks0 A s -> round A s = ts_changed A' s' -> Inv2w sks0 A' s'.
  Proof.
    intros [Hi [HE Hs]] H0. pose proof (tsp_round_changed A s A' s' H0) as H.
    destruct H as [Hd [cl Hr]].
    assert (HE0 : forall l r, In (l, r) (talg_eqs A) -> WE (keys sks0) l r).
    { intros l r Hin. destruct (HE l r Hin) as [E|[H1 H2]]; [left; exact E|right].
      destruct Hi as [[Hg _] _].
      split; intros x Hx; apply (proj2 (Hg x)); left; [exact (H1 x Hx)|exact (H2 x Hx)]. }
    assert (Hq : Q2 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec sks0 (talg_sks A', s')).
    { refine (w_defall sks0 (talg_eqs A) (talg_sks A, s) true (talg_sks A', s') HE0 _ Hd).
      split; [exact (proj1 Hi)|]. exact Hs. }
    destruct Hq as [Hg' Hs']. cbn [fst snd] in Hg', Hs'.
    split; [exact (tsp_inv_step sks0 A s A' s' Hi H0)|]. split; [|exact Hs'].
    intros l r Hin.
    refine (tsp_rewrite_all_prop
              (fun x => WE (keys (talg_sks A')) (fst x) (snd x))
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros e Hin'. destruct e as [l0 r0]. cbn [fst snd].
      destruct (HE0 l0 r0 Hin') as [E|[H1 H2]].
      + left. rewrite E. reflexivity.
      + right. split.
        * exact (names_simpl V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec _ _ _ _ (fun z Hz => proj1 (proj1 Hg' z) Hz) Hs' H1).
        * exact (names_simpl V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec _ _ _ _ (fun z Hz => proj1 (proj1 Hg' z) Hz) Hs' H2).
  Qed.

  Lemma w_defs_names (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    (forall l r, In (l, r) (talg_eqs A) -> WE (keys (talg_sks A)) l r) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    (forall z u, In (z, u) (ts_defs R) -> names_in (keys (talg_sks (ts_talg R))) u).
  Proof.
    intros HN H. unfold talg_simplify in H.
    pose proof (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Att_eq_dec Sk_eq_dec Obj_eq_dec (Inv2w (talg_sks A))
              (fun A1 s1 A2 s2 Hp Hr => w_step (talg_sks A) A1 A2 s1 s2 Hp Hr)
              (S (length (talg_sks A))) reduction A [] R) as Hall.
    assert (Hi : Inv2w (talg_sks A) A []).
    { split; [exact (tsp_inv_init A)|]. split; [exact HN|]. intros z u []. }
    destruct (Hall Hi H) as [_ [_ Hres]]. exact Hres.
  Qed.

  Lemma w_value_names (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) (y : tgen) (t : ttm) :
    (forall l r, In (l, r) (talg_eqs A) -> WE (keys (talg_sks A)) l r) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    ts_value Att_eq_dec Sk_eq_dec R y = Some t ->
    names_in (keys (talg_sks (ts_talg R))) t.
  Proof.
    intros HN H Hv. unfold ts_value in Hv.
    destruct (ts_lookup Att_eq_dec Sk_eq_dec (ts_defs R) y) eqn:E.
    - injection Hv as <-. apply tsp_lookup_some in E.
      exact (w_defs_names A reduction R HN H _ _ E).
    - destruct (ts_mem Att_eq_dec Sk_eq_dec y (talg_sks (ts_talg R))) eqn:Em; [|discriminate].
      injection Hv as <-. apply tsp_mem_iff in Em.
      intros x [<-|[]]. exact Em.
  Qed.
End W.

(* ------------------------------------------------------------------ *)
(* Part 2: reprT.                                                      *)
(* ------------------------------------------------------------------ *)

Section Rt.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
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
  Local Abbreviation nok := (esr_names_ok (Fk2 := Fk2) (Att2 := Att2) V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma nok_sym (P : pres) f (a : list rtm) :
    nok P (Spec.base_term.t_sym f a) = forallb (nok P) a.
  Proof.
    induction a as [|x a IH]; [reflexivity|].
    cbn [forallb]. rewrite <- IH. reflexivity.
  Qed.

  Lemma has_sk_iff (P : pres) y :
    esr_has_sk (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1) Att1_eq_dec Sk_eq_dec P y = true
    <-> In y (map fst (Spec.base_instance.inst_sks P)).
  Proof.
    unfold esr_has_sk. rewrite existsb_exists. split.
    - intros [p [Hp H]]. destruct (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec y (fst p)) as [E|]; [|discriminate].
      rewrite E. apply in_map. exact Hp.
    - intro H. apply in_map_iff in H. destruct H as [p [<- Hp]].
      exists p. split; [exact Hp|].
      destruct (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec (fst p) (fst p)) as [|N]; [reflexivity|].
      exfalso. apply N. reflexivity.
  Qed.

  Lemma rgo_names (P : pres) (args : list ttm) a :
    Forall (fun t => forall u, (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u ->
              (nok P u = true <-> names_in V Ty Sym Sk Att1 Obj (map fst (Spec.base_instance.inst_sks P)) t)) args ->
    rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args = inl a ->
    (forallb (nok P) a = true <->
     forall x, In x (flat_map (sk_names V Ty Sym Sk Att1 Obj) args) -> In x (map fst (Spec.base_instance.inst_sks P))).
  Proof.
    revert a. induction args as [|t args IH]; intros a HF H; cbn [rgo] in H.
    - injection H as <-. cbn. split; [intros _ x []|reflexivity].
    - inversion HF as [|? ? H1 H2]; subst.
      destruct (Spec.eval_trans.eval_reprT t : rtm + ttm) as [u'|b] eqn:E1; [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [us'|b] eqn:E2; [|discriminate].
      injection H as <-. cbn [forallb flat_map].
      specialize (IH us' H2 eq_refl). pose proof (H1 u' eq_refl) as H3.
      rewrite andb_true_iff, H3, IH. split.
      + intros [Ha Hb] x Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [exact (Ha x Hx)|exact (Hb x Hx)].
      + intros Hall. split; intros x Hx; apply Hall; apply in_or_app; [left|right]; exact Hx.
  Qed.

  Lemma rep_names (P : pres) (t : ttm) u :
    (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u ->
    (nok P u = true <-> names_in V Ty Sym Sk Att1 Obj (map fst (Spec.base_instance.inst_sks P)) t).
  Proof.
    revert u. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intros u H.
    - discriminate.
    - rewrite reprT_sym in H.
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [a|b] eqn:E; [|discriminate].
      injection H as <-. rewrite nok_sym.
      exact (rgo_names P args a IH E).
    - injection H as <-. cbn [esr_names_ok]. rewrite (has_sk_iff P z).
      unfold names_in. cbn [sk_names]. split.
      + intros Hz x [<-|[]]. exact Hz.
      + intro Hn. apply Hn. left. reflexivity.
    - injection H as <-. cbn [esr_names_ok]. split; [intros _ x []|reflexivity].
  Qed.

  Lemma rgo_inj (args args' : list ttm) a :
    Forall (fun t => forall t' u, (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u ->
              (Spec.eval_trans.eval_reprT t' : rtm + ttm) = inl u -> t = t') args ->
    rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args = inl a ->
    rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args' = inl a -> args = args'.
  Proof.
    revert args' a. induction args as [|t args IH]; intros args' a HF H H'.
    - cbn [rgo] in H. injection H as <-. destruct args' as [|t' args']; [reflexivity|].
      cbn [rgo] in H'. destruct (Spec.eval_trans.eval_reprT t' : rtm + ttm); [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args'); discriminate.
    - cbn [rgo] in H. inversion HF as [|? ? H1 H2]; subst.
      destruct (Spec.eval_trans.eval_reprT t : rtm + ttm) as [u1|b] eqn:E1; [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [us1|b] eqn:E2; [|discriminate].
      injection H as <-.
      destruct args' as [|t' args']; [cbn [rgo] in H'; discriminate|].
      cbn [rgo] in H'.
      destruct (Spec.eval_trans.eval_reprT t' : rtm + ttm) as [u2|b] eqn:E3; [|discriminate].
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args') as [us2|b] eqn:E4; [|discriminate].
      injection H' as Hu Hus.
      subst u2 us2.
      rewrite (H1 t' u1 eq_refl E3). rewrite (IH args' us1 H2 eq_refl E4). reflexivity.
  Qed.

  Lemma rep_inj (t t' : ttm) u :
    (Spec.eval_trans.eval_reprT t : rtm + ttm) = inl u ->
    (Spec.eval_trans.eval_reprT t' : rtm + ttm) = inl u -> t = t'.
  Proof.
    revert t' u. induction t as [x|f args IH|z|o ty] using tsp_ttm_ind; intros t' u H H'.
    - discriminate.
    - rewrite reprT_sym in H.
      destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args) as [a|b] eqn:E; [|discriminate].
      injection H as <-.
      destruct t' as [x|f' args'|a0 u0|k u0|g|z|o ty].
      + discriminate.
      + rewrite reprT_sym in H'.
        destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args') as [a'|b] eqn:E'; [|discriminate].
        injection H' as Hf Ha. subst f' a'.
        rewrite (rgo_inj args args' a IH E E'). reflexivity.
      + destruct a0.
      + destruct k.
      + destruct g.
      + discriminate.
      + discriminate.
    - injection H as <-.
      destruct t' as [x|f' args'|a0 u0|k u0|g|z'|o ty].
      + discriminate.
      + rewrite reprT_sym in H'. destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args'); discriminate.
      + destruct a0.
      + destruct k.
      + destruct g.
      + injection H' as <-. reflexivity.
      + discriminate.
    - injection H as <-.
      destruct t' as [x|f' args'|a0 u0|k u0|g|z'|o' ty'].
      + discriminate.
      + rewrite reprT_sym in H'. destruct (rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj args'); discriminate.
      + destruct a0.
      + destruct k.
      + destruct g.
      + discriminate.
      + injection H' as <- <-. reflexivity.
  Qed.

  Lemma esm_in {A B : Type} (f : A -> B + ttm) (l : list A) xs :
    Spec.eval_trans.eval_sum_map f l = inl xs ->
    forall a x, In a l -> f a = inl x -> In x xs.
  Proof.
    revert xs. induction l as [|a l IH]; intros xs H a0 x Ha Hf; [destruct Ha|].
    cbn [Spec.eval_trans.eval_sum_map] in H.
    destruct (f a) as [x1|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map f l) as [xs'|b] eqn:E2; [|discriminate].
    injection H as <-. destruct Ha as [<-|Ha].
    - rewrite E1 in Hf. injection Hf as <-. left. reflexivity.
    - right. exact (IH xs' eq_refl a0 x Ha Hf).
  Qed.

  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  Local Abbreviation RD := (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation YD := (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).

  Lemma keep_cons (a b : rtm) x :
    In x (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec a b) ->
    a <> b /\ x = Spec.base_instance.Build_inst_eq a b.
  Proof.
    unfold Spec.eval_trans.eval_keep.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a b) eqn:E; [intros []|].
    intros [<-|[]]. split; [|reflexivity]. intro Hab. subst b.
    rewrite (proj2 (term_eqb_correct_proof V Ty Sym Fk2 Att2 row ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a a) eq_refl) in E. discriminate.
  Qed.

  Lemma keep_in (a b : rtm) :
    a <> b ->
    In (Spec.base_instance.Build_inst_eq a b)
      (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec a b).
  Proof.
    intro Hne. unfold Spec.eval_trans.eval_keep.
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a b) eqn:E.
    - exfalso. apply Hne.
      exact (proj1 (term_eqb_correct_proof V Ty Sym Fk2 Att2 row ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a b) E).
    - left. reflexivity.
  Qed.

  Lemma hn_closed (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (o1 : Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) e1 (A : talg V Ty Sym Sk Att1 Obj) :
    Spec.eval_inst.evo_talg o1 = A ->
    Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec o1 = inl e1 ->
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (Spec.eval_trans.eval_inst_pres Q o1 e1) = true ->
    forall l r, In (l, r) (talg_eqs A) ->
      WE V Ty Sym Sk Att1 Obj (map fst (talg_sks A)) l r.
  Proof.
    intros Ht1 Heq Hcl l r Hin.
    unfold Spec.eval_trans.eval_inst_eqs in Heq.
    destruct (Spec.eval_trans.eval_sum_map _ _) as [g2|b] eqn:E1; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (talg_eqs _)) as [g3|b] eqn:E2; [|discriminate].
    injection Heq as <-.
    rewrite Ht1 in E2.
    destruct (Spec.eval_trans.eval_reprT l : rtm + ttm) as [a|b] eqn:E3.
    2:{ exfalso. destruct (esm_inl V Ty Sym Att1 Sk Obj _ _ _ E2 (l, r) Hin) as [x Hx].
        cbn [fst snd] in Hx. rewrite E3 in Hx. discriminate. }
    destruct (Spec.eval_trans.eval_reprT r : rtm + ttm) as [b'|b] eqn:E4.
    2:{ exfalso. destruct (esm_inl V Ty Sym Att1 Sk Obj _ _ _ E2 (l, r) Hin) as [x Hx].
        cbn [fst snd] in Hx. rewrite E3, E4 in Hx. discriminate. }
    destruct (term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a b') eqn:Eab.
    - left. apply (rep_inj l r a E3).
      rewrite (proj1 (term_eqb_correct_proof V Ty Sym Fk2 Att2 row ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a b') Eab). exact E4.
    - right.
      assert (Hne : a <> b').
      { intro Hab. subst b'. rewrite (proj2 (term_eqb_correct_proof V Ty Sym Fk2 Att2 row ygen Obj V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec RD YD Obj_eq_dec a a) eq_refl) in Eab. discriminate. }
      assert (Hk : In (Spec.base_instance.Build_inst_eq a b') (Spec.base_instance.inst_eqs (Spec.eval_trans.eval_inst_pres Q o1 (concat g2 ++ concat g3)))).
      { cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_eqs]. apply in_or_app. right.
        apply in_concat. exists (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec a b'). split.
        - refine (esm_in _ _ _ E2 (l, r) _ Hin _).
          cbn [fst snd]. rewrite E3, E4. reflexivity.
        - exact (keep_in a b' Hne). }
      unfold esr_closed in Hcl. rewrite forallb_forall in Hcl.
      pose proof (Hcl _ Hk) as Hc. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Hc.
      apply andb_prop in Hc. destruct Hc as [Hc1 Hc2].
      split.
      + pose proof (proj1 (rep_names _ l a E3) Hc1) as H. cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_sks] in H. rewrite Ht1 in H. exact H.
      + pose proof (proj1 (rep_names _ r b' E4) Hc2) as H. cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_sks] in H. rewrite Ht1 in H. exact H.
  Qed.

  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.

  Lemma ev_bind_ok_inv {A B : Type}
      (r : Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
      (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
      (b : B) :
    Spec.eval_inst.ev_bind r f = Spec.eval_inst.ev_ok b ->
    exists a, r = Spec.eval_inst.ev_ok a /\ f a = Spec.eval_inst.ev_ok b.
  Proof.
    destruct r as [a | w]; cbn.
    - intro H. exists a. split; [reflexivity | exact H].
    - discriminate.
  Qed.

  Lemma run_facts Q T A q (R : ts_result V Ty Sym Sk Att1 Obj) o1 o2 :
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q
      = Spec.eval_inst.ev_ok o1 ->
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q
      = Spec.eval_inst.ev_ok o2 ->
    Spec.eval_inst.evo_talg o1 = A /\
    Spec.eval_inst.evo_talg o2 = ts_talg R.
  Proof.
    intros H1 H2.
    unfold Spec.eval_inst.eval_inst in H1.
    unfold Spec.eval_inst_simp.eval_inst_simp in H2.
    apply ev_bind_ok_inv in H1 as (ens1 & E1 & H1).
    apply ev_bind_ok_inv in H2 as (ens2 & E2 & H2).
    apply ev_bind_ok_inv in H1 as (fks1 & _ & H1).
    apply ev_bind_ok_inv in H1 as (atts1 & _ & H1).
    apply ev_bind_ok_inv in H2 as (fks2 & _ & H2).
    apply ev_bind_ok_inv in H2 as (atts2 & _ & H2).
    injection H1 as <-. injection H2 as <-.
    split; reflexivity.
  Qed.

  Lemma img_lookup (R : ts_result V Ty Sym Sk Att1 Obj) (ss0 : list (ygen * Ty))
      (ss : list (ygen * rtm)) y u :
    esr_sk_images (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
      Att1_eq_dec Sk_eq_dec R ss0 = inl ss ->
    Spec.base_term_type.assoc_lookup YD y ss = Some u ->
    esr_sk_image (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
      Att1_eq_dec Sk_eq_dec R y = inl u.
  Proof.
    revert ss. induction ss0 as [|[y0 ty0] ss0 IH]; intros ss H Hl; cbn [esr_sk_images] in H.
    - injection H as <-. discriminate.
    - destruct (esr_sk_image (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
        Att1_eq_dec Sk_eq_dec R y0) as [u0|e] eqn:E1; [|discriminate].
      destruct (esr_sk_images (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
        Att1_eq_dec Sk_eq_dec R ss0) as [l|e] eqn:E2; [|discriminate].
      injection H as <-. cbn [Spec.base_term_type.assoc_lookup] in Hl.
      destruct (YD y y0) as [->|Hne].
      + injection Hl as <-. exact E1.
      + exact (IH l eq_refl Hl).
  Qed.
End Rt.

Lemma step_fwd_img_names_proof : step_fwd_img_names.
Proof.
  unfold step_fwd_img_names.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F.
  cbv zeta.
  intros Hsimp Hraw Hsrun Heq1 Heq2 Hcl Hfwd y u Hu.
  assert (Hrf : Spec.eval_inst.evo_talg o1 = A /\ Spec.eval_inst.evo_talg o2 = ts_talg R)
    by (eapply run_facts; eassumption).
  destruct Hrf as [Ht1 Ht2].
  assert (HN : forall l r, In (l, r) (talg_eqs A) ->
            WE V Ty Sym Sk Att1 Obj (map fst (talg_sks A)) l r)
    by (eapply hn_closed; eassumption).
  unfold esr_fwd in Hfwd.
  destruct (esr_sk_images (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
    Att1_eq_dec Sk_eq_dec R (Spec.base_instance.inst_sks (Spec.eval_trans.eval_inst_pres Q o1 e1)))
    as [ss|e] eqn:Ei; [|discriminate].
  injection Hfwd as <-.
  unfold Spec.base_transform.tf_sk_img in Hu. cbn [Spec.base_transform.tf_sks] in Hu.
  assert (Himg : esr_sk_image (Fk2 := Fk2) (Att2 := Att2) (En2 := En2) (Gen := Gen) (Fk1 := Fk1)
      Att1_eq_dec Sk_eq_dec R y = inl u)
    by (eapply img_lookup; eassumption).
  unfold esr_sk_image in Himg.
  destruct (ts_value Att1_eq_dec Sk_eq_dec R y) as [v|] eqn:Ev; [|discriminate].
  destruct (Spec.eval_trans.eval_reprT v : term V Ty Sym Fk2 Att2
     (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj + _)
    as [u'|b] eqn:Er; [|discriminate].
  injection Himg as <-.
  pose proof (w_value_names V Ty Sym Sk Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
    Sk_eq_dec Obj_eq_dec A reduction R y v HN Hsimp Ev) as Hnm.
  apply (proj2 (rep_names V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.eval_trans.eval_inst_pres Q o2 e2) v u' Er)).
  cbn [Spec.eval_trans.eval_inst_pres Spec.base_instance.inst_sks]. rewrite Ht2. exact Hnm.
Qed.
