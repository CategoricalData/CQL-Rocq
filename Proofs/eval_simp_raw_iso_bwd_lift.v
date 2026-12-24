(* Helper for step bwd_provable of piece eval-simp-raw-iso.
   Type-algebra level: the simplifier's invariant Inv3 of
   eval_simp_raw_iso_talg.v, strengthened by "every equation of the
   current algebra is identical, or its left side has a property W that
   tprov-provable equality carries over". Kept by every round, so at the
   end each equation (a, b) of ts_talg R has nv a, nv b,
   tprov (talg_eqs A) a b, and (a = b or W a). No axioms. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify.
From CqlCoq Require Import Proofs.base_term Proofs.base_talg_simplify
  Proofs.eval_simp_raw_iso_nv Proofs.eval_simp_raw_iso_talg.
Set Warnings "-register-all".

Section Inv6.
  Variables V Ty Sym Sk Att Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att Obj).
  Local Abbreviation sub := (ts_subst V Ty Sym Sk Att Obj).
  Local Abbreviation nv := (Nv V Ty Sym Sk Att Obj).
  Local Abbreviation tpv := (tprov V Ty Sym Sk Att Obj).

  Variable E : list (ttm * ttm).
  Variable W : ttm -> Prop.
  Variable HW : forall a b, tpv E a b -> nv a -> nv b -> W a -> W b.

  Definition Inv6 (sks0 : list (talg_gen Sk Att * Ty)) (A : ta) (s : sub) : Prop :=
    Inv3 V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec E sks0 A s /\
    (forall l r, In (l, r) (talg_eqs A) -> l = r \/ W l).

  Lemma l6_step sks0 (A A' : ta) (s s' : sub) :
    Inv6 sks0 A s ->
    ts_round V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A s = ts_changed A' s' ->
    Inv6 sks0 A' s'.
  Proof.
    intros [H3 HWl] H0.
    pose proof (l3_step V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec E sks0 A A' s s' H3 H0) as H3'.
    split; [exact H3'|].
    destruct H3 as [_ [HE _]]. destruct H3' as [_ [_ Hs']].
    destruct (tsp_round_changed V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
      Sk_eq_dec Obj_eq_dec A s A' s' H0) as [_ [cl Hr]].
    intros l r Hin.
    refine (tsp_rewrite_all_prop V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
              Sk_eq_dec Obj_eq_dec (fun x => fst x = snd x \/ W (fst x))
              s' (talg_eqs A) [] [] _ _ Hr _ _ (l, r) Hin).
    - intros x [].
    - intros [l0 r0] Hin'. cbn [fst snd].
      destruct (HWl l0 r0 Hin') as [<-|Hw]; [left; reflexivity|].
      right. destruct (HE l0 r0 Hin') as [N1 _].
      assert (Hs1 : forall z u, In (z, u) s' -> tpv E (t_sk _ _ _ _ _ _ _ _ z) u)
        by (intros z u Hz; exact (proj2 (Hs' z u Hz))).
      assert (Hs2 : forall z u, In (z, u) s' -> nv u)
        by (intros z u Hz; exact (proj1 (Hs' z u Hz))).
      exact (HW l0 _ (tp_simpl V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec E s' l0 Hs1 N1) N1
               (nv_simpl' V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec s' l0 Hs2 N1) Hw).
  Qed.

  Lemma l6_end (A : ta) (reduction : Z) (R : ts_result V Ty Sym Sk Att Obj) :
    E = talg_eqs A ->
    NvEqs V Ty Sym Sk Att Obj (talg_eqs A) ->
    (forall l r, In (l, r) (talg_eqs A) -> l = r \/ W l) ->
    talg_simplify V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec A reduction = ts_ok R ->
    forall a b, In (a, b) (talg_eqs (ts_talg R)) ->
      nv a /\ nv b /\ tpv E a b /\ (a = b \/ W a).
  Proof.
    intros HEA HN HW0 H. unfold talg_simplify in H.
    pose proof (tsp_rounds_inv V Ty Sym Sk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Att_eq_dec Sk_eq_dec Obj_eq_dec (Inv6 (talg_sks A))
              (fun A1 s1 A2 s2 Hp Hr => l6_step (talg_sks A) A1 A2 s1 s2 Hp Hr)
              (S (length (talg_sks A))) reduction A [] R) as Hall.
    assert (Hi : Inv6 (talg_sks A) A []).
    { split; [|exact HW0]. split; [exact (tsp_inv_init V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec A)|].
      split.
      - intros l r Hin. destruct (HN l r Hin) as [N1 N2].
        split; [exact N1|]. split; [exact N2|]. rewrite HEA. exact (tp_ax _ _ _ _ _ _ _ _ _ Hin).
      - intros z u []. }
    destruct (Hall Hi H) as [[_ [HE _]] HWl].
    intros a b Hin. destruct (HE a b Hin) as [N1 [N2 P]].
    split; [exact N1|]. split; [exact N2|]. split; [exact P|]. exact (HWl a b Hin).
  Qed.
End Inv6.
