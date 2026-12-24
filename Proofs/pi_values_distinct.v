(* Proofs for piece pi-values-distinct. Statement: Spec/pi_values_distinct.v.
   Invariant over the value-listing fold: every listed list is pvd_later_not_equal
   for the one decider dp (pi_seen only lets a value in after "not equal" against
   all earlier ones; pi_vals_set only ever writes such lists). *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_saturate
  Spec.pi_inst Spec.pi_values_distinct.
Set Warnings "-register-all,-notation-for-abbreviation".

Lemma pvd_pib_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (r : pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
  (f : A -> pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (b : B) :
  Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls r f = pi_ok b ->
  exists a, r = pi_ok a /\ f a = pi_ok b.
Proof.
  unfold Spec.pi_inst.pi_bind. destruct r as [a|w].
  - intro H. exists a. split; [reflexivity | exact H].
  - intro H. discriminate H.
Qed.

Section Inv.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Notation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation valsT := (list (Ty * list tmI)).
  Local Notation RUN := (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation SEEN := (Spec.pi_inst.pi_seen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls dp).
  Local Notation ADDALL := (Spec.pi_inst.pi_add_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls dp).
  Local Notation ADDTO := (Spec.pi_inst.pi_add_to V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ROUND := (Spec.pi_inst.pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ROUNDS := (Spec.pi_inst.pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation VSET := (Spec.pi_inst.pi_vals_set V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec).
  Local Notation PVD := (pvd_later_not_equal dp).

  Definition INV (vs : valsT) : Prop := forall ty L, In (ty, L) vs -> PVD L.

  Lemma seen_false : forall l u,
    SEEN u l = pi_ok false -> forall v, In v l -> ask dp [] u v = d_not_equal.
  Proof.
    induction l as [|a l IH]; intros u H v Hv.
    - destruct Hv.
    - cbn [Spec.pi_inst.pi_seen] in H.
      destruct (ask dp [] u a) eqn:Ha; try discriminate H.
      destruct Hv as [<-|Hv]; [exact Ha | exact (IH _ H _ Hv)].
  Qed.

  Lemma pvd_snoc : forall l u,
    PVD l -> (forall v, In v l -> ask dp [] u v = d_not_equal) -> PVD (l ++ [u]).
  Proof.
    intros l u HP HA i k a w Hik Hi Hk.
    destruct (Nat.lt_ge_cases k (length l)) as [Hl|Hl].
    - rewrite nth_error_app1 in Hi, Hk by lia. exact (HP i k a w Hik Hi Hk).
    - rewrite nth_error_app2 in Hk by lia.
      destruct (k - length l) as [|n] eqn:E.
      + cbn in Hk. injection Hk as <-.
        assert (k = length l) by lia. subst k.
        rewrite nth_error_app1 in Hi by lia.
        apply HA. eapply nth_error_In. exact Hi.
      + cbn in Hk. destruct n; discriminate Hk.
  Qed.

  Lemma add_all_pvd : forall us l c l' c',
    PVD l -> ADDALL us l c = pi_ok (l', c') -> PVD l'.
  Proof.
    induction us as [|u us IH]; intros l c l' c' HP H.
    - cbn in H. injection H as <- <-. exact HP.
    - cbn [Spec.pi_inst.pi_add_all] in H.
      destruct (pvd_pib_inv _ _ _ H) as (seen & Hs & H1). cbv beta in H1.
      destruct seen.
      + exact (IH _ _ _ _ HP H1).
      + exact (IH _ _ _ _ (pvd_snoc _ _ HP (seen_false _ _ Hs)) H1).
  Qed.

  Lemma vset_inv : forall vs ty l, INV vs -> PVD l -> INV (VSET ty l vs).
  Proof.
    intros vs ty l HI HP t L Hin. unfold Spec.pi_inst.pi_vals_set in Hin.
    apply in_map_iff in Hin as ([k a] & E & Hin).
    cbn in E. destruct (Ty_eq_dec k ty) as [->|N].
    - injection E as <- <-. exact HP.
    - injection E as <- <-. exact (HI _ _ Hin).
  Qed.

  Lemma key_lookup_in' : forall (vs : valsT) k l,
    Spec.base_saturate.key_lookup Ty_eq_dec k vs = Some l -> In (k, l) vs.
  Proof.
    induction vs as [|[k' v] vs IH]; intros k l H; cbn in H.
    - discriminate H.
    - destruct (Ty_eq_dec k k') as [->|Hne].
      + injection H as <-. left. reflexivity.
      + right. exact (IH _ _ H).
  Qed.

  Lemma add_to_inv : forall ty us (vs vs' : valsT) c',
    INV vs -> ADDTO ty us vs = pi_ok (vs', c') -> INV vs'.
  Proof.
    intros ty us vs vs' c' HI H. unfold Spec.pi_inst.pi_add_to in H.
    destruct (pvd_pib_inv _ _ _ H) as (l & Hl & H1). cbv beta in H1.
    destruct (pvd_pib_inv _ _ _ H1) as ([l' c0] & Hc & H2). cbv beta in H2.
    injection H2 as <- <-.
    unfold Spec.pi_inst.pi_vals_get in Hl.
    destruct (Spec.base_saturate.key_lookup Ty_eq_dec ty vs) as [l0|] eqn:K;
      [|discriminate Hl].
    injection Hl as <-.
    apply vset_inv; [exact HI|].
    eapply add_all_pvd; [|exact Hc].
    exact (HI _ _ (key_lookup_in' _ _ _ K)).
  Qed.

  Lemma add_java_inv : forall js (vs vs' : valsT),
    INV vs -> Spec.pi_inst.pi_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Ty_eq_dec dp js vs = pi_ok vs' -> INV vs'.
  Proof.
    induction js as [|[o ty] js IH]; intros vs vs' HI H.
    - cbn in H. injection H as <-. exact HI.
    - cbn [Spec.pi_inst.pi_add_java] in H.
      destruct (pvd_pib_inv _ _ _ H) as ([vs1 c1] & Ha & H1). cbv beta in H1.
      exact (IH _ _ (add_to_inv _ _ _ _ _ HI Ha) H1).
  Qed.

  Lemma add_gens_inv : forall IT gs (vs vs' : valsT),
    INV vs -> Spec.pi_inst.pi_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Ty_eq_dec dp IT gs vs = pi_ok vs' -> INV vs'.
  Proof.
    intros IT. induction gs as [|[g ty] gs IH]; intros vs vs' HI H.
    - cbn in H. injection H as <-. exact HI.
    - cbn [Spec.pi_inst.pi_add_gens] in H.
      destruct (pvd_pib_inv _ _ _ H) as (u & _ & H1). cbv beta in H1.
      destruct (pvd_pib_inv _ _ _ H1) as ([vs1 c1] & Ha & H2). cbv beta in H2.
      exact (IH _ _ (add_to_inv _ _ _ _ _ HI Ha) H2).
  Qed.

  Lemma round_inv : forall syms (vs vs' : valsT) ch c',
    INV vs -> ROUND syms vs ch = pi_ok (vs', c') -> INV vs'.
  Proof.
    induction syms as [|[f [args ty]] syms IH]; intros vs vs' ch c' HI H.
    - cbn in H. injection H as <- <-. exact HI.
    - cbn [Spec.pi_inst.pi_round] in H.
      destruct (pvd_pib_inv _ _ _ H) as (ls & _ & H1). cbv beta in H1.
      destruct (pvd_pib_inv _ _ _ H1) as ([vs1 c1] & Ha & H2). cbv beta in H2.
      exact (IH _ _ _ _ (add_to_inv _ _ _ _ _ HI Ha) H2).
  Qed.

  Lemma rounds_inv : forall syms n (vs vs' : valsT),
    INV vs -> ROUNDS syms n vs = pi_ok vs' -> INV vs'.
  Proof.
    intros syms. induction n as [|n IH]; intros vs vs' HI H.
    - cbn in H. discriminate H.
    - cbn [Spec.pi_inst.pi_rounds] in H.
      destruct (pvd_pib_inv _ _ _ H) as ([vs1 c1] & Ha & H1). cbv beta in H1.
      pose proof (round_inv _ _ _ _ _ HI Ha) as I1.
      destruct c1; cbn in H1.
      + exact (IH _ _ I1 H1).
      + injection H1 as <-. exact I1.
  Qed.
End Inv.

Lemma init_inv {V Ty Sym En1 Fk1 Att1 Gen Sk Obj : Type}
  (dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (tys : list Ty) :
  INV V Ty Sym En1 Fk1 Att1 Gen Sk Obj dp (map (fun ty => (ty, [])) tys).
Proof.
  intros ty L H. apply in_map_iff in H as (t & E & _).
  injection E as <- <-. intros i k u w Hik Hi. destruct i; discriminate Hi.
Qed.

Lemma pi_of_tables_values_distinct_proof : Spec.pi_values_distinct.pi_of_tables_values_distinct.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o vs ty L
    H Hvs Hin.
  unfold Spec.pi_inst.pi_of_tables in H.
  destruct (pvd_pib_inv _ _ _ H) as (pres & _ & H1). cbv beta in H1.
  destruct (pvd_pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (pvd_pib_inv _ _ _ H2) as (ovs & HO & H3). cbv beta zeta in H3.
  destruct (pvd_pib_inv _ _ _ H3) as (parts & _ & H4). cbv beta zeta in H4.
  destruct (pvd_pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (pvd_pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_values Spec.pi_inst.po_declared] in *.
  subst ovs.
  match type of HO with context [if ?b then _ else _] => destruct b eqn:Hany end.
  - destruct (pvd_pib_inv _ _ _ HO) as (vs0 & Hv & E). injection E as <-.
    unfold Spec.pi_inst.pi_values in Hv. cbv zeta in Hv.
    destruct (pvd_pib_inv _ _ _ Hv) as (vs1 & Hj & Hv1). cbv beta in Hv1.
    destruct (pvd_pib_inv _ _ _ Hv1) as (vs2 & Hg & Hv2). cbv beta in Hv2.
    refine (rounds_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hv2 ty L Hin).
    eapply add_gens_inv; [|exact Hg].
    eapply add_java_inv; [apply init_inv | exact Hj].
  - cbn in HO. discriminate HO.
Qed.

Lemma pi_values_distinct_proof : Spec.pi_values_distinct.pi_values_distinct.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs ty L
    H Hvs Hin.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS; [|cbn in H; discriminate H].
  exact (pi_of_tables_values_distinct_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT
    o vs ty L H Hvs Hin).
Qed.
