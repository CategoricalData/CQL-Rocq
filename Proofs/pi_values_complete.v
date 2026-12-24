(* Proofs for piece pi-values-complete. Statement: Spec/pi_values_complete.v.
   Helpers: Proofs/pi_values_complete_lemmas.v (theory comparison,
   collage comparison, sorts over the declarations as sorts in the theory).
   This file: Part D, list plumbing; Part E, the run invariants of the
   value listing (SORTED, GROW, COVER, CLOSED); Part F, the main proof.
   Status: PROVED (pi_values_complete_proof, Qed; Print Assumptions:
   closed under the global context). Uses proved rows sort-with-check-agree
   and base-saturate-correct. *)
From Stdlib Require Import List Bool PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.pi_values_complete.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_schema_check Spec.base_instance Spec.base_instance_check
  Spec.base_collage Spec.base_decide Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_talg
  Spec.base_saturate_correct Spec.pi_inst Spec.pi_universal
  Spec.sort_with_check_agree.
From CqlCoq Require Proofs.base_term Proofs.base_term_type
  Proofs.sort_with_check_agree Proofs.pi_values_complete_lemmas Proofs.base_saturate_correct.

Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part D. List plumbing.                                              *)
(* ------------------------------------------------------------------ *)

Section Keys.
  Context {K X : Type}.
  Variable dec : forall x y : K, {x = y} + {x <> y}.

  Lemma pvc_kl_assoc (k : K) (l : list (K * X)) :
    Spec.base_saturate.key_lookup dec k l = assoc_lookup dec k l.
  Proof.
    induction l as [|[k' v] l IH]; simpl; [reflexivity|].
    destruct (dec k k'); [reflexivity|exact IH].
  Qed.

  Lemma pvc_kl_maps (k : K) (v : X) l :
    Spec.base_saturate.key_lookup dec k l = Some v -> maps_to l k v.
  Proof.
    rewrite pvc_kl_assoc. apply Proofs.base_term_type.lk_some.
  Qed.

  Lemma pvc_maps_kl (k : K) (v : X) l :
    maps_to l k v -> Spec.base_saturate.key_lookup dec k l = Some v.
  Proof.
    rewrite pvc_kl_assoc. apply Proofs.base_term_type.maps_to_lookup.
  Qed.

  Lemma pvc_kl_in (k : K) (v : X) l :
    Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
  Proof.
    intro H. exact (Proofs.base_term_type.maps_to_in _ _ _ (pvc_kl_maps _ _ _ H)).
  Qed.

  Lemma pvc_fk_kl (l : list (K * X)) k v :
    In (k, v) (Spec.base_saturate.first_keys dec l) ->
    Spec.base_saturate.key_lookup dec k l = Some v.
  Proof.
    induction l as [|[k' v'] l IH]; simpl; intro H; [destruct H|].
    destruct H as [E|H].
    - injection E as -> ->. destruct (dec k k) as [_|n]; [reflexivity|].
      exact (False_ind _ (n eq_refl)).
    - apply filter_In in H. destruct H as [H Hf]. simpl in Hf.
      destruct (dec k k') as [_|N]; [discriminate Hf|]. exact (IH H).
  Qed.

  Lemma pvc_kl_fk (l : list (K * X)) k v :
    Spec.base_saturate.key_lookup dec k l = Some v ->
    In (k, v) (Spec.base_saturate.first_keys dec l).
  Proof.
    induction l as [|[k' v'] l IH]; simpl; intro H; [discriminate H|].
    destruct (dec k k') as [<-|N].
    - injection H as <-. left. reflexivity.
    - right. apply filter_In. split; [exact (IH H)|]. simpl.
      destruct (dec k k') as [E|_]; [exact (False_ind _ (N E))|reflexivity].
  Qed.
End Keys.

(* ------------------------------------------------------------------ *)
(* Part E. The run invariants of the value listing.                    *)
(* ------------------------------------------------------------------ *)

Lemma pvc_pib_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (r : Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
  (f : A -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (b : B) :
  Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls r f
  = Spec.pi_inst.pi_ok b ->
  exists a, r = Spec.pi_inst.pi_ok a /\ f a = Spec.pi_inst.pi_ok b.
Proof.
  unfold Spec.pi_inst.pi_bind. destruct r as [a|w].
  - intro H. exists a. split; [reflexivity | exact H].
  - intro H. discriminate H.
Qed.

Section Run.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable T : Spec.base_decide_free.kb_theory V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Notation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation valsT := (list (Ty * list tmI)).
  Local Notation SEEN := (Spec.pi_inst.pi_seen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls dp).
  Local Notation ADDALL := (Spec.pi_inst.pi_add_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls dp).
  Local Notation ADDTO := (Spec.pi_inst.pi_add_to V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ROUND := (Spec.pi_inst.pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ROUNDS := (Spec.pi_inst.pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation VSET := (Spec.pi_inst.pi_vals_set V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec).
  Local Notation VGET := (Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation PROD := (Spec.pi_inst.pi_prod V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation KL a vs := (Spec.base_saturate.key_lookup Ty_eq_dec a vs).
  Local Notation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec T []).
  Local Notation PV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec T []).

  (* The decider, read on questions whose terms share a sort. *)
  Definition pvc_dq : Prop :=
    forall (u v : tmI) s, SO u = Some s -> SO v = Some s ->
      Spec.base_decide.ask dp [] u v = Spec.base_decide.d_equal -> PV u v.

  Definition pvc_sorted (vs : valsT) : Prop :=
    forall a l v, KL a vs = Some l -> In v l -> SO v = Some (inl a).
  Definition pvc_grow (vs vs' : valsT) : Prop :=
    forall a l, KL a vs = Some l -> exists l', KL a vs' = Some l' /\ incl l l'.
  Definition pvc_same (vs vs' : valsT) : Prop := forall a, KL a vs' = KL a vs.
  Definition pvc_cov (vs : valsT) (a : Ty) (u : tmI) : Prop :=
    exists l v, KL a vs = Some l /\ In v l /\ PV u v.

  Lemma pvc_grow_refl vs : pvc_grow vs vs.
  Proof. intros a l H. exists l. split; [exact H|apply incl_refl]. Qed.

  Lemma pvc_grow_trans v1 v2 v3 : pvc_grow v1 v2 -> pvc_grow v2 v3 -> pvc_grow v1 v3.
  Proof.
    intros H1 H2 a l H. destruct (H1 a l H) as (l2 & E2 & I2).
    destruct (H2 a l2 E2) as (l3 & E3 & I3). exists l3.
    split; [exact E3|exact (incl_tran I2 I3)].
  Qed.

  Lemma pvc_same_grow vs vs' : pvc_same vs vs' -> pvc_grow vs vs'.
  Proof. intros H a l E. exists l. rewrite H. split; [exact E|apply incl_refl]. Qed.

  Lemma pvc_cov_grow vs vs' a u : pvc_grow vs vs' -> pvc_cov vs a u -> pvc_cov vs' a u.
  Proof.
    intros G (l & v & E & Hv & Hp). destruct (G a l E) as (l' & E' & I).
    exists l', v. split; [exact E'|split; [exact (I v Hv)|exact Hp]].
  Qed.

  Lemma pvc_seen_true l u :
    SEEN u l = Spec.pi_inst.pi_ok true ->
    exists v, In v l /\ Spec.base_decide.ask dp [] u v = Spec.base_decide.d_equal.
  Proof.
    induction l as [|a l IH]; intro H.
    - discriminate H.
    - cbn [Spec.pi_inst.pi_seen] in H.
      destruct (Spec.base_decide.ask dp [] u a) eqn:Ha; try discriminate H.
      + exists a. split; [left; reflexivity|exact Ha].
      + destruct (IH H) as (v & Hv & Ev). exists v. split; [right; exact Hv|exact Ev].
  Qed.

  Lemma pvc_refl (u : tmI) s : SO u = Some s -> PV u u.
  Proof.
    intro H. apply (Spec.base_decide_sound.pv_refl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T [] u s);
      [intros x s' Hx; destruct Hx|exact H].
  Qed.

  Lemma pvc_add_all (Hdq : pvc_dq) a : forall us l c l' c',
    ADDALL us l c = Spec.pi_inst.pi_ok (l', c') ->
    (forall v, In v l -> SO v = Some (inl a)) ->
    (forall u, In u us -> SO u = Some (inl a)) ->
    incl l l' /\ (forall v, In v l' -> SO v = Some (inl a))
    /\ (forall u, In u us -> exists v, In v l' /\ PV u v)
    /\ (c' = false -> c = false /\ l' = l).
  Proof.
    induction us as [|u us IH]; intros l c l' c' H Hl Hus.
    - cbn in H. injection H as <- <-.
      split; [apply incl_refl|split; [exact Hl|split; [intros u []|auto]]].
    - cbn [Spec.pi_inst.pi_add_all] in H.
      destruct (pvc_pib_inv _ _ _ H) as (seen & Hs & H1). cbv beta in H1.
      assert (Hus' : forall w, In w us -> SO w = Some (inl a))
        by (intros w Hw; exact (Hus w (or_intror Hw))).
      assert (Hu : SO u = Some (inl a)) by exact (Hus u (or_introl eq_refl)).
      destruct seen.
      + destruct (IH _ _ _ _ H1 Hl Hus') as (I & S & C & Ch).
        split; [exact I|split; [exact S|split; [|exact Ch]]].
        intros w [Ew|Hw]; [subst w|exact (C w Hw)].
        destruct (pvc_seen_true _ _ Hs) as (v & Hv & Ev).
        exists v. split; [exact (I v Hv)|].
        exact (Hdq _ _ _ Hu (Hl v Hv) Ev).
      + assert (Hl' : forall v, In v (l ++ [u]) -> SO v = Some (inl a)).
        { intros v Hv. apply in_app_or in Hv. destruct Hv as [Hv|[<-|[]]];
            [exact (Hl v Hv)|exact Hu]. }
        destruct (IH _ _ _ _ H1 Hl' Hus') as (I & S & C & Ch).
        split; [intros v Hv; apply I, in_or_app; left; exact Hv|].
        split; [exact S|split].
        * intros w [Ew|Hw]; [subst w|exact (C w Hw)].
          exists u. split; [apply I, in_or_app; right; left; reflexivity|].
          exact (pvc_refl u _ Hu).
        * intro E. destruct (Ch E) as [D _]. discriminate D.
  Qed.

  Lemma pvc_if_refl {A : Type} (a : Ty) (x y : A) :
    (if Ty_eq_dec a a then x else y) = x.
  Proof. destruct (Ty_eq_dec a a) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))]. Qed.

  Lemma pvc_vset_cons ty l k (x : list tmI) (vs : valsT) :
    VSET ty l ((k, x) :: vs)
    = (if Ty_eq_dec k ty then (k, l) else (k, x)) :: VSET ty l vs.
  Proof. reflexivity. Qed.

  Lemma pvc_kl_cons a k (x : list tmI) (vs : valsT) :
    KL a ((k, x) :: vs) = if Ty_eq_dec a k then Some x else KL a vs.
  Proof. reflexivity. Qed.

  Lemma pvc_vset_eq ty l (vs : valsT) :
    KL ty (VSET ty l vs) = option_map (fun _ => l) (KL ty vs).
  Proof.
    induction vs as [|[k x] vs IH]; [reflexivity|].
    rewrite pvc_vset_cons, pvc_kl_cons.
    destruct (Ty_eq_dec k ty) as [->|N].
    - rewrite pvc_kl_cons, !pvc_if_refl. reflexivity.
    - rewrite pvc_kl_cons. destruct (Ty_eq_dec ty k) as [E|_];
        [exact (False_ind _ (N (eq_sym E)))|exact IH].
  Qed.

  Lemma pvc_vset_ne ty a l (vs : valsT) :
    a <> ty -> KL a (VSET ty l vs) = KL a vs.
  Proof.
    intro Ha. induction vs as [|[k x] vs IH]; [reflexivity|].
    rewrite pvc_vset_cons, pvc_kl_cons.
    destruct (Ty_eq_dec k ty) as [->|N].
    - rewrite pvc_kl_cons. destruct (Ty_eq_dec a ty) as [E|_];
        [exact (False_ind _ (Ha E))|exact IH].
    - rewrite pvc_kl_cons. destruct (Ty_eq_dec a k); [reflexivity|exact IH].
  Qed.

  Lemma pvc_add_to (Hdq : pvc_dq) ty us (vs vs' : valsT) c' :
    ADDTO ty us vs = Spec.pi_inst.pi_ok (vs', c') ->
    pvc_sorted vs -> (forall u, In u us -> SO u = Some (inl ty)) ->
    pvc_sorted vs' /\ pvc_grow vs vs' /\ (forall u, In u us -> pvc_cov vs' ty u)
    /\ (c' = false -> pvc_same vs vs').
  Proof.
    intros H HS Hus. unfold Spec.pi_inst.pi_add_to in H.
    destruct (pvc_pib_inv _ _ _ H) as (l & Hl & H1). cbv beta in H1.
    destruct (pvc_pib_inv _ _ _ H1) as ([l' c0] & Hc & H2). cbv beta in H2.
    injection H2 as <- <-. cbn [fst snd].
    unfold Spec.pi_inst.pi_vals_get in Hl.
    destruct (KL ty vs) as [l0|] eqn:K; [|discriminate Hl].
    injection Hl as ->.
    destruct (pvc_add_all Hdq ty _ _ _ _ _ Hc (fun v Hv => HS ty l v K Hv) Hus)
      as (I & S & C & Ch).
    assert (Look : forall a, KL a (VSET ty l' vs)
              = if Ty_eq_dec a ty then Some l' else KL a vs).
    { intro a. destruct (Ty_eq_dec a ty) as [->|N].
      - rewrite pvc_vset_eq, K. reflexivity.
      - exact (pvc_vset_ne _ _ _ _ N). }
    split; [|split; [|split]].
    - intros a m v E Hv. rewrite Look in E.
      destruct (Ty_eq_dec a ty) as [->|N].
      + injection E as <-. exact (S v Hv).
      + exact (HS a m v E Hv).
    - intros a m E. rewrite Look. destruct (Ty_eq_dec a ty) as [->|N].
      + rewrite K in E. injection E as <-. exists l'. split; [reflexivity|exact I].
      + exists m. split; [exact E|apply incl_refl].
    - intros u Hu. destruct (C u Hu) as (v & Hv & Hp). exists l', v.
      rewrite Look. destruct (Ty_eq_dec ty ty) as [_|n]; [|exact (False_ind _ (n eq_refl))].
      split; [reflexivity|split; [exact Hv|exact Hp]].
    - intro E. destruct (Ch E) as [_ ->]. intro a. rewrite Look.
      destruct (Ty_eq_dec a ty) as [->|_]; [symmetry; exact K|reflexivity].
  Qed.

  Local Notation ADDJAVA := (Spec.pi_inst.pi_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation ADDGENS := (Spec.pi_inst.pi_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp).
  Local Notation TALGV := (Spec.pi_inst.pi_talg_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation PMAP := (Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

  Lemma pvc_add_java (Hdq : pvc_dq) : forall js (vs vs' : valsT),
    ADDJAVA js vs = Spec.pi_inst.pi_ok vs' -> pvc_sorted vs ->
    (forall o ty, In (o, ty) js -> SO (t_obj o ty) = Some (inl ty)) ->
    pvc_sorted vs' /\ pvc_grow vs vs'
    /\ (forall o ty, In (o, ty) js -> pvc_cov vs' ty (t_obj o ty)).
  Proof.
    induction js as [|[o ty] js IH]; intros vs vs' H HS Hj.
    - cbn in H. injection H as <-.
      split; [exact HS|split; [apply pvc_grow_refl|intros o ty []]].
    - cbn [Spec.pi_inst.pi_add_java] in H.
      destruct (pvc_pib_inv _ _ _ H) as ([vs1 c1] & Ha & H1). cbv beta in H1.
      cbn [fst] in H1.
      destruct (pvc_add_to Hdq _ _ _ _ _ Ha HS) as (S1 & G1 & C1 & _).
      { intros u [<-|[]]. exact (Hj o ty (or_introl eq_refl)). }
      destruct (IH _ _ H1 S1 (fun o' ty' Hin => Hj o' ty' (or_intror Hin)))
        as (S2 & G2 & C2).
      split; [exact S2|split; [exact (pvc_grow_trans _ _ _ G1 G2)|]].
      intros o' ty' [E|Hin].
      + injection E as <- <-. apply (pvc_cov_grow _ _ _ _ G2).
        exact (C1 _ (or_introl eq_refl)).
      + exact (C2 _ _ Hin).
  Qed.

  Lemma pvc_add_gens (Hdq : pvc_dq) IT : forall gs (vs vs' : valsT),
    ADDGENS IT gs vs = Spec.pi_inst.pi_ok vs' -> pvc_sorted vs ->
    (forall g ty u, In (g, ty) gs -> TALGV IT g = Spec.pi_inst.pi_ok u ->
       SO u = Some (inl ty)) ->
    pvc_sorted vs' /\ pvc_grow vs vs'
    /\ (forall g ty u, In (g, ty) gs -> TALGV IT g = Spec.pi_inst.pi_ok u ->
          pvc_cov vs' ty u).
  Proof.
    induction gs as [|[g ty] gs IH]; intros vs vs' H HS Hg.
    - cbn in H. injection H as <-.
      split; [exact HS|split; [apply pvc_grow_refl|intros g ty u []]].
    - cbn [Spec.pi_inst.pi_add_gens] in H.
      destruct (pvc_pib_inv _ _ _ H) as (u & Hu & H1). cbv beta in H1.
      destruct (pvc_pib_inv _ _ _ H1) as ([vs1 c1] & Ha & H2). cbv beta in H2.
      cbn [fst] in H2.
      destruct (pvc_add_to Hdq _ _ _ _ _ Ha HS) as (S1 & G1 & C1 & _).
      { intros w [->|[]]. exact (Hg g ty w (or_introl eq_refl) Hu). }
      destruct (IH _ _ H2 S1 (fun g' ty' w Hin => Hg g' ty' w (or_intror Hin)))
        as (S2 & G2 & C2).
      split; [exact S2|split; [exact (pvc_grow_trans _ _ _ G1 G2)|]].
      intros g' ty' w [E|Hin] Hw.
      + injection E as <- <-. rewrite Hu in Hw. injection Hw as <-.
        apply (pvc_cov_grow _ _ _ _ G2). exact (C1 _ (or_introl eq_refl)).
      + exact (C2 _ _ _ Hin Hw).
  Qed.

  Lemma pvc_map_get (vs : valsT) : forall args ls,
    PMAP (fun a => VGET a vs) args = Spec.pi_inst.pi_ok ls ->
    Forall2 (fun a l => KL a vs = Some l) args ls.
  Proof.
    induction args as [|a args IH]; intros ls H.
    - cbn in H. injection H as <-. constructor.
    - cbn [Spec.pi_inst.pi_map] in H. unfold Spec.pi_inst.pi_vals_get at 1 in H.
      destruct (KL a vs) as [l|] eqn:K; [|discriminate H].
      destruct (PMAP (fun a => VGET a vs) args) as [bs|w] eqn:E; [|discriminate H].
      injection H as <-. constructor; [exact K|exact (IH _ eq_refl)].
  Qed.

  Lemma pvc_map_get_ok (vs : valsT) : forall args ls,
    Forall2 (fun a l => KL a vs = Some l) args ls ->
    PMAP (fun a => VGET a vs) args = Spec.pi_inst.pi_ok ls.
  Proof.
    intros args ls H. induction H as [|a l args ls Ha _ IH]; [reflexivity|].
    cbn [Spec.pi_inst.pi_map]. unfold Spec.pi_inst.pi_vals_get at 1.
    rewrite Ha, IH. reflexivity.
  Qed.

  Lemma pvc_prod_in : forall (ls : list (list tmI)) us,
    Forall2 (@In tmI) us ls -> In us (PROD ls).
  Proof.
    intros ls us H. induction H as [|u l us ls Hu _ IH]; [left; reflexivity|].
    cbn [Spec.pi_inst.pi_prod]. apply in_flat_map. exists u.
    split; [exact Hu|]. apply in_map. exact IH.
  Qed.

  Lemma pvc_prod_inv : forall (ls : list (list tmI)) us,
    In us (PROD ls) -> Forall2 (@In tmI) us ls.
  Proof.
    induction ls as [|l ls IH]; intros us H.
    - destruct H as [<-|[]]. constructor.
    - cbn [Spec.pi_inst.pi_prod] in H. apply in_flat_map in H.
      destruct H as (u & Hu & H). apply in_map_iff in H.
      destruct H as (r & <- & Hr). constructor; [exact Hu|exact (IH _ Hr)].
  Qed.

  Definition pvc_closed (syms : list (Sym * (list Ty * Ty))) (vs : valsT) : Prop :=
    forall f args ty, In (f, (args, ty)) syms ->
      forall us, Forall2 (fun u a => exists l, KL a vs = Some l /\ In u l) us args ->
        pvc_cov vs ty (t_sym f us).

  Definition pvc_syms_sorted (syms : list (Sym * (list Ty * Ty))) : Prop :=
    forall f args ty, In (f, (args, ty)) syms ->
      forall us, Forall2 (fun u a => SO u = Some (inl a)) us args ->
        SO (t_sym f us) = Some (inl ty).

  Lemma pvc_cov_same vs vs' a u : pvc_same vs vs' -> pvc_cov vs a u -> pvc_cov vs' a u.
  Proof. intro H. apply pvc_cov_grow. apply pvc_same_grow. exact H. Qed.

  Lemma pvc_same_trans v1 v2 v3 : pvc_same v1 v2 -> pvc_same v2 v3 -> pvc_same v1 v3.
  Proof. intros H1 H2 a. rewrite H2. exact (H1 a). Qed.

  Lemma pvc_round (Hdq : pvc_dq) : forall syms (vs vs' : valsT) ch c',
    pvc_syms_sorted syms ->
    ROUND syms vs ch = Spec.pi_inst.pi_ok (vs', c') -> pvc_sorted vs ->
    pvc_sorted vs' /\ pvc_grow vs vs'
    /\ (c' = false -> ch = false /\ pvc_same vs vs' /\ pvc_closed syms vs').
  Proof.
    induction syms as [|[f [args ty]] syms IH]; intros vs vs' ch c' Hsy H HS.
    - cbn in H. injection H as <- <-.
      split; [exact HS|split; [apply pvc_grow_refl|]].
      intro E. split; [exact E|split; [intro a; reflexivity|]].
      intros f args ty [].
    - cbn [Spec.pi_inst.pi_round] in H.
      destruct (pvc_pib_inv _ _ _ H) as (ls & Hls & H1). cbv beta in H1.
      destruct (pvc_pib_inv _ _ _ H1) as ([vs1 c1] & Ha & H2). cbv beta in H2.
      cbn [fst snd] in H2.
      pose proof (pvc_map_get _ _ _ Hls) as FL.
      assert (Hus : forall u, In u (map (fun us => t_sym f us) (PROD ls)) ->
                SO u = Some (inl ty)).
      { intros u Hu. apply in_map_iff in Hu. destruct Hu as (us & <- & Hus).
        apply (Hsy f args ty (or_introl eq_refl)).
        pose proof (pvc_prod_inv _ _ Hus) as F. clear - F FL HS.
        revert args FL. induction F as [|u l us ls Hu _ IHF]; intros args FL;
          inversion FL as [|a l' args' ls' Ha Hrest]; subst; constructor.
        - exact (HS a l u Ha Hu).
        - exact (IHF _ Hrest). }
      destruct (pvc_add_to Hdq _ _ _ _ _ Ha HS Hus) as (S1 & G1 & C1 & Ch1).
      assert (Hsy' : pvc_syms_sorted syms)
        by (intros f' a' t' Hin; exact (Hsy f' a' t' (or_intror Hin))).
      destruct (IH _ _ _ _ Hsy' H2 S1) as (S2 & G2 & Ch2).
      split; [exact S2|split; [exact (pvc_grow_trans _ _ _ G1 G2)|]].
      intro E. destruct (Ch2 E) as (E1 & Sm2 & Cl2).
      apply orb_false_iff in E1. destruct E1 as [-> E1].
      pose proof (Ch1 E1) as Sm1.
      pose proof (pvc_same_trans _ _ _ Sm1 Sm2) as Sm.
      split; [reflexivity|split; [exact Sm|]].
      intros f' args' ty' [Ef|Hin] us Hu; [|exact (Cl2 _ _ _ Hin _ Hu)].
      injection Ef as <- <- <-.
      apply (pvc_cov_same _ _ _ _ Sm2). apply C1. apply in_map.
      apply pvc_prod_in. clear - Hu FL Sm.
      revert ls FL. induction Hu as [|u a us args (l & Hl & Hul) _ IHu]; intros ls FL;
        inversion FL as [|a' l' args' ls' Ha Hrest]; subst; constructor.
      + rewrite Sm in Hl. rewrite Hl in Ha. injection Ha as <-. exact Hul.
      + exact (IHu _ Hrest).
  Qed.

  Lemma pvc_rounds (Hdq : pvc_dq) syms : forall n (vs vs' : valsT),
    pvc_syms_sorted syms ->
    ROUNDS syms n vs = Spec.pi_inst.pi_ok vs' -> pvc_sorted vs ->
    pvc_sorted vs' /\ pvc_grow vs vs' /\ pvc_closed syms vs'.
  Proof.
    induction n as [|n IH]; intros vs vs' Hsy H HS; [discriminate H|].
    cbn [Spec.pi_inst.pi_rounds] in H.
    destruct (pvc_pib_inv _ _ _ H) as ([vs1 c1] & Hr & H1). cbv beta in H1.
    cbn [fst snd] in H1.
    destruct (pvc_round Hdq _ _ _ _ _ Hsy Hr HS) as (S1 & G1 & Ch1).
    destruct c1.
    - destruct (IH _ _ Hsy H1 S1) as (S2 & G2 & C2).
      split; [exact S2|split; [exact (pvc_grow_trans _ _ _ G1 G2)|exact C2]].
    - injection H1 as <-. destruct (Ch1 eq_refl) as (_ & _ & C1).
      split; [exact S1|split; [exact G1|exact C1]].
  Qed.
End Run.

(* ------------------------------------------------------------------ *)
(* Part F. The main proof.                                             *)
(* ------------------------------------------------------------------ *)

Lemma pvc_mem_in {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  In x l -> Spec.base_term_type.mem_dec dec x l = true.
Proof.
  induction l as [|a l IH]; simpl; intro H; [destruct H|].
  destruct (dec x a) as [E|N].
  - reflexivity.
  - destruct H as [E|H]; [exfalso; apply N; symmetry; exact E|].
    exact (IH H).
Qed.

Lemma pvc_f2_r {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B) (y : B) :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intro H. induction H as [|x y' xs ys Hxy H IH]; intro Hy; [destruct Hy|].
  destruct Hy as [<-|Hy].
  - exists x. split; [left; reflexivity|exact Hxy].
  - destruct (IH Hy) as [x' [Hx' Hr]]. exists x'. split; [right; exact Hx'|exact Hr].
Qed.

Section Java.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.

  Local Notation RUN := (Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation PMAP := (Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation TVAL := (Spec.pi_inst.pi_test_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls obj_test).
  Local Notation JVAL := (Spec.pi_inst.pi_java_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum Ty_eq_dec).
  Local Notation JALL := (Spec.pi_inst.pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum Ty_eq_dec).
  Local Notation KLJ ty := (Spec.base_saturate.key_lookup Ty_eq_dec ty java_tys).

  Lemma pvc_pmap {A B : Type} (f : A -> RUN B) (l : list A) (bs : list B) :
    PMAP f l = Spec.pi_inst.pi_ok bs ->
    Forall2 (fun a b => f a = Spec.pi_inst.pi_ok b) l bs.
  Proof.
    revert bs. induction l as [|a l IH]; cbn; intros bs H.
    - injection H as <-. constructor.
    - destruct (f a) as [b|w] eqn:Ef; [|discriminate H].
      destruct (PMAP f l) as [bs'|w'] eqn:Em; [|discriminate H].
      injection H as <-. constructor; [exact Ef|].
      exact (IH _ eq_refl).
  Qed.

  Lemma pvc_test_eq ty c : forall os r, TVAL ty c os = Spec.pi_inst.pi_ok r ->
    r = os /\ (forall o, In o os -> obj_test c o = obj_ok).
  Proof.
    induction os as [|o os IH]; intros r H.
    - cbn in H. injection H as <-. split; [reflexivity|intros o []].
    - cbn [Spec.pi_inst.pi_test_values] in H.
      destruct (obj_test c o) eqn:Ho; try discriminate H.
      destruct (pvc_pib_inv _ _ _ H) as (rest & Hr & H1). injection H1 as <-.
      destruct (IH _ Hr) as [-> Hall]. split; [reflexivity|].
      intros o' [<-|Hin]; [exact Ho|exact (Hall o' Hin)].
  Qed.

  Lemma pvc_jval (Henum : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum)
    ty os : JVAL ty = Spec.pi_inst.pi_ok os ->
    (forall o, In o os -> exists c, KLJ ty = Some c /\ obj_test c o = obj_ok) /\
    (forall c, KLJ ty = Some c -> forall o, obj_test c o = obj_ok -> In o os).
  Proof.
    intro H. unfold Spec.pi_inst.pi_java_values in H.
    destruct (KLJ ty) as [c|] eqn:K.
    - destruct (cls_enum c) as [os'|] eqn:Ec; [|discriminate H].
      destruct (pvc_test_eq _ _ _ _ H) as [-> Hall]. split.
      + intros o Ho. exists c. split; [reflexivity|exact (Hall o Ho)].
      + intros c' E o Ho. injection E as <-.
        exact (Henum ty c os' o (pvc_kl_maps Ty_eq_dec _ _ _ K) Ec Ho).
    - injection H as <-. split; [intros o []|intros c E; discriminate E].
  Qed.

  Lemma pvc_jall (Henum : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum)
    tys js : JALL tys = Spec.pi_inst.pi_ok js ->
    (forall o ty, In (o, ty) js ->
       In ty tys /\ exists c, KLJ ty = Some c /\ obj_test c o = obj_ok) /\
    (forall ty c o, In ty tys -> KLJ ty = Some c -> obj_test c o = obj_ok -> In (o, ty) js).
  Proof.
    intro H. unfold Spec.pi_inst.pi_java_all in H.
    destruct (pvc_pib_inv _ _ _ H) as (ls & Hm & H1). injection H1 as <-.
    pose proof (pvc_pmap _ _ _ Hm) as F. clear Hm H.
    induction F as [|ty l tys ls Hl _ IH].
    - split; [intros o ty []|intros ty c o []].
    - cbv beta in Hl. destruct (pvc_pib_inv _ _ _ Hl) as (os & Hos & E).
      injection E as <-. destruct (pvc_jval Henum _ _ Hos) as [S C].
      cbn [concat]. split.
      + intros o t Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        * apply in_map_iff in Hin. destruct Hin as (o' & E & Ho').
          injection E as -> ->. split; [left; reflexivity|exact (S o Ho')].
        * destruct (proj1 IH o t Hin) as [Ht Hc]. split; [right; exact Ht|exact Hc].
      + intros t c o [<-|Ht] Ek Ho; apply in_or_app.
        * left. apply in_map_iff. exists o. split; [reflexivity|exact (C c Ek o Ho)].
        * right. exact (proj2 IH t c o Ht Ek Ho).
  Qed.

  Lemma pvc_accepted sorts o ty c :
    In ty sorts -> KLJ ty = Some c -> obj_test c o = obj_ok ->
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts (o, ty) = true.
  Proof.
    intros Hty K Ho. unfold Spec.pi_universal.pu_obj_accepted. cbn [fst snd].
    rewrite (pvc_mem_in Ty_eq_dec ty sorts Hty), <- pvc_kl_assoc, K, Ho. reflexivity.
  Qed.
End Java.

Lemma pvc_declare_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.pi_inst.pi_declare Z [] = Z.
Proof.
  destruct Z. unfold Spec.pi_inst.pi_declare. cbn. rewrite app_nil_r. reflexivity.
Qed.

Lemma pvc_kl_nodup {X : Type} (l : list (nat * X)) x v :
  NoDup (map fst l) -> In (x, v) l ->
  Spec.base_saturate.key_lookup Nat.eq_dec x l = Some v.
Proof.
  induction l as [|[y w] l IH]; intros Hn Hin; [destruct Hin|].
  cbn [map fst] in Hn. inversion Hn as [|y' l' Hy Hn']; subst.
  cbn [Spec.base_saturate.key_lookup].
  destruct Hin as [E|Hin].
  - injection E as -> ->.
    destruct (Nat.eq_dec x x) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
  - destruct (Nat.eq_dec x y) as [->|_]; [|exact (IH Hn' Hin)].
    exfalso. apply Hy. apply in_map_iff. exists (y, v). split; [reflexivity|exact Hin].
Qed.

Section Inst.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation IPT := (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation ITT := (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation COL := (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation TH := Spec.base_saturate_correct.col_theory.
  Local Notation PDC := Spec.pi_inst.pi_dec_collage.
  Local Notation SOT th t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] t).
  Local Notation PVT th a b := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] a b).
  Local Notation DECLS P := (Spec.base_instance_check.ic_decls java_tys P).
  Local Notation KLJ ty := (Spec.base_saturate.key_lookup Ty_eq_dec ty java_tys).
  Local Notation TGENS := (Spec.pi_inst.pi_talg_gens V Ty Sym En1 Fk1 Att1 Gen Sk Obj
     En1_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Notation TALGV := (Spec.pi_inst.pi_talg_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation PRES := (Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
  Local Notation ATTS S en := (Spec.base_talg.atts_from En1_eq_dec Att1_eq_dec S en).
  Local Notation SATEN IT en := (Spec.base_saturate.sat_en En1_eq_dec IT en).

  Lemma pvc_pv_lift (Z1 Z2 : COL) :
    Proofs.pi_values_complete_lemmas.pvc_col_le Z1 Z2 ->
    forall a b : tmI, PVT (TH Z1) a b -> PVT (TH Z2) a b.
  Proof.
    intros H a b Hp. eapply Proofs.pi_values_complete_lemmas.pvc_pv_mono; [|exact Hp].
    apply Proofs.pi_values_complete_lemmas.pvc_col_le_th. exact H.
  Qed.

  Lemma pvc_so_lift (Z1 Z2 : COL) :
    Proofs.pi_values_complete_lemmas.pvc_col_le Z1 Z2 ->
    forall (a : tmI) s, SOT (TH Z1) a = Some s -> SOT (TH Z2) a = Some s.
  Proof.
    intros H a s Hs. eapply Proofs.pi_values_complete_lemmas.pvc_so_mono; [|exact Hs].
    apply Proofs.pi_values_complete_lemmas.pvc_col_le_th. exact H.
  Qed.

  Lemma pvc_hso (P : IPT) (J : list (Obj * Ty)) (t : tmI) s :
    has_sort obj_test (DECLS P) [] [] t s ->
    (forall p, In p (Spec.base_collage.term_objs t) -> In p J) ->
    SOT (TH (PDC P J)) t = Some (Proofs.pi_values_complete_lemmas.pvc_unsort s).
  Proof.
    intros H Ho.
    apply (Proofs.pi_values_complete_lemmas.pvc_hs_so java_tys obj_test V_eq_dec Ty_eq_dec
             En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             P J t s H).
    intros p Hp. apply Proofs.pi_values_complete_lemmas.pvc_pdc_objs. exact (Ho p Hp).
  Qed.

  Lemma pvc_hso_en (P : IPT) (t : tmI) en :
    has_sort obj_test (DECLS P) [] [] t (s_en en) ->
    SOT (TH (Spec.base_collage.inst_collage P)) t = Some (inr en).
  Proof.
    intro H. apply (pvc_hso P [] t (s_en en) H). intros p Hp.
    rewrite (Proofs.pi_values_complete_lemmas.pvc_en_no_objs obj_test _ t en H) in Hp.
    destruct Hp.
  Qed.

  Lemma pvc_dq_T0 (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj COL)
    (HdR : Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI)
    fuel (Z : COL) :
    pvc_dq V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (dI fuel Z) (TH Z).
  Proof.
    intros u v s Hu Hv Ha. unfold Spec.base_decide.ask in Ha.
    destruct (dI fuel Z) as [q|w] eqn:Ed; [|discriminate Ha].
    pose proof (HdR fuel Z q [] Ed (fun p Hp => False_ind _ Hp)) as HA.
    rewrite pvc_declare_nil in HA.
    exact (proj1 (HA [] u v (conj (fun x s' Hx => False_ind _ Hx)
                              (ex_intro _ s (conj Hu Hv)))) Ha).
  Qed.

  Lemma pvc_objs_in (P : IPT) (js : list (Obj * Ty))
    (Hc : forall ty c o, In ty (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj P) ->
       KLJ ty = Some c -> obj_test c o = obj_ok -> In (o, ty) js)
    (t : tmI) s : has_sort obj_test (DECLS P) [] [] t s ->
    forall p, In p (Spec.base_collage.term_objs t) -> In p js.
  Proof.
    intros H [o ty] Hp.
    destruct (Proofs.sort_with_check_agree.swc_objs_ok obj_test _ [] [] t s H (o, ty) Hp)
      as (c & Hm & Ho & Hin).
    exact (Hc ty c o Hin (pvc_maps_kl Ty_eq_dec _ _ _ Hm) Ho).
  Qed.

  Lemma pvc_rows_en (IT : ITT) x en r :
    In (x, (en, r)) (Spec.base_saturate.sat_rows IT) -> In x (SATEN IT en).
  Proof.
    intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
    rewrite map_map. apply in_map_iff. exists (x, (en, r)). split; [reflexivity|].
    apply filter_In. split; [exact H|]. cbn [fst snd].
    destruct (En1_eq_dec en en) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
  Qed.

  Lemma pvc_en_rows (IT : ITT) x en :
    In x (SATEN IT en) -> exists r, In (x, (en, r)) (Spec.base_saturate.sat_rows IT).
  Proof.
    intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in H.
    rewrite map_map in H. apply in_map_iff in H.
    destruct H as ([y [en' r]] & E & Hin). apply filter_In in Hin.
    destruct Hin as [Hin Hf]. cbn [fst snd] in E, Hf.
    destruct (En1_eq_dec en' en) as [<-|_]; [|discriminate Hf].
    subst y. exists r. exact Hin.
  Qed.

  Lemma pvc_atts_from (S : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj) a en ty :
    In (a, (en, ty)) (Spec.base_saturate.first_keys Att1_eq_dec (Spec.base_schema.sch_atts S)) ->
    In (a, ty) (ATTS S en).
  Proof.
    intro H. unfold Spec.base_talg.atts_from. apply in_map_iff.
    exists (a, (en, ty)). split; [reflexivity|]. apply filter_In. split; [exact H|].
    cbn [fst snd].
    destruct (En1_eq_dec en en) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
  Qed.

  Lemma pvc_atts_from_inv (S : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj) a en ty :
    In (a, ty) (ATTS S en) ->
    In (a, (en, ty)) (Spec.base_saturate.first_keys Att1_eq_dec (Spec.base_schema.sch_atts S)).
  Proof.
    intro H. unfold Spec.base_talg.atts_from in H. apply in_map_iff in H.
    destruct H as ([a' [en' ty']] & E & Hin). apply filter_In in Hin.
    destruct Hin as [Hin Hf]. cbn [fst snd] in E, Hf.
    destruct (En1_eq_dec en' en) as [<-|_]; [|discriminate Hf].
    injection E as -> ->. exact Hin.
  Qed.

  Lemma pvc_talg_sk (P : IPT) (IT : ITT) s ty :
    In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                  (Spec.base_collage.col_sks (Spec.base_collage.inst_collage P))) ->
    In (inl s, ty) (TGENS P IT).
  Proof.
    intro H. unfold Spec.pi_inst.pi_talg_gens. apply in_or_app. left.
    apply in_map_iff. exists (s, ty). split; [reflexivity|exact H].
  Qed.

  Lemma pvc_talg_att (P : IPT) (IT : ITT) en x a ty :
    In en (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch P)) ->
    In x (SATEN IT en) -> In (a, ty) (ATTS (Spec.base_instance.inst_sch P) en) ->
    In (inr (x, a), ty) (TGENS P IT).
  Proof.
    intros Hen Hx Ha. unfold Spec.pi_inst.pi_talg_gens. apply in_or_app. right.
    apply in_flat_map. exists en. split; [exact Hen|].
    apply in_flat_map. exists x. split; [exact Hx|].
    apply in_map_iff. exists (a, ty). split; [reflexivity|exact Ha].
  Qed.

  Lemma pvc_talg_inv (P : IPT) (IT : ITT) g ty :
    In (g, ty) (TGENS P IT) ->
    (exists s, g = inl s /\
       In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                     (Spec.base_collage.col_sks (Spec.base_collage.inst_collage P)))) \/
    (exists en x a, g = inr (x, a) /\
       In en (Spec.base_schema.sch_ens (Spec.base_instance.inst_sch P)) /\
       In x (SATEN IT en) /\ In (a, ty) (ATTS (Spec.base_instance.inst_sch P) en)).
  Proof.
    intro H. unfold Spec.pi_inst.pi_talg_gens in H. apply in_app_or in H.
    destruct H as [H|H].
    - left. apply in_map_iff in H. destruct H as ([s ty'] & E & Hin).
      injection E as <- <-. exists s. split; [reflexivity|exact Hin].
    - right. apply in_flat_map in H. destruct H as (en & Hen & H).
      apply in_flat_map in H. destruct H as (x & Hx & H).
      apply in_map_iff in H. destruct H as ([a ty'] & E & Ha).
      injection E as <- <-. exists en, x, a.
      split; [reflexivity|split; [exact Hen|split; [exact Hx|exact Ha]]].
  Qed.

  Local Notation valsT := (list (Ty * list tmI)).
  Local Notation SORTED T vs := (pvc_sorted V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T vs).
  Local Notation COV T vs ty u := (pvc_cov V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T vs ty u).
  Local Notation CLOSED T syms vs := (pvc_closed V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T syms vs).
  Local Notation SYMS T syms := (pvc_syms_sorted V Ty Sym En1 Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec
     Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T syms).
  Local Notation SIGSYMS P := (Spec.base_saturate.first_keys Sym_eq_dec
     (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P))))).

  Lemma pvc_talg_sorted (P : IPT) (IT : ITT) (HP : PRES P IT)
    (HI : Spec.base_instance_check.inst_wf java_tys obj_test P) (J : list (Obj * Ty)) :
    forall g ty u, In (g, ty) (TGENS P IT) -> TALGV IT g = Spec.pi_inst.pi_ok u ->
      SOT (TH (PDC P J)) u = Some (inl ty).
  Proof.
    intros g ty u Hg Hu. destruct HP as (HN & HR & _).
    destruct (pvc_talg_inv P IT g ty Hg) as [(s & -> & Hs)|(en & x & a & -> & Hen & Hx & Ha)].
    - cbv beta iota delta [Spec.pi_inst.pi_talg_value] in Hu. injection Hu as <-.
      pose proof (pvc_kl_maps Sk_eq_dec _ _ _ (pvc_fk_kl Sk_eq_dec _ _ _ Hs)) as Hm.
      destruct HI as (_ & _ & _ & HIsk & _).
      apply (pvc_hso P J (t_sk s) (s_ty ty)); [|intros p []].
      apply hs_sk; [exact Hm|].
      exact (HIsk s ty (Proofs.base_term_type.maps_to_in _ _ _ Hm)).
    - cbv beta iota delta [Spec.pi_inst.pi_talg_value] in Hu.
      destruct (pvc_en_rows IT x en Hx) as (r & Hr).
      unfold Spec.base_saturate.sat_repr in Hu.
      rewrite (pvc_kl_nodup _ _ _ HN Hr) in Hu. injection Hu as <-.
      apply (Proofs.pi_values_complete_lemmas.pvc_so_att V_eq_dec Ty_eq_dec En1_eq_dec
               Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P J a en ty r).
      + exact (pvc_kl_maps Att1_eq_dec _ _ _
                 (pvc_fk_kl Att1_eq_dec _ _ _ (pvc_atts_from_inv _ a en ty Ha))).
      + apply (pvc_so_lift (Spec.base_collage.inst_collage P)).
        * apply Proofs.pi_values_complete_lemmas.pvc_le_pdc.
        * exact (HR x en r Hr).
  Qed.

  Lemma pvc_syms_T0 (P : IPT) (J : list (Obj * Ty)) :
    SYMS (TH (PDC P J)) (SIGSYMS P).
  Proof.
    intros f args ty Hin us Hus.
    eapply Proofs.pi_values_complete_lemmas.pvc_so_sym; [|exact Hus].
    apply Proofs.pi_values_complete_lemmas.pvc_sig_lookup_maps.
    exact (pvc_kl_maps Sym_eq_dec _ _ _ (pvc_fk_kl Sym_eq_dec _ _ _ Hin)).
  Qed.

  Lemma pvc_f2_impl {A B : Type} (R Q : A -> B -> Prop) (xs : list A) (ys : list B) :
    (forall a b, R a b -> Q a b) -> Forall2 R xs ys -> Forall2 Q xs ys.
  Proof.
    intros H F. induction F as [|a b xs ys Hab _ IH]; constructor; [exact (H a b Hab)|exact IH].
  Qed.

  Lemma pvc_pick (T : Spec.base_decide_free.kb_theory V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (P : IPT) (vs : valsT) (args : list tmI) :
    Forall (fun t => forall ty, has_sort obj_test (DECLS P) [] [] t (s_ty ty) ->
                       COV T vs ty t) args ->
    forall dom, Forall2 (fun u d => has_sort obj_test (DECLS P) [] [] u (s_ty d)) args dom ->
    exists us, Forall2 (fun u d => exists l,
                 Spec.base_saturate.key_lookup Ty_eq_dec d vs = Some l /\ In u l) us dom /\
      Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec T [] args us.
  Proof.
    intro IH. induction IH as [|a args Ha _ IH']; intros dom Hf;
      inversion Hf as [|a' d args' dom' Had Hrest]; subst.
    - exists []. split; [constructor|apply Spec.base_decide_sound.pa_nil].
    - destruct (Ha d Had) as (l & v & Hl & Hv & Hp).
      destruct (IH' dom' Hrest) as (us & F & PA).
      exists (v :: us). split.
      + constructor; [exists l; split; [exact Hl|exact Hv]|exact F].
      + eapply Spec.base_decide_sound.pa_cons; [exact Hp|exact PA].
  Qed.

  Lemma pvc_core (P : IPT) (IT : ITT) (HP : PRES P IT)
    (HSw : Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_instance.inst_sch P))
    (js : list (Obj * Ty))
    (Hjs : forall ty c o, In ty (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj P) ->
       KLJ ty = Some c -> obj_test c o = obj_ok -> In (o, ty) js)
    (vs : valsT)
    (SV : SORTED (TH (PDC P js)) vs)
    (CJ : forall o ty, In (o, ty) js -> COV (TH (PDC P js)) vs ty (t_obj o ty))
    (CG : forall g ty u, In (g, ty) (TGENS P IT) -> TALGV IT g = Spec.pi_inst.pi_ok u ->
            COV (TH (PDC P js)) vs ty u)
    (CL : CLOSED (TH (PDC P js)) (SIGSYMS P) vs) :
    forall (t : tmI) ty, has_sort obj_test (DECLS P) [] [] t (s_ty ty) ->
      COV (TH (PDC P js)) vs ty t.
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall ty, has_sort obj_test (DECLS P) [] [] t (s_ty ty) ->
         COV (TH (PDC P js)) vs ty t) _ _ _ _ _ _ _ t); clear t.
    - intros x ty H. exfalso.
      inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ =>
          exact (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
    - intros f args IH ty H.
      pose proof (pvc_hso P js _ _ H (pvc_objs_in P js Hjs _ _ H)) as Hso.
      cbn [Proofs.pi_values_complete_lemmas.pvc_unsort] in Hso.
      inversion H as [| | |f' args' dom cod Hm Hf Hd| | | |]; subst.
      destruct (pvc_pick _ P vs args IH dom Hf) as (us & F & PA).
      pose proof (pvc_kl_fk Sym_eq_dec _ _ _ (pvc_maps_kl Sym_eq_dec _ _ _ Hm)) as Hin.
      destruct (CL f dom _ Hin us F) as (l & w & Hl & Hw & Hp2).
      exists l, w. split; [exact Hl|split; [exact Hw|]].
      eapply Spec.base_decide_sound.pv_trans; [|exact Hp2].
      eapply Spec.base_decide_sound.pv_sym; [intros x s' []|exact PA|exact Hso|].
      apply (pvc_syms_T0 P js f dom _ Hin us).
      refine (pvc_f2_impl _ _ us dom _ F).
      intros u d (l' & Hl' & Hu). exact (SV d l' u Hl' Hu).
    - intros a r _ ty H.
      pose proof (pvc_hso P js _ _ H (pvc_objs_in P js Hjs _ _ H)) as Hso.
      cbn [Proofs.pi_values_complete_lemmas.pvc_unsort] in Hso.
      inversion H as [| | | |a' r' en ty' Hm Ha Hd| | |]; subst.
      pose proof (pvc_hso_en P r en Ha) as Hen.
      destruct HP as (HN & HR & HC & _).
      destruct (HC en r Hen) as (x & r' & _ & Hrow & Hpr).
      destruct HSw as (_ & _ & _ & HSa & _).
      destruct (HSa a en _ (Proofs.base_term_type.maps_to_in _ _ _ Hm)) as [_ Hens].
      match type of Hm with maps_to _ _ (_, ?t0) =>
        assert (Hgen : In (inr (x, a), t0) (TGENS P IT)) end.
      { apply (pvc_talg_att P IT en x a); [exact Hens|exact (pvc_rows_en IT x en r' Hrow)|].
        apply pvc_atts_from. exact (pvc_kl_fk Att1_eq_dec _ _ _ (pvc_maps_kl Att1_eq_dec _ _ _ Hm)). }
      assert (Hval : TALGV IT (inr (x, a)) = Spec.pi_inst.pi_ok (t_att a r')).
      { cbv beta iota delta [Spec.pi_inst.pi_talg_value].
        unfold Spec.base_saturate.sat_repr. rewrite (pvc_kl_nodup _ _ _ HN Hrow). reflexivity. }
      destruct (CG _ _ _ Hgen Hval) as (l & w & Hl & Hw & Hp2).
      exists l, w. split; [exact Hl|split; [exact Hw|]].
      eapply Spec.base_decide_sound.pv_trans; [|exact Hp2].
      eapply Spec.base_decide_sound.pv_att; [|exact Hso|].
      + exact (pvc_pv_lift _ _ (Proofs.pi_values_complete_lemmas.pvc_le_pdc P js) r r' Hpr).
      + apply (Proofs.pi_values_complete_lemmas.pvc_so_att V_eq_dec Ty_eq_dec En1_eq_dec
               Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec P js a en);
          [exact Hm|].
        exact (pvc_so_lift _ _ (Proofs.pi_values_complete_lemmas.pvc_le_pdc P js) r' _
                 (HR x en r' Hrow)).
    - intros k r _ ty H. inversion H.
    - intros g ty H. inversion H.
    - intros k ty H.
      inversion H as [| | | | | | |k' ty' Hm Hd]; subst.
      apply (CG (inl k) _ (t_sk k)); [|reflexivity].
      apply pvc_talg_sk. exact (pvc_kl_fk Sk_eq_dec _ _ _ (pvc_maps_kl Sk_eq_dec _ _ _ Hm)).
    - intros o ty0 ty H.
      pose proof (pvc_objs_in P js Hjs _ _ H (o, ty0) (or_introl eq_refl)) as Hin.
      inversion H as [| |o' ty' c Hm Ht Hd| | | | |]; subst.
      exact (CJ o _ Hin).
  Qed.

  Lemma pvc_kl_init (l : list Ty) a (m : list tmI) :
    Spec.base_saturate.key_lookup Ty_eq_dec a (map (fun t => (t, @nil tmI)) l) = Some m ->
    m = [].
  Proof.
    induction l as [|t l IH]; cbn [map Spec.base_saturate.key_lookup]; intro E;
      [discriminate E|].
    destruct (Ty_eq_dec a t); [injection E as <-; reflexivity|exact (IH E)].
  Qed.

  Lemma pvc_main (cls_enum : Cls -> option (list Obj))
    (Henum : Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum)
    (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj COL)
    (HdR : Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI)
    (P : IPT)
    (HSw : Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_instance.inst_sch P))
    (HI : Spec.base_instance_check.inst_wf java_tys obj_test P)
    (IT : ITT) (HP : PRES P IT) (js : list (Obj * Ty))
    (Hjs : Spec.pi_inst.pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
             java_tys obj_test cls_enum Ty_eq_dec
             (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj P)
           = Spec.pi_inst.pi_ok js)
    (fuel : nat) (vs : valsT)
    (Hv : Spec.pi_inst.pi_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
            Ty_eq_dec Sym_eq_dec En1_eq_dec Att1_eq_dec Sk_eq_dec fuel P IT
            (dI fuel (PDC P js)) js = Spec.pi_inst.pi_ok vs)
    (ty : Ty) (u : tmI)
    (Hsort : Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec P js u
     = Some (inl ty)) :
    exists (us : list tmI) (v : tmI),
      Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some us /\ In v us /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec P js u v.
  Proof.
    destruct (pvc_jall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
                cls_enum Ty_eq_dec Henum _ _ Hjs) as [JS JC].
    assert (Hacc : forall p, In p js ->
      Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
        (Spec.base_sig.sig_sorts
           (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) p = true).
    { intros [o t] Hp. destruct (JS o t Hp) as [Hty (c & Hc & Ho)].
      eapply pvc_accepted; [exact Hty|exact Hc|exact Ho]. }
    pose proof (pvc_dq_T0 dI HdR fuel (PDC P js)) as Hdq.
    unfold Spec.pi_inst.pi_values in Hv. cbv zeta in Hv.
    destruct (pvc_pib_inv _ _ _ Hv) as (vs1 & Hj & Hv1). cbv beta in Hv1.
    destruct (pvc_pib_inv _ _ _ Hv1) as (vs2 & Hg & Hv2). cbv beta in Hv2.
    assert (S0 : SORTED (TH (PDC P js))
                   (map (fun t => (t, @nil tmI))
                      (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj P))).
    { intros a l w E Hw. rewrite (pvc_kl_init _ _ _ E) in Hw. destruct Hw. }
    assert (Hobj : forall o t, In (o, t) js ->
              SOT (TH (PDC P js)) (t_obj o t) = Some (inl t)).
    { intros o t Hin. destruct (JS o t Hin) as [Hty (c & Hc & Ho)].
      apply (pvc_hso P js (t_obj o t) (s_ty t)).
      - eapply hs_obj; [exact (pvc_kl_maps Ty_eq_dec _ _ _ Hc)|exact Ho|exact Hty].
      - intros p [<-|[]]. exact Hin. }
    destruct (pvc_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                _ _ Hdq _ _ _ Hj S0 Hobj) as (S1 & G1 & C1).
    destruct (pvc_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                _ _ Hdq IT _ _ _ Hg S1 (pvc_talg_sorted P IT HP HI js)) as (S2 & G2 & C2).
    destruct (pvc_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
                Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                _ _ Hdq _ _ _ _ (pvc_syms_T0 P js) Hv2 S2) as (S3 & G3 & CL).
    assert (CJ : forall o t, In (o, t) js -> COV (TH (PDC P js)) vs t (t_obj o t)).
    { intros o t Hin. eapply pvc_cov_grow; [exact G3|].
      eapply pvc_cov_grow; [exact G2|]. exact (C1 o t Hin). }
    assert (CG : forall g t w, In (g, t) (TGENS P IT) -> TALGV IT g = Spec.pi_inst.pi_ok w ->
              COV (TH (PDC P js)) vs t w).
    { intros g t w Hin Hw. eapply pvc_cov_grow; [exact G3|]. exact (C2 g t w Hin Hw). }
    pose proof (Proofs.sort_with_check_agree.swc_sort_with_has_sort java_tys obj_test
                  V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
                  Sk_eq_dec Obj_eq_dec P js u (inl ty) HSw HI Hacc Hsort) as Hu.
    destruct (pvc_core P IT HP HSw js JC vs S3 CJ CG CL u ty Hu) as (l & w & Hl & Hw & Hp).
    exists l, w. split; [exact Hl|split; [exact Hw|]].
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
    apply (pvc_pv_lift (PDC P js)); [|exact Hp].
    apply Proofs.pi_values_complete_lemmas.pvc_le_pdc2.
    intros p Hp'. apply in_or_app. left. exact Hp'.
  Qed.
End Inst.

Theorem pi_values_complete_proof : Spec.pi_values_complete.pi_values_complete.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o vs ty u
    Henum HdR HSw HI H Hvs Hsort.
  unfold Spec.pi_universal.pu_eqI, Spec.pi_universal.pu_sortI in *.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HSat; [|cbn in H; discriminate H].
  assert (HP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP IT).
  { pose proof HSat as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
                (Spec.base_collage.inst_collage IP)) as [Zs|w] eqn:HZ;
      [|cbn in HS'; discriminate HS'].
    destruct (dI fuel Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    pose proof (HdR fuel Zs q [] Hq (fun p Hp => False_ind _ Hp)) as HA.
    rewrite pvc_declare_nil in HA.
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI fuel IP Zs q IT HZ Hq HA HSat). }
  unfold Spec.pi_inst.pi_of_tables in H.
  destruct (pvc_pib_inv _ _ _ H) as (pres & _ & H1). cbv beta in H1.
  destruct (pvc_pib_inv _ _ _ H1) as (js & Hjs & H2). cbv beta zeta in H2.
  destruct (pvc_pib_inv _ _ _ H2) as (ovs & HO & H3). cbv beta zeta in H3.
  destruct (pvc_pib_inv _ _ _ H3) as (parts & _ & H4). cbv beta zeta in H4.
  destruct (pvc_pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (pvc_pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_values Spec.pi_inst.po_declared] in *.
  subst ovs.
  match type of HO with context [if ?b then _ else _] => destruct b eqn:Hany end;
    [|cbn in HO; discriminate HO].
  destruct (pvc_pib_inv _ _ _ HO) as (vs0 & Hv & E). injection E as Ev. subst vs0.
  eapply pvc_main; eassumption.
Qed.
