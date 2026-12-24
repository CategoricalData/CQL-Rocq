(* Piece eval-comp-law: step ecl_o12_t2 of eval_comp_law_o12_iface.v.
   Conjunct 1 (the numbers of an entity are numbered rows of o1 there, with
   their generators) is the proof of ecl_s_read, copied in as the setup.
   Conjunct 2 (a foreign key of a number is o1's foreign key of the row,
   renumbered): the fk table of T2 is ecl_fks o1, a traversal over the
   numbered rows. ecl_traverse keeps keys and order, so the entry of the
   number j is the entry of its row, and an fk entry of that row maps to
   the number of its target row. Helpers are prefixed ecl_o12_t2_. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_iface Proofs.eval_comp_law_loop
  Proofs.eval_types Proofs.base_saturate.
From CqlCoq Require Proofs.eval_comp_law_s_read.
From CqlCoq Require Proofs.eval_comp_law_o12_iface.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

(* A key with a unique value in a list: key_lookup finds that value. *)
Lemma ecl_o12_t2_key_of_in (K X : Type)
    (dec : forall x y : K, {x = y} + {x <> y})
    (L : list (K * X)) (k : K) (v : X) :
  In (k, v) L -> (forall v', In (k, v') L -> v' = v) ->
  key_lookup dec k L = Some v.
Proof.
  intros Hin Hu.
  destruct (Proofs.base_saturate.key_lookup_has _ _ dec k L v Hin) as [v' Hv'].
  pose proof (Proofs.base_saturate.key_lookup_in _ _ dec k L v' Hv') as Hi.
  rewrite (Hu v' Hi) in Hv'. exact Hv'.
Qed.

(* A value of key_lookup on a repr-shaped list (the shape of sat_repr). *)
Lemma ecl_o12_t2_sat_repr_gen {X Y : Type} (L : list (nat * (X * Y)))
    (j : nat) (x : X) (y : Y) :
  In (j, (x, y)) L ->
  (forall x' y', In (j, (x', y')) L -> x' = x /\ y' = y) ->
  (match key_lookup Nat.eq_dec j L with Some (_, t) => Some t | None => None end)
    = Some y.
Proof.
  intros Hin Hu.
  assert (Hk : key_lookup Nat.eq_dec j L = Some (x, y)).
  { apply ecl_o12_t2_key_of_in. exact Hin.
    intros [x' y'] Hv'. destruct (Hu x' y' Hv') as [-> ->]. reflexivity. }
  rewrite Hk. reflexivity.
Qed.

Lemma ecl_o12_t2_repr_in {X Y : Type} (L : list (nat * (X * Y)))
    (j : nat) (y : Y) :
  (match key_lookup Nat.eq_dec j L with Some (_, t) => Some t | None => None end)
    = Some y ->
  exists x, In (j, (x, y)) L.
Proof.
  intro H. destruct (key_lookup Nat.eq_dec j L) as [[x t]|] eqn:Ek.
  - cbn in H. injection H as <-.
    exists x. exact (Proofs.base_saturate.key_lookup_in _ _ Nat.eq_dec _ _ _ Ek).
  - discriminate H.
Qed.

Lemma ecl_o12_t2_trav_in {A B Ex : Type} (f : A -> B + Ex) :
  forall (l : list A) (M : list B), ecl_traverse f l = inl M ->
  forall x, In x l -> exists y, f x = inl y /\ In y M.
Proof.
  induction l as [|a l IH]; intros M HT x Hx.
  - destruct Hx.
  - cbn [ecl_traverse] in HT.
    destruct (f a) as [b|e] eqn:Fa.
    +       destruct (ecl_traverse f l) as [bs|e'] eqn:Tr.
      * cbn in HT. injection HT as <-.
        destruct Hx as [<-|Hx].
        -- exists b. split; [exact Fa | left; reflexivity].
        -- destruct (IH bs eq_refl x Hx) as [y [Fy Hy]].
           exists y. split; [exact Fy | right; exact Hy].
      * cbn in HT. discriminate HT.
    + cbn in HT. discriminate HT.
Qed.

Lemma ecl_o12_t2_trav_out {A B Ex : Type} (f : A -> B + Ex) :
  forall (l : list A) (M : list B), ecl_traverse f l = inl M ->
  forall y, In y M -> exists x, In x l /\ f x = inl y.
Proof.
  induction l as [|a l IH]; intros M HT y Hy.
  - cbn [ecl_traverse] in HT. injection HT as <-. destruct Hy.
  - cbn [ecl_traverse] in HT.
    destruct (f a) as [b|e] eqn:Fa.
    +       destruct (ecl_traverse f l) as [bs|e'] eqn:Tr.
      * cbn in HT. injection HT as <-.
        destruct Hy as [<-|Hy].
        -- exists a. split; [left; reflexivity | exact Fa].
        -- destruct (IH bs eq_refl y Hy) as [x [Hx Fx]].
           exists x. split; [right; exact Hx | exact Fx].
      * cbn in HT. discriminate HT.
    + cbn in HT. discriminate HT.
Qed.

(* A traversal that keeps keys: the entry of key k is the entry of its input. *)
Lemma ecl_o12_t2_trav_key {K X Y Ex : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (G : K * X -> (K * Y) + Ex) :
  (forall p y, G p = inl y -> fst y = fst p) ->
  forall (l : list (K * X)) (M : list (K * Y)), ecl_traverse G l = inl M ->
  forall k z j, key_lookup dec k l = Some z -> G (k, z) = inl (k, j) ->
  key_lookup dec k M = Some j.
Proof.
  intros HG l. induction l as [|[pk pz] l IH]; intros M HT k z j Hl HG2.
  - cbn [key_lookup] in Hl. discriminate Hl.
  - cbn [ecl_traverse] in HT.
    destruct (G (pk, pz)) as [[yk yv]|e] eqn:Gp.
    + pose proof (HG _ _ Gp) as Fy. cbn [fst] in Fy.
            destruct (ecl_traverse G l) as [M'|e'] eqn:Tr.
      * cbn in HT. injection HT as <-.
        revert Hl. cbn [key_lookup]. destruct (dec k pk) as [Ek|Nk]; intro Hl.
        -- cbn in Hl. injection Hl as <-.
           subst k.
           rewrite Gp in HG2. injection HG2 as Eyk Eyv.
           destruct (dec pk yk) as [_|N].
           ++ cbn. f_equal. exact Eyv.
           ++ exfalso. apply N. symmetry. exact Eyk.
        -- cbn in Hl. destruct (dec k yk) as [Ek2|Nk2].
           ++ exfalso. apply Nk. rewrite Ek2. exact Fy.
           ++ cbn. exact (IH M' eq_refl k z j Hl HG2).
      * cbn in HT. discriminate HT.
    + cbn in HT. discriminate HT.
Qed.

(* The first entry of key (fst p) in a traversal is the entry of p. *)
Lemma ecl_o12_t2_trav_first {K X Y Ex : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (G : K * X -> (K * Y) + Ex) :
  (forall p y, G p = inl y -> fst y = fst p) ->
  forall (L : list (K * X)),
  (forall p q, In p L -> In q L -> fst p = fst q -> p = q) ->
  forall M, ecl_traverse G L = inl M ->
  forall p y, In p L -> G p = inl y -> key_lookup dec (fst p) M = Some (snd y).
Proof.
  intros HG L HU M HT [pk px] [yk yv] Hp Gp.
  pose proof (HG _ _ Gp) as Fy. cbn [fst] in Fy.
  cbn [fst snd].
  apply ecl_o12_t2_key_of_in.
  - destruct (ecl_o12_t2_trav_in G L M HT (pk, px) Hp) as [y' [Gy' Hy']].
    rewrite Gp in Gy'. injection Gy' as <-.
    rewrite <- Fy. exact Hy'.
  - intros v' Hv'.
    destruct (ecl_o12_t2_trav_out G L M HT (pk, v') Hv') as [x [Hx Gx]].
    pose proof (HG _ _ Gx) as Fx. cbn [fst] in Fx.
    pose proof (HU x (pk, px) Hx Hp (eq_sym Fx)) as Exp.
    rewrite Exp, Gp in Gx. injection Gx as _ Ev.
    exact (eq_sym Ev).
Qed.

(* An fk entry of a row keeps the key; the number of an entry is the
   number of the target row. *)
Lemma ecl_o12_t2_match_fst {A C J Ex : Type} (rid : C -> option J) (er : Ex)
    (p : A * C) (y : A * J) :
  (match rid (snd p) with Some j => inl (fst p, j) | None => inr er end) = inl y ->
  fst y = fst p.
Proof.
  intro H. revert H. destruct (rid (snd p)) as [j|] eqn:Er; intro H; cbn in H.
  - injection H as <-. reflexivity.
  - discriminate H.
Qed.

Lemma ecl_o12_t2_match_some {A C J Ex : Type} (rid : C -> option J) (er : Ex)
    (p : A * C) (k : A) (j : J) :
  (match rid (snd p) with Some j0 => inl (fst p, j0) | None => inr er end)
    = inl (k, j) ->
  rid (snd p) = Some j.
Proof.
  intro H. revert H. destruct (rid (snd p)) as [j0|] eqn:Er; intro H; cbn in H.
  - injection H as _ Hj0. subst j0. reflexivity.
  - discriminate H.
Qed.

Theorem ecl_o12_t2_proof : Proofs.eval_comp_law_o12_iface.ecl_o12_t2.
Proof.
  unfold Proofs.eval_comp_law_o12_iface.ecl_o12_t2.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls.
  intros V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec.
  intros java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q.
  intros Q1 Q2 Q o o1 T2 A2 o12.
  cbv zeta.
  intros Hq1 Hnm Hok1 Hok2 Hqc He1 He2 He3 Hsks Hsch Hinst Hans Ho Ho1 Hread Ho12.
  (* the ens of o1 *)
  unfold Spec.eval_inst.eval_inst in Ho1.
  apply Proofs.eval_types.ev_bind_inv in Ho1 as [ens [Hens Ho1]]. cbn beta zeta in Ho1.
  apply Proofs.eval_types.ev_bind_inv in Ho1 as [fks [_ Ho1]]. cbn beta zeta in Ho1.
  apply Proofs.eval_types.ev_bind_inv in Ho1 as [atts [_ Ho1]]. cbn beta zeta in Ho1.
  injection Ho1 as Ho1.
  assert (Hevo : evo_ens o1 = ens) by (rewrite <- Ho1; reflexivity).
  destruct (Proofs.eval_comp_law_s_read.ecl_read_s_ens_shape V_eq_dec En1_eq_dec En2_eq_dec T q Q1 ens Hens)
    as [S1 S2].
  (* the tables *)
  unfold ecl_read, ecl_tables in Hread.
  destruct (ecl_fks V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) as [fks'|e0]
    eqn:Ef; [|discriminate Hread].
  injection Hread as HT2 _.
  assert (HR2 : sat_rows T2 = map (fun p => (fst p, (E.er_en (snd p), (t_gen (snd p) : term V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)))) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1))
    by (rewrite <- HT2; reflexivity).
  set (all := ecl_rows o1).
  assert (Hall : all = concat (map (fun p => snd (snd p)) ens))
    by (unfold all, ecl_rows; rewrite Hevo; reflexivity).
  assert (Hview : forall e', vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1) e'
      = match key_lookup En2_eq_dec e' ens with Some p => snd p | None => [] end).
  { intro e'. unfold ecl_out_view. cbn. rewrite Hevo. reflexivity. }
  (* membership in a view *)
  assert (Hv : forall e' r, In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1) e') ->
      In r all /\ E.er_en r = e').
  { intros e' r Hr. rewrite Hview in Hr.
    destruct (key_lookup En2_eq_dec e' ens) as [p0|] eqn:Ek; [|destruct Hr].
    apply Proofs.base_saturate.key_lookup_in in Ek.
    split.
    - rewrite Hall. apply in_concat. exists (snd p0). split.
      + apply in_map_iff. exists (e', p0). split; [reflexivity|exact Ek].
      + exact Hr.
    - exact (S1 _ Ek r Hr). }
  assert (Hnum : forall j r, In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
      <-> In r all /\ ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
            Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 r = Some j).
  { intros j r. unfold ecl_numbered, ecl_row_id.
    fold all.
    rewrite (Proofs.eval_comp_law_s_read.ecl_read_s_number_iff V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec all all 0 j r).
    split.
    - intros [k [Hk [Hj Hid]]]. split; [exact (nth_error_In _ _ Hk)|exact Hid].
    - intros [Hin Hid]. exists j.
      destruct (Proofs.eval_comp_law_s_read.ecl_read_s_index_spec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r all 0 j Hid)
        as [_ Hn].
      rewrite Nat.sub_0_r in Hn. refine (conj _ (conj _ _)); [exact Hn|reflexivity|exact Hid]. }
  assert (Hv2 : forall e' r, In r all -> E.er_en r = e' ->
      In r (vw_rows (ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1) e')).
  { intros e' r Hr Hen. rewrite Hall in Hr. apply in_concat in Hr as [l [Hl Hrl]].
    apply in_map_iff in Hl as [p [<- Hp]].
    assert (Ep : fst p = e') by (rewrite <- Hen; symmetry; exact (S1 p Hp r Hrl)).
    destruct (Proofs.base_saturate.key_lookup_has _ _ En2_eq_dec e' ens (snd p))
      as [p0 Hk]; [rewrite <- Ep; destruct p; exact Hp|].
    assert (Hp0 := Proofs.base_saturate.key_lookup_in _ _ En2_eq_dec _ _ _ Hk).
    assert (Epp : p = (e', p0)).
    { apply S2; [exact Hp|exact Hp0|]. cbn. exact Ep. }
    subst p. cbn in Hrl.
    rewrite Hview, Hk. exact Hrl. }
  assert (Hsat : forall e' j, In j (sat_en En2_eq_dec T2 e') <->
      exists r, In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)
      /\ E.er_en r = e').
  { intros e' j. unfold sat_en, rows_of. rewrite HR2.
    rewrite in_map_iff. split.
    - intros [[j' x] [Ej Hin]]. cbn in Ej. subst j'.
      apply in_map_iff in Hin as [[jj [en tm]] [Ex Hin]]. cbn in Ex.
      injection Ex as <- <-.
      apply filter_In in Hin as [Hin Hf].
      apply in_map_iff in Hin as [[j3 r] [Er Hin]].
      cbn in Er. injection Er as <- <- <-. cbn in Hf.
      destruct (En2_eq_dec (E.er_en r) e') as [Een|]; [|discriminate Hf].
      exists r. split; assumption.
    - intros [r [Hin Hen]].
      exists (j, t_gen r). split; [reflexivity|].
      apply in_map_iff. exists (j, (E.er_en r, t_gen r)). split; [reflexivity|].
      apply filter_In. split.
      + apply in_map_iff. exists (j, r). split; [reflexivity|exact Hin].
      + cbn. destruct (En2_eq_dec (E.er_en r) e') as [|N]; [reflexivity|exfalso; apply N; exact Hen]. }

  (* numbering uniqueness, and the repr of T2 is the numbered row *)
  assert (Hnu : forall j r s, In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) -> In (j, s) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) -> r = s).
  { intros j r s Hr Hs.
    destruct (proj1 (Hnum j r) Hr) as [_ Hr'].
    destruct (proj1 (Hnum j s) Hs) as [_ Hs'].
    exact (Proofs.eval_comp_law_s_read.ecl_read_s_index_inj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec r s all j Hr' Hs'). }
  assert (Hfwd : forall j r, In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) -> sat_repr T2 j = Some (t_gen r : term V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)).
  { intros j r Hjr. unfold sat_repr. rewrite HR2.
    apply ecl_o12_t2_sat_repr_gen with (x := E.er_en r).
    - rewrite in_map_iff. exists (j, r). split; [reflexivity | exact Hjr].
    - intros x' y' Hin. rewrite in_map_iff in Hin.
      destruct Hin as [[j' r'] [Ex Hin]].
      cbn in Ex. injection Ex as Ej Ex3 Ey3.
      subst j'.
      pose proof (Hnu _ _ _ Hin Hjr) as Err. subst r'.
      split; [symmetry; exact Ex3 | symmetry; exact Ey3]. }
  assert (Hbwd : forall j r, sat_repr T2 j = Some (t_gen r : term V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj) -> In (j, r) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)).
  { intros j r Hrep. unfold sat_repr in Hrep. rewrite HR2 in Hrep.
    destruct (ecl_o12_t2_repr_in _ j _ Hrep) as [x Hx].
    rewrite in_map_iff in Hx. destruct Hx as [[j' r'] [Ex Hin]].
    cbn in Ex. injection Ex as Ej _ Er.
    subst j'. subst r'. exact Hin. }
  split.
  - intros a j Hj.
    destruct (proj1 (Hsat a j) Hj) as [r [Hr Hen]].
    destruct (proj1 (Hnum j r) Hr) as [Hra Hid].
    exists r. split; [exact (Hfwd j r Hr) | split].
    + exact (Hv2 a r Hra Hen).
    + exact Hid.
  - intros j r k z Hrep Hfk.
    pose proof (Hbwd j r Hrep) as Hjr.
    unfold ecl_out_view in Hfk. cbn [vw_fk] in Hfk.
    destruct (key_lookup (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) r (evo_fks o1)) as [l|] eqn:Ekl;
      [|discriminate Hfk].
    assert (Hkl : key_lookup Fk2_eq_dec k l = Some z) by exact Hfk.
    set (G := fun (p : nat * eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) => match key_lookup (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (snd p) (evo_fks o1) with
                 | None => inr (@ere_no_fks _ Fk2 (snd p))
                 | Some l0 => match ecl_traverse ((ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) (snd p)) l0 with
                                | inr e => inr e
                                | inl l' => inl (fst p, l')
                                end
                 end).
    assert (Ef' : ecl_traverse G (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) = inl fks').
    { unfold ecl_fks in Ef. exact Ef. }
    assert (HG : forall p y, G p = inl y -> fst y = fst p).
    { intros p yy Hp. unfold G in Hp.
      destruct (key_lookup (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) (snd p) (evo_fks o1)) as [l0|] eqn:Ek0.
      -         destruct (ecl_traverse ((ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) (snd p)) l0) as [l'|e] eqn:Tr.
        + injection Hp as <-. reflexivity.
        + discriminate Hp.
      - discriminate Hp. }
    assert (HU : forall p q, In p (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) -> In q (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) -> fst p = fst q -> p = q).
    { intros [j1 r1] [j2 r2] H1 H2 Hf. cbn in Hf. subst j2.
      rewrite (Hnu _ _ _ H1 H2). reflexivity. }
    destruct (ecl_o12_t2_trav_in G _ _ Ef' (j, r) Hjr) as [yy [Gy Hy]].
    pose proof (ecl_o12_t2_trav_first Nat.eq_dec G HG _ HU fks' Ef' (j, r) yy Hjr Gy)
      as Hk.
    cbn [fst snd] in Hk.
    destruct yy as [yj l''].
    pose proof (HG (j, r) (yj, l'') Gy) as Fy0. cbn [fst] in Fy0. subst yj.
    assert (Et : ecl_traverse ((ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r) l = inl l'').
    { unfold G in Gy. cbn [snd] in Gy. rewrite Ekl in Gy.
      destruct (ecl_traverse ((ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r) l) as [l1|e1] eqn:Et.
      - injection Gy as El. subst l''. reflexivity.
      - discriminate Gy. }
    assert (Hin : In (k, z) l) by exact (Proofs.base_saturate.key_lookup_in _ _ Fk2_eq_dec k l z Hkl).
    destruct (ecl_o12_t2_trav_in _ l l'' Et (k, z) Hin) as [y2 [Fy2 Hy2]].
    destruct y2 as [yk j'].
    pose proof Fy2 as Fy2u. unfold ecl_fk_entry in Fy2u. cbn [snd] in Fy2u.
    pose proof (ecl_o12_t2_match_fst ((ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)) _ (k, z) (yk, j') Fy2u) as Fk.
    cbn [fst] in Fk. subst yk.
    pose proof (ecl_o12_t2_match_some ((ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1)) _ (k, z) k j' Fy2u) as Hid.
    assert (HGe : forall p y, (ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r p = inl y -> fst y = fst p).
    { intros p yy Hp. unfold ecl_fk_entry in Hp. exact (ecl_o12_t2_match_fst _ _ p yy Hp). }
    assert (Hk2 : key_lookup Fk2_eq_dec k l'' = Some j') by exact (ecl_o12_t2_trav_key Fk2_eq_dec ((ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) r) HGe l l'' Et k z j' Hkl Fy2).
    assert (HF2 : sat_fks T2 = fks').
    { rewrite <- HT2. reflexivity. }
    exists j'. split.
    + unfold sat_fk. rewrite HF2, Hk. cbn. exact Hk2.
    + assert (Hzin : In z all).
      { destruct (Proofs.eval_comp_law_s_read.ecl_read_s_index_spec V_eq_dec Ty_eq_dec
          Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
          z all 0 j' Hid) as [_ Hn].
        rewrite Nat.sub_0_r in Hn. exact (nth_error_In _ _ Hn). }
      exact (Hfwd j' z (proj2 (Hnum j' z) (conj Hzin Hid))).
Qed.

Print Assumptions ecl_o12_t2_proof.
