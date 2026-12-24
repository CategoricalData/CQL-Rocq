(* Helper file for piece pi-fk-path-comp (statement:
   Spec/pi_fk_path_comp.v). Proofs/pi_fk_path_comp_long.v Requires it,
   and Proofs/pi_fk_path_comp.v Requires _long; the final proof
   pi_fk_path_comp_proof is in Proofs/pi_fk_path_comp.v.

   Contents (all Qed, no axioms):
     - Section Helpers: pfc_shift_app/nil, pfc_omap_nil, pfc_omap_Forall2.
     - pfc_step_exists: at every row (t, j), a key fk whose first entry in
       T's sch_fks is t -> t1 has an entry (t1, j1) in po_fks (via
       pft_table_lookup, fks_from = first_keys, pi_fk_one's answer shape).
     - pfc_path_end_snoc, pfc_reach: the first conjunct plus the
       existence of beta: pfs_eval of the path from (t, j) gives
       pv_row (t', j'), and (t', j') is a row (part P', nth j' = beta).
       Uses pi_fk_target_sound_proof for the row's existence.
     - Section Assign, pfc_reach_rel: for EVERY path (any length),
       following u from (t, j) reaches a row (t', j') = beta of part P',
       and Forall2 (pfc_rel P P' ks alpha) over P''s generators and
       pe_assign beta; pfc_rel_assign turns that into
       pfc_pre_assign P P' ks alpha = Some (pe_assign beta).
       So conjuncts 1-6 of the statement (eval, beta, P, P', a, a =
       pe_assign beta) are proved here; only want (conjuncts 7-8) is
       left to the other files. Uses ytab_nf_repr/compose,
       pi_nodup_gens, pi_parts_by_prep, target_sound (a),
       pu_decider_right dY with js = [] and declare_monotone_nil.
     - Section Reduce, pfc_main_of_want: every conjunct of the statement
       follows from pu_setting_pi, NoDup, the row and path hypotheses and
       one hypothesis W: at the row beta the path reaches (with the
       Forall2 assignment fact already proved), pfc_want_ok P P' ks alpha
       beta (= conjuncts 7-8).
     - pfc_eval_nil, pfc_eval_one (pfs_eval of a path of length 0 / 1);
       Definition pfc_want_long (W for 2 <= length ks, with setting and
       NoDup available); pfc_main_of_long: pfc_want_long -> the
       statement for the section's data; top level: Definition
       pfc_want_long_all (pfc_want_long for every setting) and
       pfc_main_of_long_all: pfc_want_long_all -> pi_fk_path_comp.
   Paths of length 0 and 1 are handled in Proofs/pi_fk_path_comp_short.v
   (pfs_want_nil, pfs_want_one) and Proofs/pi_fk_path_comp_want.v
   (pfc_want_exists, pfc_want_entry), both Required below.
   pfc_want_one and pfc_ask_sorted_eq_with are in
   Proofs/pi_fk_path_comp_short.v. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.pi_inst Spec.pi_fk_path_comp.
From CqlCoq Require Spec.base_saturate Spec.base_schema Spec.base_mapping Spec.delta_inst.
From CqlCoq Require Import Proofs.pi_parts_by_prep Proofs.pi_fk_target_sound.
Set Warnings "-register-all".

Section Helpers.
Context {V Ty Sym Fk2 Att2 Obj : Type}.

Lemma pfc_shift_app (ks : list Fk2) (k : Fk2)
    (u : term V Ty Sym Fk2 Att2 unit Empty_set Obj) :
  pfc_shift (ks ++ [k]) u = pfc_shift ks (pi_shift V Ty Sym Fk2 Att2 Obj k u).
Proof. unfold pfc_shift. rewrite fold_right_app. reflexivity. Qed.

Lemma pfc_shift_nil (u : term V Ty Sym Fk2 Att2 unit Empty_set Obj) :
  pfc_shift [] u = u.
Proof. reflexivity. Qed.

Lemma pfc_omap_nil {A B : Type} (f : A -> option B) :
  pfc_omap f [] = Some [].
Proof. reflexivity. Qed.

Lemma pfc_omap_Forall2 {A B : Type} (f : A -> option B) (l : list A) (bs : list B) :
  pfc_omap f l = Some bs -> Forall2 (fun a b => f a = Some b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H; simpl in H.
  - inversion H; constructor.
  - destruct (f a) as [b|] eqn:Ef; [|discriminate].
    destruct (pfc_omap f l) as [bs'|] eqn:Eo; [|discriminate].
    inversion H; subst. constructor; auto.
Qed.
End Helpers.

(* ------------------------------------------------------------------ *)
(* Following a path in po_fks always gets somewhere.          *)
(* ------------------------------------------------------------------ *)

Lemma pfc_lookup_filter_ne {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k k' : K) (L : list (K * X)) :
  k <> k' ->
  Spec.base_saturate.key_lookup dec k
    (filter (fun p => if dec (fst p) k' then false else true) L)
  = Spec.base_saturate.key_lookup dec k L.
Proof.
  intro Hne. induction L as [|[k0 v0] L IH]; [reflexivity|].
  cbn [filter fst]. destruct (dec k0 k') as [->|Hk0].
  - cbn [Spec.base_saturate.key_lookup]. destruct (dec k k') as [Hkk|_];
      [contradiction | exact IH].
  - cbn [Spec.base_saturate.key_lookup]. destruct (dec k k0); [reflexivity | exact IH].
Qed.

Lemma pfc_lookup_first_keys {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (L : list (K * X)) :
  Spec.base_saturate.key_lookup dec k (Spec.base_saturate.first_keys dec L)
  = Spec.base_saturate.key_lookup dec k L.
Proof.
  induction L as [|[k0 v0] L IH]; [reflexivity|].
  cbn [Spec.base_saturate.first_keys Spec.base_saturate.key_lookup].
  destruct (dec k k0) as [_|Hne]; [reflexivity|].
  rewrite pfc_lookup_filter_ne by exact Hne. exact IH.
Qed.

Lemma pfc_lookup_from {K E : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (edec : forall x y : E, {x = y} + {x <> y})
    (k : K) (t t1 : E) (L : list (K * (E * E))) :
  Spec.base_saturate.key_lookup dec k L = Some (t, t1) ->
  Spec.base_saturate.key_lookup dec k
    (map (fun p => (fst p, snd (snd p)))
       (filter (fun p => if edec (fst (snd p)) t then true else false) L))
  = Some t1.
Proof.
  induction L as [|[k0 [s d]] L IH]; intro H; [discriminate H|].
  cbn [Spec.base_saturate.key_lookup] in H. cbn [filter fst snd].
  destruct (dec k k0) as [<-|Hne].
  - injection H as -> ->. destruct (edec t t) as [_|C]; [|contradiction].
    cbn [map fst snd Spec.base_saturate.key_lookup].
    destruct (dec k k) as [_|C]; [reflexivity|contradiction].
  - destruct (edec s t).
    + cbn [map fst snd Spec.base_saturate.key_lookup].
      destruct (dec k k0) as [C|_]; [contradiction|]. exact (IH H).
    + exact (IH H).
Qed.

Lemma pfc_fks_from_lookup {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (fk : Fk) (t t1 : En) :
  Spec.base_saturate.key_lookup Fk_eq_dec fk (Spec.base_schema.sch_fks sc)
    = Some (t, t1) ->
  Spec.base_saturate.key_lookup Fk_eq_dec fk
    (Spec.base_saturate.fks_from En_eq_dec Fk_eq_dec sc t) = Some t1.
Proof.
  intro H. unfold Spec.base_saturate.fks_from.
  apply (pfc_lookup_from Fk_eq_dec En_eq_dec fk t t1).
  rewrite pfc_lookup_first_keys. exact H.
Qed.

Lemma pfc_lookup_forall2 {K E N : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (xs : list (K * E)) (fs : list (K * (E * N))) (k : K) (v : E) :
  Forall2 (fun p r => fst r = fst p /\ fst (snd r) = snd p) xs fs ->
  Spec.base_saturate.key_lookup dec k xs = Some v ->
  exists n, Spec.base_saturate.key_lookup dec k fs = Some (v, n).
Proof.
  intro H. induction H as [|[k0 e0] [k1 [e1 n1]] xs fs [Hk He] _ IH]; intro Hl;
    [discriminate Hl|].
  cbn [fst snd] in Hk, He. subst k1 e1.
  cbn [Spec.base_saturate.key_lookup] in Hl |- *.
  destruct (dec k k0); [injection Hl as ->; exists n1; reflexivity | exact (IH Hl)].
Qed.

(* The answer of pi_fk_one names the key and entity it was asked. *)
Lemma pfc_fk_one_shape {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec dp parts P i x
    (p : Fk2 * En2) (r : Fk2 * (En2 * nat)) :
  Spec.pi_inst.pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec dp parts P i x p = pi_ok r ->
  fst r = fst p /\ fst (snd r) = snd p.
Proof.
  intro Hp. unfold Spec.pi_inst.pi_fk_one in Hp. cbv zeta in Hp.
  destruct (Spec.base_saturate.key_lookup En2_eq_dec (snd p)
              (map (fun q => (Spec.pi_inst.pp_en q, q)) parts)) as [P'|];
    [|discriminate Hp].
  destruct (pib_inv _ _ _ Hp) as (a & _ & Hp1). cbv beta in Hp1.
  destruct (pib_inv _ _ _ Hp1) as (want & _ & Hp2). cbv beta in Hp2.
  destruct (pib_inv _ _ _ Hp2) as (oj & _ & Hp3). cbv beta in Hp3.
  destruct oj as [j0|]; [|discriminate Hp3].
  injection Hp3 as <-. split; reflexivity.
Qed.

Section Step.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.

(* One foreign key of T from t (first entry of sch_fks) has an entry,
   to its target entity, at every row of t in po_fks. *)
Lemma pfc_step_exists java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (t : En2) (j : nat) P alpha (fk : Fk2) (t1 : En2) :
  @Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
  Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)) = Some P ->
  nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  Spec.base_saturate.key_lookup Fk2_eq_dec fk
    (Spec.base_schema.sch_fks (Spec.base_mapping.map_dst M)) = Some (t, t1) ->
  exists l j1,
    Spec.base_saturate.key_lookup (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
      (t, j) (Spec.pi_inst.po_fks o) = Some l
    /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some (t1, j1).
Proof.
  intros Hpi HP Halpha Hfk.
  unfold Spec.pi_inst.pi_inst in Hpi.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w]; [|discriminate Hpi].
  unfold Spec.pi_inst.pi_of_tables in Hpi.
  destruct (pib_inv _ _ _ Hpi) as (pres & Hpres & H1). cbv beta in H1.
  destruct (pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (pib_inv _ _ _ H4) as (fks & Hfks & H5). cbv beta zeta in H5.
  destruct (pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o.
  cbn [Spec.pi_inst.po_parts Spec.pi_inst.po_fks] in HP |- *.
  set (dp := dI fuel (Spec.pi_inst.pi_dec_collage IP js)) in *.
  assert (Hen : Spec.pi_inst.pp_en P = t).
  { apply pft_key_lookup_in in HP. apply in_map_iff in HP.
    destruct HP as (q & Hq & _). injection Hq as Hq1 Hq2. subst P. exact Hq1. }
  unfold Spec.pi_inst.pi_fk_table in Hfks.
  destruct (pib_inv _ _ _ Hfks) as (lsf & Hlsf & Hf2). cbv beta in Hf2.
  injection Hf2 as Hf2. subst fks.
  destruct (pft_table_lookup (E := En2) (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
              En2_eq_dec Spec.pi_inst.pp_en Spec.pi_inst.pp_elems
              (fun P i x =>
                 Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                   (Spec.pi_inst.pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                      En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec dp parts P i x)
                   (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                      (Spec.base_mapping.map_dst M) (Spec.pi_inst.pp_en P)))
              parts lsf Hlsf t P j alpha HP Halpha) as (fs & Hfs & Hkf).
  exists fs. rewrite Hen in Hfs. cbv beta in Hfs.
  apply pi_map_forall2 in Hfs.
  pose proof (pfc_fks_from_lookup En2_eq_dec Fk2_eq_dec _ fk t t1 Hfk) as Hff.
  assert (H2' : Forall2 (fun p r => fst r = fst p /\ fst (snd r) = snd p)
                  (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                     (Spec.base_mapping.map_dst M) t) fs).
  { refine (pft_forall2_mono _ _ _ _ _ Hfs). intros p r Hr.
    exact (pfc_fk_one_shape _ _ _ _ _ _ _ _ _ p r Hr). }
  destruct (pfc_lookup_forall2 Fk2_eq_dec _ _ fk t1 H2' Hff) as (n & Hn).
  exists n. split; [exact Hkf | exact Hn].
Qed.
End Step.

Lemma pfc_path_end_snoc {V Ty En Sym Fk Att Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (sc : Spec.base_schema.schema V Ty En Sym Fk Att Obj) (ks : list Fk) (k : Fk) :
  forall t t', pfc_path_end En_eq_dec Fk_eq_dec sc t (ks ++ [k]) = Some t' ->
  exists tm, pfc_path_end En_eq_dec Fk_eq_dec sc t ks = Some tm
    /\ Spec.base_saturate.key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks sc)
       = Some (tm, t').
Proof.
  induction ks as [|k0 ks IH]; intros t t' H.
  - cbn [app pfc_path_end] in H |- *. exists t. split; [reflexivity|].
    destruct (Spec.base_saturate.key_lookup Fk_eq_dec k (Spec.base_schema.sch_fks sc))
      as [[s d]|]; [|discriminate H].
    destruct (En_eq_dec s t) as [->|]; [|discriminate H].
    injection H as ->. reflexivity.
  - cbn [app pfc_path_end] in H |- *.
    destruct (Spec.base_saturate.key_lookup Fk_eq_dec k0 (Spec.base_schema.sch_fks sc))
      as [[s d]|]; [|discriminate H].
    destruct (En_eq_dec s t); [|discriminate H].
    exact (IH d t' H).
Qed.

Section Reach.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.

(* Following a path u of T in the variable x from row (t, j) in po_fks
   reaches a row of the entity where the path ends. *)
Lemma pfc_reach java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :
  @Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
  forall ks t j P alpha t',
  Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)) = Some P ->
  nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
  exists j' P' beta,
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
    /\ Spec.base_saturate.key_lookup En2_eq_dec t'
         (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)) = Some P'
    /\ nth_error (Spec.pi_inst.pp_elems P') j' = Some beta.
Proof.
  intro Hpi.
  induction u as [v| | |k a IH| | |]; intros ks t j P alpha t' HP Ha Hks Hend;
    cbn [pfc_path_fks] in Hks; try discriminate Hks.
  - destruct (V_eq_dec v x) as [->|]; [|discriminate Hks].
    injection Hks as <-. cbn [pfc_path_end] in Hend. injection Hend as <-.
    exists j, P, alpha. split; [|split; assumption].
    cbn [Spec.pi_fk_sound.pfs_eval]. destruct (V_eq_dec x x); [reflexivity|contradiction].
  - destruct (pfc_path_fks V_eq_dec x a) as [ks0|] eqn:Ha0; [|discriminate Hks].
    injection Hks as <-.
    destruct (pfc_path_end_snoc En2_eq_dec Fk2_eq_dec _ ks0 k t t' Hend)
      as (tm & Hend0 & Hk).
    destruct (IH ks0 t j P alpha tm HP Ha eq_refl Hend0) as (jm & Pm & am & Hev & HPm & Ham).
    destruct (pfc_step_exists java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o tm jm Pm am k t'
                Hpi HPm Ham Hk) as (l & j1 & Hl & Hk1).
    assert (Hsat : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                     Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
    { unfold Spec.pi_inst.pi_inst in Hpi.
      destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
        as [IT|w]; [exists IT; reflexivity | discriminate Hpi]. }
    destruct Hsat as (IT & HIT).
    destruct (pi_fk_target_sound_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o tm jm Pm am l k t' j1
                HIT Hpi HPm Ham Hl Hk1) as (_ & P' & beta & HP' & Hb & _).
    exists j1, P', beta. split; [|split; assumption].
    cbn [Spec.pi_fk_sound.pfs_eval]. rewrite Hev.
    unfold Spec.pi_universal.pu_key_eq_dec. rewrite Hl, Hk1. reflexivity.
Qed.
End Reach.

(* ================================================================== *)
(* The assignment conjunct for every path.                             *)
(* The Requires below come after the code above on purpose: Proofs.    *)
(* pi_inst sets global Arguments on pi_map/pi_bind, which the explicit *)
(* pi_map in pfc_step_exists would not accept.                         *)
(* ================================================================== *)
From CqlCoq Require Proofs.pi_inst Proofs.pi_nodup_unique_match Proofs.ytab_nf_compose
  Proofs.declare_monotone Proofs.delta_inst_valid Proofs.delta_functor.
From CqlCoq Require Spec.pi_universal Spec.pi_repr Spec.base_instance Spec.ytab_nf_compose
  Spec.pi_parts_by_prep Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Proofs.pi_fk_path_comp_want Proofs.pi_fk_path_comp_short.

Lemma pfc_omap_of_Forall2 {A B : Type} (f : A -> option B) (l : list A) (bs : list B) :
  Forall2 (fun a b => f a = Some b) l bs -> pfc_omap f l = Some bs.
Proof.
  intro H. induction H as [|a b l bs Hab _ IH]; cbn [pfc_omap]; [reflexivity|].
  rewrite Hab, IH. reflexivity.
Qed.

Lemma pfc_forall2_of_fst {A B C : Type} (R : (A * B) -> (A * C) -> Prop)
    (l : list (A * B)) (m : list (A * C)) :
  map fst m = map fst l ->
  (forall p q, In p l -> In q m -> fst q = fst p -> R p q) -> Forall2 R l m.
Proof.
  revert m. induction l as [|p l IH]; intros [|q m] Hm H; cbn [map] in Hm;
    try discriminate Hm.
  - constructor.
  - injection Hm as H1 H2. constructor.
    + apply H; [left; reflexivity | left; reflexivity | exact H1].
    + apply IH; [exact H2|]. intros p' q' Hp Hq. apply H; right; assumption.
Qed.

Section Assign.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation GENS P := (Spec.base_instance.inst_gens
    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).

(* gp's image under alpha precomposed with y(ks) is ri. *)
Definition pfc_rel (P Pn : PART) (ks : list Fk2) (alpha : ELEM)
    (gp : Spec.delta_inst.delta_row En1 * En1) (ri : Spec.delta_inst.delta_row En1 * nat)
    : Prop :=
  fst ri = fst gp
  /\ exists x, pfc_path_row Fk2_eq_dec P Pn ks (snd (fst gp)) = Some x
     /\ Spec.base_saturate.key_lookup (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
          (fst (fst gp), x) (Spec.pi_inst.pe_assign alpha) = Some (snd ri).

Lemma pfc_prep_ytab t YT DO pl :
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
  Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
    (Spec.base_mapping.map_dst M) tt t = Spec.pi_repr.rr_ok YT.
Proof.
  intro H. unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  match type of H with
  | context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
      destruct x as [YT0|w] eqn:E1
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x as [YA|w] eqn:E2
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
      destruct x as [DO0|w] eqn:E3
  end; [|discriminate H].
  cbv zeta in H.
  destruct (pib_inv _ _ _ H) as (pl0 & _ & H4). cbv beta in H4.
  injection H4 as <- _ _. reflexivity.
Qed.

Lemma pfc_part_facts t (P : PART) :
  PI = Spec.pi_inst.pi_ok o -> LKP t = Some P ->
  Spec.pi_inst.pp_en P = t /\ In P (Spec.pi_inst.po_parts o)
  /\ Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
       (Spec.base_mapping.map_dst M) tt t = Spec.pi_repr.rr_ok (Spec.pi_inst.pp_ytab P)
  /\ exists YA,
       Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
         Spec.base_talg.empty_set_eq_dec Obj_eq_dec M (Spec.pi_inst.pp_ytab P) YA
       = Spec.delta_inst.dl_ok (Spec.pi_inst.pp_delta P).
Proof.
  intros Hpi HP.
  apply pft_key_lookup_in in HP. apply in_map_iff in HP.
  destruct HP as (q & Hq & Hin). injection Hq as Hen Hq. subst q.
  destruct (pi_parts_by_prep_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ Hpi) as [Hfix _].
  destruct (forall2_in_r _ _ _ Hfix P Hin) as (t0 & _ & Ht0 & Hprep).
  rewrite <- Ht0 in Hprep. rewrite Hen in Hprep.
  split; [exact Hen|]. split; [exact Hin|]. split.
  - exact (pfc_prep_ytab _ _ _ _ Hprep).
  - eapply Proofs.pi_inst.prep_delta. exact Hprep.
Qed.

Lemma pfc_elem_keys (P : PART) (alpha : ELEM) :
  PI = Spec.pi_inst.pi_ok o -> In P (Spec.pi_inst.po_parts o) ->
  In alpha (Spec.pi_inst.pp_elems P) ->
  map fst (Spec.pi_inst.pe_assign alpha) = map fst (GENS P).
Proof.
  intros H HP Ha.
  apply Proofs.pi_inst.part_inv in H. destruct H as (IT & HS0 & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & HPe & _ & HE).
  destruct (Proofs.pi_inst.elems_inv HE alpha Ha) as (a' & ch & T & Hin & _ & _ & Ea).
  apply in_flat_map in Hin. destruct Hin as (a0 & Ha0 & Hin).
  apply in_map_iff in Hin. destruct Hin as (ch0 & Eq & _). injection Eq as <- <-.
  rewrite Ea. cbn [Spec.pi_inst.pe_assign]. rewrite HPd.
  exact (Proofs.pi_nodup_unique_match.pnu_choices_keys _ _ _ _ Ha0).
Qed.

(* ks = []: alpha's own assignment. *)
Lemma pfc_rel_nil t (P : PART) (alpha : ELEM) :
  PI = Spec.pi_inst.pi_ok o ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  LKP t = Some P -> In alpha (Spec.pi_inst.pp_elems P) ->
  Forall2 (pfc_rel P P [] alpha) (GENS P) (Spec.pi_inst.pe_assign alpha).
Proof.
  intros Hpi HS HP Ha.
  destruct (pfc_part_facts t P Hpi HP) as (Hen & Hin & Hrt & YA & HD).
  apply pfc_forall2_of_fst; [exact (pfc_elem_keys P alpha Hpi Hin Ha)|].
  intros [r en] [r' i] Hg Hri Hf. cbn [fst snd] in Hf |- *. subst r'.
  split; [reflexivity|].
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD) as [Hg' _].
  rewrite Hg' in Hg.
  apply (proj1 (Proofs.delta_inst_valid.delta_inst_rows_proof _ _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)) in Hg.
  destruct Hg as (_ & en2 & x & _ & Hx & Er). subst r.
  destruct (Proofs.ytab_nf_compose.ytab_nf_repr_proof _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ Hrt Hx) as (u & Hu & Hnf).
  exists x. split.
  - cbn [fst snd]. unfold pfc_path_row. rewrite Hu. rewrite pfc_shift_nil. exact Hnf.
  - cbn [fst snd].
    exact (proj2 (Proofs.pi_nodup_unique_match.pi_nodup_gens_proof _ _ _ _ _ _ _ _ _ _ _ _
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpi HS Hin)
             alpha (en, x) i Ha Hri).
Qed.

Lemma pfc_dY_right_nil :
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
    Obj_eq_dec En2_eq_dec dY ->
  forall Z q, dY fuel Z = Spec.base_decide.built_ok q ->
  Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec
    (Spec.base_saturate_correct.col_theory Z) q.
Proof.
  intros HdY Z q Hq.
  pose proof (HdY fuel Z q [] Hq (fun p (Hp : In p []) => False_ind _ Hp)) as H.
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof in H. exact H.
Qed.

(* pfc_reach with the assignment: beta's assignment is alpha's
   precomposed with y(ks), generator by generator. *)
Lemma pfc_reach_rel (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) :
  PI = Spec.pi_inst.pi_ok o ->
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
    Obj_eq_dec En2_eq_dec dY ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  forall ks t j (P : PART) (alpha : ELEM) t',
  LKP t = Some P ->
  nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
  exists j' (P' : PART) (beta : ELEM),
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
    /\ LKP t' = Some P'
    /\ nth_error (Spec.pi_inst.pp_elems P') j' = Some beta
    /\ Forall2 (pfc_rel P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta).
Proof.
  intros Hpi HdY HS.
  pose proof (pfc_dY_right_nil HdY) as Hans.
  induction u as [v| | |k a IH| | |]; intros ks t j P alpha t' HP Ha Hks Hend;
    cbn [pfc_path_fks] in Hks; try discriminate Hks.
  - destruct (V_eq_dec v x) as [->|]; [|discriminate Hks].
    injection Hks as <-. cbn [pfc_path_end] in Hend. injection Hend as <-.
    exists j, P, alpha. split; [|split; [exact HP|split; [exact Ha|]]].
    + cbn [Spec.pi_fk_sound.pfs_eval]. destruct (V_eq_dec x x); [reflexivity|contradiction].
    + exact (pfc_rel_nil t P alpha Hpi HS HP (nth_error_In _ _ Ha)).
  - destruct (pfc_path_fks V_eq_dec x a) as [ks0|] eqn:Ha0; [|discriminate Hks].
    injection Hks as <-.
    destruct (pfc_path_end_snoc En2_eq_dec Fk2_eq_dec _ ks0 k t t' Hend)
      as (tm & Hend0 & Hk).
    destruct (IH ks0 t j P alpha tm HP Ha eq_refl Hend0)
      as (jm & Pm & am & Hev & HPm & Ham & HF).
    destruct (pfc_step_exists java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o tm jm Pm am k t'
                Hpi HPm Ham Hk) as (l & j1 & Hl & Hk1).
    assert (Hsat : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                     Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
    { clear IH. unfold Spec.pi_inst.pi_inst in Hpi.
      destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
        as [IT|w]; [exists IT; reflexivity | discriminate Hpi]. }
    destruct Hsat as (IT & HIT).
    destruct (pi_fk_target_sound_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o tm jm Pm am l k t' j1
                HIT Hpi HPm Ham Hl Hk1) as (_ & P' & beta & HP' & Hb & HA1 & _).
    exists j1, P', beta. split; [|split; [exact HP'|split; [exact Hb|]]].
    + cbn [Spec.pi_fk_sound.pfs_eval]. rewrite Hev.
      unfold Spec.pi_universal.pu_key_eq_dec. rewrite Hl, Hk1. reflexivity.
    + destruct (pfc_part_facts t P Hpi HP) as (_ & _ & HYT & _).
      destruct (pfc_part_facts tm Pm Hpi HPm) as (_ & _ & HYTm & _).
      destruct (pfc_part_facts t' P' Hpi HP') as (_ & _ & HYTn & _).
      assert (Hend1 : pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M)
                        tm [k] = Some t').
      { cbn [pfc_path_end]. rewrite Hk. destruct (En2_eq_dec tm tm); [reflexivity|contradiction]. }
      refine (pft_forall2_mono _ _ _ _ _ HA1). intros gp ri (Hf & xm & Hrow & Hlk).
      split; [exact Hf|].
      apply pft_key_lookup_in in Hlk.
      destruct (forall2_in_r _ _ _ HF _ Hlk) as (gpm & _ & Hf2 & xx & Hpr & Hlk2).
      cbn [fst snd] in Hf2, Hlk2. rewrite <- Hf2 in Hpr, Hlk2. cbn [fst snd] in Hpr, Hlk2.
      exists xx. split; [|exact Hlk2].
      unfold Spec.pi_inst.pi_fk_row in Hrow.
      destruct (Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P') (snd (fst gp)))
        as [rep|] eqn:Hr; [|discriminate Hrow].
      destruct (Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                  (Spec.pi_inst.pp_ytab Pm) (Spec.pi_inst.pi_shift V Ty Sym Fk2 Att2 Obj k rep))
        as [xm'|] eqn:Hn; [|discriminate Hrow].
      injection Hrow as <-.
      unfold pfc_path_row in Hpr.
      destruct (Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab Pm) xm')
        as [rep'|] eqn:Hr'; [|discriminate Hpr].
      unfold pfc_path_row. rewrite Hr.
      rewrite <- (Proofs.ytab_nf_compose.ytab_nf_compose_proof _ _ _ _ _ _ _
                    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    HYT HYTm HYTn (fun Z q _ Hq => Hans Z q Hq) (fun Z q _ Hq => Hans Z q Hq)
                    Hend0 Hend1 Hr Hn Hr').
      exact Hpr.
Qed.

Lemma pfc_rel_assign (P Pn : PART) ks (alpha beta : ELEM) :
  Forall2 (pfc_rel P Pn ks alpha) (GENS Pn) (Spec.pi_inst.pe_assign beta) ->
  pfc_pre_assign En1_eq_dec Fk2_eq_dec P Pn ks alpha = Some (Spec.pi_inst.pe_assign beta).
Proof.
  intro H. unfold pfc_pre_assign. apply pfc_omap_of_Forall2.
  refine (pft_forall2_mono _ _ _ _ _ H). intros [r0 en] [r i] (Hf & xx & Hp & Hl).
  cbn [fst snd] in Hf, Hp, Hl |- *. subst r. cbv beta zeta. cbn [fst snd].
  rewrite Hp, Hl. reflexivity.
Qed.

(* pfc_want_one  now lives in Proofs/pi_fk_path_comp_short.v,
   with the short-path want lemmas that use it. *)

End Assign.

(* ================================================================== *)
(* The decider step with sorts read in pu_th_with, and the             *)
(* reduction of the statement to its want part.                        *)
(* ================================================================== *)

(* pfc_ask_sorted_eq_with  now lives in
   Proofs/pi_fk_path_comp_short.v. *)

Section Reduce.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation GENS P := (Spec.base_instance.inst_gens
    (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P))).


(* The part of the statement this reduction leaves (conjuncts 7-8): at
   the row beta the path reaches, the wanted values exist and beta's
   value at each free null is pu_eqI-equal to it. *)
Definition pfc_want_ok (P P' : PART) (ks : list Fk2) (alpha beta : ELEM) : Prop :=
  exists want,
    pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ forall g v, In (g, v) want ->
       exists w,
         Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
           (Spec.pi_inst.pe_tf beta) g = Some w
         /\ Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v.

(* The statement, for the data of this section, from its want part
   (taken as a hypothesis W at the rows the path reaches). *)
Lemma pfc_main_of_want (fk_var : V) t j (alpha : ELEM) (x : V)
    (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) ks t' :
  Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
    fuel size M IP o ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
  (forall j' (P P' : PART) (beta : ELEM),
     LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
     Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
       = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j')) ->
     LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
     Forall2 (pfc_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec
                Fk2_eq_dec P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
     pfc_want_ok P P' ks alpha beta) ->
  exists (j' : nat) (beta : ELEM) (P P' : PART)
         (a : list (Spec.delta_inst.delta_row En1 * nat))
         (want : list (Spec.base_talg.talg_gen Empty_set Att2
                       * term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
    /\ Spec.pi_universal.pu_row En2_eq_dec o (t', j') = Some beta
    /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
    /\ Spec.pi_universal.pu_part En2_eq_dec o t' = Some P'
    /\ pfc_pre_assign En1_eq_dec Fk2_eq_dec P P' ks alpha = Some a
    /\ Spec.pi_inst.pe_assign beta = a
    /\ pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ (forall g v, In (g, v) want ->
          exists w,
            Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.pi_inst.pe_tf beta) g = Some w
            /\ Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v).
Proof.
  intros Hset HS Hrow Hks Hend W.
  destruct Hset as (_ & _ & _ & _ & _ & _ & _ & _ & HdY & Hpi).
  unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part in Hrow. cbn [fst snd] in Hrow.
  destruct (LKP t) as [P|] eqn:HP; [|discriminate Hrow].
  destruct (pfc_reach_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
              obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              dI dY fuel size M IP o x u Hpi HdY HS ks t j P alpha t' HP Hrow Hks Hend)
    as (j' & P' & beta & Hev & HP' & Hb & HF).
  destruct (W j' P P' beta eq_refl Hrow Hev HP' Hb HF) as (want & Hw & Hwv).
  exists j', beta, P, P', (Spec.pi_inst.pe_assign beta), want.
  split; [exact Hev|].
  split; [unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part; cbn [fst snd];
          rewrite HP'; exact Hb|].
  split; [unfold Spec.pi_universal.pu_part; exact HP|].
  split; [unfold Spec.pi_universal.pu_part; exact HP'|].
  split; [exact (pfc_rel_assign V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                   En1_eq_dec Fk2_eq_dec P P' ks alpha beta HF)|].
  split; [reflexivity|].
  split; [exact Hw | exact Hwv].
Qed.

(* ---------------------------------------------------------------- *)
(* The short paths closed; the statement from the long ones.         *)
(* ---------------------------------------------------------------- *)

Lemma pfc_eval_nil (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) r :
  pfc_path_fks V_eq_dec x u = Some [] ->
  Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r u
  = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r).
Proof.
  induction u as [v| | |k a IH| | |]; intro H; cbn [pfc_path_fks] in H; try discriminate H.
  - destruct (V_eq_dec v x) as [->|]; [|discriminate H].
    cbn [Spec.pi_fk_sound.pfs_eval]. destruct (V_eq_dec x x); [reflexivity|contradiction].
  - destruct (pfc_path_fks V_eq_dec x a) as [ks0|]; [|discriminate H].
    injection H as H. destruct ks0; discriminate H.
Qed.

Lemma pfc_eval_one (x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) k r l r' :
  pfc_path_fks V_eq_dec x u = Some [k] ->
  Spec.base_saturate.key_lookup (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
    r (Spec.pi_inst.po_fks o) = Some l ->
  Spec.base_saturate.key_lookup Fk2_eq_dec k l = Some r' ->
  Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x r u
  = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r').
Proof.
  intros H Hl Hk.
  destruct u as [v| | |k0 a| | |]; cbn [pfc_path_fks] in H; try discriminate H.
  - destruct (V_eq_dec v x); discriminate H.
  - destruct (pfc_path_fks V_eq_dec x a) as [ks0|] eqn:Ha; [|discriminate H].
    injection H as H.
    destruct ks0 as [|k1 ks0].
    + cbn [app] in H. injection H as ->.
      cbn [Spec.pi_fk_sound.pfs_eval]. rewrite (pfc_eval_nil x a r Ha).
      unfold Spec.pi_universal.pu_key_eq_dec. rewrite Hl, Hk. reflexivity.
    + cbn [app] in H. injection H as _ H. destruct ks0; discriminate H.
Qed.

(* The one hypothesis left: W for every path of length >= 2, at the
   row beta the path reaches (pfc_main_of_want's W restricted to
   2 <= length ks, with the setting and NoDup available). *)
Definition pfc_want_long : Prop :=
  forall (fk_var x : V) (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj)
         (ks : list Fk2) (t : En2) (j : nat) (alpha : ELEM) (t' : En2) (j' : nat)
         (P P' : PART) (beta : ELEM),
    2 <= length ks ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
      Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
      fuel size M IP o ->
    NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    pfc_path_fks V_eq_dec x u = Some ks ->
    pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
    LKP t = Some P -> nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j')) ->
    LKP t' = Some P' -> nth_error (Spec.pi_inst.pp_elems P') j' = Some beta ->
    Forall2 (pfc_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj En1_eq_dec
               Fk2_eq_dec P P' ks alpha) (GENS P') (Spec.pi_inst.pe_assign beta) ->
    pfc_want_ok P P' ks alpha beta.

(* The statement, for the data of this section, from pfc_want_long:
   ks = [] by pfs_want_nil, ks = [k] by pfs_want_one. *)
Lemma pfc_main_of_long (fk_var : V) t j (alpha : ELEM) (x : V)
    (u : Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj) ks t' :
  pfc_want_long ->
  Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec
    Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY
    fuel size M IP o ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  pfc_path_fks V_eq_dec x u = Some ks ->
  pfc_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t ks = Some t' ->
  exists (j' : nat) (beta : ELEM) (P P' : PART)
         (a : list (Spec.delta_inst.delta_row En1 * nat))
         (want : list (Spec.base_talg.talg_gen Empty_set Att2
                       * term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o x (t, j) u
      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row (t', j'))
    /\ Spec.pi_universal.pu_row En2_eq_dec o (t', j') = Some beta
    /\ Spec.pi_universal.pu_part En2_eq_dec o t = Some P
    /\ Spec.pi_universal.pu_part En2_eq_dec o t' = Some P'
    /\ pfc_pre_assign En1_eq_dec Fk2_eq_dec P P' ks alpha = Some a
    /\ Spec.pi_inst.pe_assign beta = a
    /\ pfc_pre_want Fk2_eq_dec Att2_eq_dec P P' ks alpha = Some want
    /\ (forall g v, In (g, v) want ->
          exists w,
            Spec.base_transform.tf_sk_img (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
              (Spec.pi_inst.pe_tf beta) g = Some w
            /\ Spec.pi_universal.pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec IP o w v).
Proof.
  intros Hlong Hset HS Hrow Hks Hend.
  apply (pfc_main_of_want fk_var t j alpha x u ks t' Hset HS Hrow Hks Hend).
  intros j' P P' beta HP Ha Hev HP' Hb HF.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & _ & _ & _ & _ & Hsch & _ & HdI & HdY & Hpi).
  destruct ks as [|k [|k2 ks]].
  - cbn [pfc_path_end] in Hend. injection Hend as <-.
    rewrite (pfc_eval_nil x u (t, j) Hks) in Hev. injection Hev as <-.
    rewrite HP in HP'. injection HP' as <-. rewrite Ha in Hb. injection Hb as <-.
    exact (Proofs.pi_fk_path_comp_short.pfs_want_nil V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t P alpha
             Hpi HdI HdY Hsch HP (nth_error_In _ _ Ha)).
  - destruct (pfc_path_end_snoc En2_eq_dec Fk2_eq_dec _ [] k t t' Hend)
      as (tm & Htm & Hk). cbn [pfc_path_end] in Htm. injection Htm as <-.
    destruct (pfc_step_exists java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
                En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j P alpha k t'
                Hpi HP Ha Hk) as (l & j1 & Hl & Hk1).
    rewrite (pfc_eval_one x u k (t, j) l (t', j1) Hks Hl Hk1) in Hev.
    injection Hev as <-.
    exact (Proofs.pi_fk_path_comp_short.pfs_want_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
             En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o t j P alpha l k t' j1 P' beta
             Hpi HdI HdY Hsch HP Ha Hl Hk1 HP' Hb Hend).
  - apply (Hlong fk_var x u (k :: k2 :: ks) t j alpha t' j' P P' beta);
      try assumption.
    cbn [length]. apply le_n_S, le_n_S, le_0_n.
Qed.

End Reduce.

(* The whole statement reduced to one named hypothesis: W for every
   path of length >= 2, in every setting. *)
Definition pfc_want_long_all : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    pfc_want_long V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
      M IP o.

Lemma pfc_main_of_long_all : pfc_want_long_all -> pi_fk_path_comp.
Proof.
  intros H. unfold pi_fk_path_comp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o t j alpha
    x u ks t' _ Hset HS Hrow Hks Hend.
  exact (pfc_main_of_long V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
           obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size
           M IP o fk_var t j alpha x u ks t'
           (H V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
              Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
           Hset HS Hrow Hks Hend).
Qed.

Print Assumptions pfc_main_of_long_all.
