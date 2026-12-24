(* All four proofs are Qed, Print Assumptions "Closed under
   the global context" for each: pi_nodup_tables_proof, pi_nodup_nulls_proof,
   pi_nodup_gens_proof, pi_nodup_index_proof.
   pi_nodup_index uses the proved pieces pi-values-sorted (listed values have
   their type as sort in the declared theory, no wf needed), pi-values-distinct,
   declare-monotone and pi-functor (part_inv2's shape, elem_null_facts,
   pf_choice_eq, the same argument as pi_functor's id_row). *)

(* Proofs for piece pi-nodup-unique-match. Statements:
   Spec/pi_nodup_unique_match.v. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.pi_repr Spec.delta_inst Spec.pi_inst
  Spec.base_transform Spec.pi_universal Spec.pi_nodup_unique_match.
From CqlCoq Require Proofs.pi_inst Proofs.pi_parts_by_prep Proofs.delta_ynames_distinct.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct Spec.base_sig
  Spec.declare_monotone Spec.pi_values_sorted Spec.pi_values_distinct.
From CqlCoq Require Proofs.pi_functor Proofs.pi_values_sorted Proofs.pi_values_distinct
  Proofs.declare_monotone.
Set Warnings "-register-all,-notation-for-abbreviation".

(* ------------------------------------------------------------------ *)
(* Part A: the table lookups.                                          *)
(* ------------------------------------------------------------------ *)

Lemma pnu_lookup_functional {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) :
  (forall k v v', In (k, v) l -> In (k, v') l -> v = v') ->
  forall k v, In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros Hf k v Hin; [destruct Hin|].
  cbn [key_lookup]. destruct (dec k k') as [E|N].
  - subst k'. f_equal. symmetry. apply (Hf k v v' Hin (or_introl eq_refl)).
  - destruct Hin as [Hin|Hin].
    + injection Hin as <- <-. contradiction.
    + apply IH; [|exact Hin]. intros k0 v0 v1 H0 H1.
      apply (Hf k0 v0 v1 (or_intror H0) (or_intror H1)).
Qed.

Lemma pnu_lookup_nodup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) :
  NoDup (map fst l) -> forall k v, In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' w] l IH]; intros Hn k v Hin; [destruct Hin|].
  cbn [map fst] in Hn. inversion Hn as [|? ? Hni Hnd]; subst.
  cbn [key_lookup]. destruct (dec k k') as [E|N].
  - subst k'. destruct Hin as [Hin|Hin].
    + injection Hin as <-. reflexivity.
    + exfalso. apply Hni. apply in_map_iff. exists (k, v). auto.
  - destruct Hin as [Hin|Hin].
    + injection Hin as <- <-. contradiction.
    + exact (IH Hnd k v Hin).
Qed.

Lemma pnu_number_ge {A : Type} (l : list A) (m i : nat) (x : A) :
  In (i, x) (pi_number m l) -> m <= i.
Proof.
  revert m. induction l as [|d l IH]; intros m Hx; [destruct Hx|].
  cbn [pi_number] in Hx. destruct Hx as [E|Hx].
  - injection E as <- _. apply Nat.le_refl.
  - specialize (IH _ Hx). lia.
Qed.

Lemma pnu_number_fun {A : Type} (l : list A) (n j : nat) (a b : A) :
  In (j, a) (pi_number n l) -> In (j, b) (pi_number n l) -> a = b.
Proof.
  revert n. induction l as [|c l IH]; intros n H1 H2; [destruct H1|].
  cbn [pi_number] in H1, H2.
  destruct H1 as [E1|H1]; destruct H2 as [E2|H2].
  - injection E1 as _ <-. injection E2 as _ <-. reflexivity.
  - injection E1 as <- <-. exfalso. pose proof (pnu_number_ge _ _ _ _ H2). lia.
  - injection E2 as <- <-. exfalso. pose proof (pnu_number_ge _ _ _ _ H1). lia.
  - exact (IH _ H1 H2).
Qed.

Section Tab.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Local Notation RUN := (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
Local Notation PART := (pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Notation ELEM := (pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Variables B C K : Type.
Variable G : PART -> nat -> ELEM -> B -> RUN C.
Variable L : PART -> list B.
Variable kB : B -> K.
Variable kC : C -> K.

Lemma pnu_table_inv (parts : list PART)
  (T : list ((En2 * nat) * list C)) :
  pi_bind (pi_map (fun P : PART =>
      pi_map (fun ja : nat * ELEM =>
        pi_bind (pi_map (G P (fst ja) (snd ja)) (L P))
                (fun fs => pi_ok ((pp_en P, fst ja), fs)))
        (pi_number 0 (pp_elems P))) parts)
    (fun ls => pi_ok (List.concat ls)) = pi_ok T ->
  (forall P, In P parts -> NoDup (map kB (L P))) ->
  (forall P j a b c, G P j a b = pi_ok c -> kC c = kB b) ->
  forall k l, In (k, l) T ->
    exists P j alpha, In P parts /\ In (j, alpha) (pi_number 0 (pp_elems P))
      /\ k = (pp_en P, j) /\ pi_map (G P j alpha) (L P) = pi_ok l
      /\ NoDup (map kC l).
Proof.
  intros H Hnd Hk k l Hin.
  destruct (pi_inst.pib_inv _ _ _ H) as (ls & Hls & Ht). cbv beta in Ht.
  injection Ht as <-.
  apply in_concat in Hin. destruct Hin as (l1 & Hl1 & Hin).
  destruct (pi_inst.pi_map_in _ _ _ Hls l1 Hl1) as (P & HP & Hl1').
  destruct (pi_inst.pi_map_in _ _ _ Hl1' (k, l) Hin) as (ja & Hja & Hb).
  destruct (pi_inst.pib_inv _ _ _ Hb) as (fs & Hfs & Hq). cbv beta in Hq.
  injection Hq as Ek El. subst l.
  exists P, (fst ja), (snd ja). repeat split; try assumption.
  - destruct ja. exact Hja.
  - symmetry. exact Ek.
  - rewrite (pi_inst.pi_map_key _ kC kB _ _ (fun a b h => Hk _ _ _ _ _ h) Hfs).
    apply Hnd. exact HP.
Qed.

Lemma pnu_table_lookup (parts : list PART)
  (T : list ((En2 * nat) * list C))
  (dec : forall x y : En2 * nat, {x = y} + {x <> y}) :
  (forall P P', In P parts -> In P' parts -> pp_en P = pp_en P' -> P = P') ->
  pi_bind (pi_map (fun P : PART =>
      pi_map (fun ja : nat * ELEM =>
        pi_bind (pi_map (G P (fst ja) (snd ja)) (L P))
                (fun fs => pi_ok ((pp_en P, fst ja), fs)))
        (pi_number 0 (pp_elems P))) parts)
    (fun ls => pi_ok (List.concat ls)) = pi_ok T ->
  (forall P, In P parts -> NoDup (map kB (L P))) ->
  (forall P j a b c, G P j a b = pi_ok c -> kC c = kB b) ->
  forall k l, In (k, l) T -> key_lookup dec k T = Some l.
Proof.
  intros Hpf H Hnd Hk. apply pnu_lookup_functional.
  intros k v v' H1 H2.
  destruct (pnu_table_inv parts T H Hnd Hk k v H1) as (P & j & a & HP & Hja & -> & Hm & _).
  destruct (pnu_table_inv parts T H Hnd Hk _ v' H2) as (P' & j' & a' & HP' & Hja' & Ek & Hm' & _).
  injection Ek as E1 E2. subst j'.
  assert (P' = P) by exact (Hpf _ _ HP' HP (eq_sym E1)).
  subst P'. assert (a' = a) by (exact (pnu_number_fun _ _ _ _ _ Hja' Hja)).
  subst a'. rewrite Hm in Hm'. injection Hm' as <-. reflexivity.
Qed.
End Tab.

Lemma pnu_fks_from_nodup {V Ty En Sym Fk Att Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (sc : schema V Ty En Sym Fk Att Obj) (en : En) :
  NoDup (map fst (fks_from En_eq_dec Fk_eq_dec sc en)).
Proof.
  unfold fks_from. rewrite map_map.
  exact (Proofs.pi_inst.nodup_filter_fst _ _
    (Proofs.delta_ynames_distinct.dyd_first_keys_nodup Fk_eq_dec _)).
Qed.

(* What a finished run says about the tables. *)
Lemma pnu_tables_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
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
  dI dY fuel size M IP o :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
  exists dp,
    pi_fk_table V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec dp M (po_parts o) = pi_ok (po_fks o)
    /\ pi_att_table V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En2_eq_dec
      Fk2_eq_dec Att2_eq_dec M (po_parts o) = pi_ok (po_atts o).
Proof.
  unfold Spec.pi_inst.pi_inst.
  destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HSat; [|cbn; intro H; discriminate H].
  cbn zeta. intro H. unfold Spec.pi_inst.pi_of_tables in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & Hfks & H5). cbv beta zeta in H5.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & Hatts & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [po_parts po_fks po_atts].
  eexists. split; eassumption.
Qed.

Lemma pnu_fk_one_key {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec dp parts P j alpha
  (p : Fk2 * En2) (c : Fk2 * (En2 * nat)) :
  pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec dp parts P j alpha p = pi_ok c -> fst c = fst p.
Proof.
  unfold pi_fk_one. cbv zeta.
  destruct (key_lookup En2_eq_dec (snd p) _) as [P'|]; [|intro H; discriminate H].
  intro H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (a & _ & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (want & _ & H2). cbv beta in H2.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (o & _ & H3). cbv beta in H3.
  destruct o as [j'|]; [|discriminate H3].
  injection H3 as <-. reflexivity.
Qed.

Lemma pnu_att_one_key {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
  Fk2_eq_dec Att2_eq_dec P j alpha
  (p : Att2 * Ty) (c : Att2 * term V Ty Sym Fk1 Att1 Gen Sk Obj) :
  pi_att_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Fk2_eq_dec Att2_eq_dec P j alpha p
    = pi_ok c -> fst c = fst p.
Proof.
  unfold pi_att_one. cbv zeta.
  destruct (sat_gen _ _ _ _) as [xg|]; [|intro H; discriminate H].
  destruct (tf_sk_img _ _ _) as [v|]; [|intro H; discriminate H].
  intro H. injection H as <-. reflexivity.
Qed.

Theorem pi_nodup_tables_proof : Spec.pi_nodup_unique_match.pi_nodup_tables.
Proof.
  unfold Spec.pi_nodup_unique_match.pi_nodup_tables.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o H.
  destruct (Proofs.pi_parts_by_prep.pi_parts_by_prep_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o H) as [_ Hpf].
  destruct (pnu_tables_inv java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o H) as (dp & Hfk & Hat).
  unfold pi_fk_table in Hfk. unfold pi_att_table in Hat.
  assert (Hfkn : forall P, In P (po_parts o) ->
    NoDup (map fst (fks_from En2_eq_dec Fk2_eq_dec (map_dst M) (pp_en P))))
    by (intros; apply pnu_fks_from_nodup).
  assert (Hatn : forall P, In P (po_parts o) ->
    NoDup (map fst (atts_from En2_eq_dec Att2_eq_dec (map_dst M) (pp_en P))))
    by (intros; apply Proofs.delta_ynames_distinct.dyd_atts_from_nodup).
  set (Gf := fun (P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (j : nat)
                 (a : pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj) (p : Fk2 * En2) =>
    pi_fk_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec dp (po_parts o) P j a p).
  set (Lf := fun P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj =>
    fks_from En2_eq_dec Fk2_eq_dec (map_dst M) (pp_en P)).
  set (Ga := fun (P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (j : nat)
                 (a : pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj) (p : Att2 * Ty) =>
    pi_att_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Fk2_eq_dec Att2_eq_dec P j a p).
  set (La := fun P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj =>
    atts_from En2_eq_dec Att2_eq_dec (map_dst M) (pp_en P)).
  assert (Kf : forall P j a b c, Gf P j a b = pi_ok c -> fst c = fst b)
    by (intros P j a b c Hc; exact (pnu_fk_one_key _ _ _ _ _ _ _ _ _ _ _ Hc)).
  assert (Ka : forall P j a b c, Ga P j a b = pi_ok c -> fst c = fst b)
    by (intros P j a b c Hc; exact (pnu_att_one_key _ _ _ _ _ _ _ Hc)).
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - intros P HP. apply pnu_lookup_functional.
    intros k v v' H1 H2.
    apply in_map_iff in H1. destruct H1 as (q & Eq & Hq).
    apply in_map_iff in H2. destruct H2 as (q' & Eq' & Hq').
    injection Eq as E1 E2. injection Eq' as E1' E2'. subst v v'.
    apply (Hpf _ _ Hq Hq'). congruence.
    apply in_map_iff. exists P. split; [reflexivity|].
    exact HP. 
  - intros k l Hin.
    exact (@pnu_table_lookup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (Fk2 * En2) (Fk2 * (En2 * nat)) Fk2 Gf Lf fst fst (po_parts o) (po_fks o)
      (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) Hpf Hfk Hfkn Kf k l Hin).
  - intros k l fk r Hin Hr.
    destruct (@pnu_table_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (Fk2 * En2) (Fk2 * (En2 * nat)) Fk2 Gf Lf fst fst (po_parts o) (po_fks o)
      Hfk Hfkn Kf k l Hin) as (P & j & a & _ & _ & _ & _ & Hnd).
    exact (pnu_lookup_nodup _ _ Hnd fk r Hr).
  - intros k l Hin.
    exact (@pnu_table_lookup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (Att2 * Ty) (Att2 * term V Ty Sym Fk1 Att1 Gen Sk Obj) Att2 Ga La fst fst
      (po_parts o) (po_atts o)
      (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) Hpf Hat Hatn Ka k l Hin).
  - intros k l att w Hin Hr.
    destruct (@pnu_table_inv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      (Att2 * Ty) (Att2 * term V Ty Sym Fk1 Att1 Gen Sk Obj) Att2 Ga La fst fst
      (po_parts o) (po_atts o) Hat Hatn Ka k l Hin) as (P & j & a & _ & _ & _ & _ & Hnd).
    exact (pnu_lookup_nodup _ _ Hnd att w Hr).
Qed.

(* ------------------------------------------------------------------ *)
(* Part B: distinct names, each side on its own hypothesis.            *)
(* ------------------------------------------------------------------ *)
Import Proofs.delta_ynames_distinct.

Lemma pnu_prep_names : forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : En2)
         (YT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
         (DO : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj)
         (pl : list (Spec.base_talg.talg_gen Empty_set Att2
                     * option (Spec.base_term.term V Ty Sym Fk1 Att1
                                 (Spec.delta_inst.delta_row En1)
                                 (Spec.base_talg.talg_gen Empty_set Att2) Obj))),
    Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
    = Spec.pi_inst.pi_ok (YT, (DO, pl)) ->
    (List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
      List.NoDup (map fst (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DO))))
    /\ (List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
      List.NoDup (map fst (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DO)))
      /\ List.NoDup (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl)).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Obj_eq_dec dY fuel size M t YT DO pl H.
  unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  destruct (repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
              (map_dst M) tt t) as [YT0|w] eqn:HR; [|discriminate H].
  destruct (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec (map_dst M)
              (inst_collage (repr_pres (map_dst M) tt t)) YT0) as [YA|w] eqn:HA;
    [|discriminate H].
  destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
              M YT0 YA) as [DO0|w] eqn:HD; [|discriminate H].
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & Hpl & Hf).
  cbv beta in Hf. injection Hf as E1 E2 E3. subst YT0 DO0 pl0.
  assert (ND : NoDup (map fst (sat_rows YT))).
  { exact (Proofs.delta_ynames_distinct.dyd_repr_nodup En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec dY fuel
             (map_dst M) tt t YT HR). }
  (* the labelled nulls *)
  assert (Hsks : inst_sks (dlo_pres DO) = talg_sks YA).
  { unfold Spec.delta_inst.delta_inst, dl_bind in HD.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w]; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w]; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection HD as <-. reflexivity. }
  assert (Hgens : exists rows,
            delta_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
              En1_eq_dec En2_eq_dec M YT = dl_ok rows
            /\ inst_gens (dlo_pres DO) = rows).
  { unfold Spec.delta_inst.delta_inst, dl_bind in HD.
    destruct (delta_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ M YT) as [rows|w] eqn:HR2; [|discriminate].
    destruct (dl_map _ rows) as [data|w]; [|discriminate].
    destruct (dl_map _ (talg_eqs YA)) as [e1|w]; [|discriminate].
    destruct (dl_map _ (talg_sks YA)) as [e2|w]; [|discriminate].
    injection HD as <-. exists rows. split; reflexivity. }
  assert (Hnames : NoDup (sch_ens (map_dst M)) -> NoDup (map fst (inst_sks (dlo_pres DO)))).
  { intro HT.
    rewrite Hsks.
    unfold talg_of in HA.
    destruct (talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec YT (col_eqs (inst_collage (repr_pres (map_dst M) tt t)))) as [e1|w]; [|discriminate].
    destruct (talg_sch_eqs V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec YT (sch_eqs (map_dst M))) as [e2|w]; [|discriminate].
    injection HA as <-. cbn [talg_sks].
    exact (Proofs.delta_ynames_distinct.dyd_talg_gens_nodup En2_eq_dec Att2_eq_dec empty_set_eq_dec _ _ _ HT ND). } 
  refine (conj _ _).
  - intro HS. destruct Hgens as (rows & Hr & Hg). rewrite Hg.
    exact (Proofs.delta_ynames_distinct.dyd_delta_rows_nodup V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
             En1_eq_dec En2_eq_dec M YT rows ND HS Hr).
  - intro HT. refine (conj (Hnames HT) _).
    unfold Spec.pi_inst.pi_free.
    apply Proofs.pi_inst.nodup_filter_fst.
    assert (Hk : map fst pl = map fst (inst_sks (dlo_pres DO))).
    { unfold Spec.pi_inst.pi_plan in Hpl.
      refine (Proofs.pi_inst.pi_map_key _ fst fst _ _ _ Hpl).
      intros a b Hab. cbv beta in Hab.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hab) as (r & _ & Hr). cbv beta in Hr.
      injection Hr as <-. reflexivity. }
    rewrite Hk. exact (Hnames HT).
Qed.


Lemma pnu_part_names : forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    In P (Spec.pi_inst.po_parts o) ->
    (List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
      List.NoDup (map fst (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres (pp_delta P)))))
    /\ (List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
      List.NoDup (map fst (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres (pp_delta P))))
      /\ List.NoDup (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj (pp_plan P))).
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    H HP.
  unfold Spec.pi_inst.pi_inst in H.
  destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HSat; [|cbn in H; discriminate H].
  cbn zeta in H. unfold Spec.pi_inst.pi_of_tables in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
  injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts] in HP.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
  destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t & _ & Hpr).
  cbv beta in Hpr.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hpr) as (pr & Hprep & Hpr2). cbv beta in Hpr2.
  injection Hpr2 as <-.
  destruct pr as (YT & DO & pl). cbn [fst snd] in Hpo.
  unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & _ & Hn). cbv beta zeta in Hn.
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hn) as (es & _ & He). cbv beta zeta in He.
  injection He as <-. cbn [Spec.pi_inst.pp_delta Spec.pi_inst.pp_plan].
  exact (pnu_prep_names V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
           Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t YT DO pl
           Hprep).
Qed.

Lemma pnu_choices_keys {V Ty Sym En1 Fk1 Att1 Gen Sk Obj : Type}
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}) IT gs a :
  In a (pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) ->
  map fst a = map fst gs.
Proof.
  revert a. induction gs as [|[r en] gs IH]; intros a Ha; cbn [pi_choices] in Ha.
  - destruct Ha as [<-|[]]. reflexivity.
  - apply in_flat_map in Ha. destruct Ha as (i & _ & Ha).
    apply in_map_iff in Ha. destruct Ha as (l & <- & Hl).
    cbn [map fst]. f_equal. exact (IH l Hl).
Qed.

Theorem pi_nodup_nulls_proof : Spec.pi_nodup_unique_match.pi_nodup_nulls.
Proof.
  unfold Spec.pi_nodup_unique_match.pi_nodup_nulls.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    H HT HP.
  exact (proj2 (pnu_part_names V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    o P H HP) HT).
Qed.

Theorem pi_nodup_gens_proof : Spec.pi_nodup_unique_match.pi_nodup_gens.
Proof.
  unfold Spec.pi_nodup_unique_match.pi_nodup_gens.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    H HS HP.
  pose proof (proj1 (pnu_part_names V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY
    fuel size M IP o P H HP) HS) as Hnd.
  split; [exact Hnd|].
  intros a r i Ha Hri.
  apply Proofs.pi_inst.part_inv in H. destruct H as (IT & HS0 & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & vs & ncs & YA & HD & HPd & HPe & _ & HE).
  destruct (Proofs.pi_inst.elems_inv HE a Ha) as (a' & ch & T & Hin & _ & _ & Ea).
  apply in_flat_map in Hin. destruct Hin as (a0 & Ha0 & Hin).
  apply in_map_iff in Hin. destruct Hin as (ch0 & Eq & _). injection Eq as <- <-.
  rewrite Ea in Hri |- *. cbn [pe_assign] in Hri |- *.
  assert (Hn : NoDup (map fst a0)).
  { rewrite (pnu_choices_keys _ _ _ _ Ha0). rewrite HPd in Hnd. exact Hnd. }
  exact (pnu_lookup_nodup _ _ Hn r i Hri).
Qed.

(* ---------------------------------------------------------------- *)
(* pi_index: the row it returns passes both tests, and no earlier     *)
(* row does. Decider-independent helpers for pi_nodup_index.          *)
(* ---------------------------------------------------------------- *)

Section Index.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

Lemma pnu_assign_eqb_eq (a b : list (Spec.delta_inst.delta_row En1 * nat)) :
  Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a b = true -> a = b.
Proof.
  revert b. induction a as [|[r i] a IH]; intros [|[s j] b] H; cbn in H;
    try discriminate; [reflexivity|].
  destruct (Spec.pi_inst.pi_row_eq_dec En1_eq_dec r s) as [->|]; [|discriminate].
  destruct (Nat.eq_dec i j) as [->|]; [|discriminate].
  f_equal. exact (IH b H).
Qed.

Lemma pnu_index_at : forall t fk dp a want es k n,
  Spec.pi_inst.pi_index V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    En1_eq_dec Att2_eq_dec t fk dp a want es k = Spec.pi_inst.pi_ok (Some n) ->
  k <= n /\ exists e, nth_error es (n - k) = Some e /\
    Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a (Spec.pi_inst.pe_assign e) = true /\
    Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Att2_eq_dec t fk dp e want = Spec.pi_inst.pi_ok true.
Proof.
  intros t fk dp a want es. induction es as [|e es IH]; intros k n H; cbn in H.
  - discriminate.
  - destruct (Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a (Spec.pi_inst.pe_assign e)) eqn:Ea.
    + destruct (Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                  Att2_eq_dec t fk dp e want) as [[|]|w] eqn:En; cbn in H.
      * injection H as <-. split; [lia|]. exists e. rewrite Nat.sub_diag. auto.
      * destruct (IH (S k) n H) as (Hk & e' & He' & H1 & H2). split; [lia|].
        exists e'. replace (n - k) with (S (n - S k)) by lia. cbn. auto.
      * discriminate.
    + destruct (IH (S k) n H) as (Hk & e' & He' & H1 & H2). split; [lia|].
      exists e'. replace (n - k) with (S (n - S k)) by lia. cbn. auto.
Qed.

Lemma pnu_index_first : forall t fk dp a want es k n m e,
  Spec.pi_inst.pi_index V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    En1_eq_dec Att2_eq_dec t fk dp a want es k = Spec.pi_inst.pi_ok (Some n) ->
  nth_error es m = Some e ->
  Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a (Spec.pi_inst.pe_assign e) = true ->
  Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Att2_eq_dec t fk dp e want = Spec.pi_inst.pi_ok true ->
  n <= k + m.
Proof.
  intros t fk dp a want es. induction es as [|e0 es IH]; intros k n m e H Hm Ha Hn.
  - destruct m; discriminate.
  - cbn in H. destruct m as [|m].
    + cbn in Hm. injection Hm as ->. rewrite Ha, Hn in H. cbn in H.
      injection H as <-. lia.
    + cbn in Hm.
      destruct (Spec.pi_inst.pi_assign_eqb En1 En1_eq_dec a (Spec.pi_inst.pe_assign e0)).
      * destruct (Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                    Att2_eq_dec t fk dp e0 want) as [[|]|w]; cbn in H.
        -- injection H as <-. lia.
        -- specialize (IH (S k) n m e H Hm Ha Hn). lia.
        -- discriminate.
      * specialize (IH (S k) n m e H Hm Ha Hn). lia.
Qed.

End Index.

(* Two rows of a part at different positions with the same assignment
   choose different listed values for the free nulls. *)
Lemma pnu_rows_nulls_differ {A B C : Type} (f : C -> A) (h : C -> B)
    (l : list C) (m n : nat) (x y : C) :
  NoDup (map (fun c => (f c, h c)) l) ->
  nth_error l m = Some x -> nth_error l n = Some y ->
  f x = f y -> m <> n -> h x <> h y.
Proof.
  intros Hnd Hm Hn Hf Hmn Hh. apply Hmn.
  apply (proj1 (NoDup_nth_error _) Hnd).
  - rewrite length_map. apply nth_error_Some. rewrite Hm. discriminate.
  - rewrite !nth_error_map, Hm, Hn. cbn. rewrite Hf, Hh. reflexivity.
Qed.


(* ---------------------------------------------------------------- *)
(* pi_nodup_index.                                                    *)
(* ---------------------------------------------------------------- *)

(* A row passing pi_nulls_agree gives every wanted null an image the
   decider answers d_equal to the wanted value. *)
Lemma pnu_agree_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}) t fk dp e want g v :
  Spec.pi_inst.pi_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Att2_eq_dec t fk dp e want = pi_ok true ->
  In (g, v) want ->
  exists w, tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf e) g = Some w
    /\ ask dp [] w v = d_equal.
Proof.
  induction want as [|[g0 v0] want IH]; intros H Hin; [destruct Hin|].
  cbn [Spec.pi_inst.pi_nulls_agree] in H.
  destruct (tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) (pe_tf e) g0) as [w0|] eqn:Ei;
    [|discriminate H].
  destruct (ask dp [] w0 v0) eqn:Ea; try discriminate H.
  destruct Hin as [E|Hin].
  - injection E as <- <-. exists w0. split; assumption.
  - exact (IH H Hin).
Qed.

Section PartInv.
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

  (* Proofs.pi_functor.part_inv2, also giving the part's Delta output. *)
  Lemma pnu_part_inv3 dI dY fuel size M IP o :
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    exists IT,
      saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP = run_ok IT /\
      forall P, In P (po_parts o) ->
        exists YT DO ncs,
          pp_delta P = DO
        /\ pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
             V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
             Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M (pp_en P)
           = pi_ok (YT, (DO, pp_plan P))
        /\ Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj Cls Ty_eq_dec Att2_eq_dec (pp_en P) (Spec.delta_inst.dlo_pres DO)
             (match po_values o with Some vs => vs | None => [] end)
             (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj (pp_plan P)) = pi_ok ncs
        /\ Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
             Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
             (pp_en P) (dI fuel (pi_dec_collage IP (po_declared o)))
             (Spec.delta_inst.dlo_pres DO) IP IT (pp_plan P)
             (flat_map (fun a => map (fun ch => (a, ch)) ncs)
                (pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT
                   (inst_gens (Spec.delta_inst.dlo_pres DO))))
           = pi_ok (pp_elems P).
  Proof.
    unfold pi_inst.
    destruct (saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
      as [IT|w] eqn:HS.
    - cbn zeta. intro H. exists IT. split; [reflexivity|].
      unfold pi_of_tables in H.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
      injection H6 as Ho. subst o. cbn [po_parts po_declared po_values].
      intros P HP.
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
      destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
      injection Hpr2 as <-.
      destruct pr as [YT [DO pl]].
      unfold pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
      destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
      destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
      injection H8 as <-.
      cbn [pp_en pp_plan pp_elems pp_delta].
      exists YT, DO, ncs. split; [reflexivity|]. split; [exact Hpr|].
      split; [exact Hncs|exact Hes].
    - cbn. intro H. discriminate H.
  Qed.
End PartInv.

Theorem pi_nodup_index_proof : Spec.pi_nodup_unique_match.pi_nodup_index.
Proof.
  unfold Spec.pi_nodup_unique_match.pi_nodup_index.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    t fk a want n m e H HT HdR HP Hw Hty.
  cbv zeta. intros Hidx Hm Ha Hna.
  destruct (pnu_index_at V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec
    Att2_eq_dec _ _ _ _ _ _ 0 n Hidx) as (_ & e' & He' & Ha' & Hna').
  rewrite Nat.sub_0_r in He'.
  apply pnu_assign_eqb_eq in Ha. apply pnu_assign_eqb_eq in Ha'.
  pose proof (Proofs.pi_inst.pi_rows_distinct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H HP) as Hrd.
  apply (Proofs.pi_functor.pf_nodup_nth _ _ _ _ _ _ Hrd Hm He'). cbv beta.
  rewrite <- Ha, <- Ha'. f_equal.
  (* both rows choose the same positions of the listed values *)
  destruct (proj2 (pnu_part_names V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY
    fuel size M IP o P H HP) HT) as [NDs NDf].
  pose proof H as G. eapply pnu_part_inv3 in G. destruct G as (IT & _ & G).
  destruct (G P HP) as (YT & DO & ncs & EDO & Hpr & Hnc & HE). clear G.
  rewrite EDO in NDs, Hty.
  pose proof (Proofs.pi_functor.prep_plan_keys
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpr) as Hpk.
  destruct (Proofs.pi_functor.elem_null_facts
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
    Hnc HE Hpk NDs NDf (nth_error_In _ _ Hm)) as (che & Ne & Fe).
  destruct (Proofs.pi_functor.elem_null_facts
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e'
    Hnc HE Hpk NDs NDf (nth_error_In _ _ He')) as (cha & Na & Fa).
  rewrite Ne, Na.
  pose proof Proofs.declare_monotone.declare_monotone_sort_proof as DMS.
  unfold Spec.declare_monotone.declare_monotone_sort in DMS.
  assert (Esig : Spec.base_collage.col_sig (pi_dec_collage IP (po_declared o))
                 = Spec.base_collage.col_sig (inst_collage IP))
    by (unfold pi_dec_collage; destruct (po_declared o); reflexivity).
  refine (Proofs.pi_functor.pf_choice_eq (pi_ygen_eq_dec Att2_eq_dec) Ty_eq_dec _ _
    (fun x y => exists B,
       (forall p, In p B -> Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts
             (Spec.base_collage.col_sig (pi_dec_collage IP (po_declared o)))) p = true)
       /\ Spec.base_decide_sound.question_ok V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
            (Spec.base_saturate_correct.col_theory
               (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] x y
       /\ Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
            (Spec.base_saturate_correct.col_theory
               (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] x y)
    (fun x y => ask (dI fuel (pi_dec_collage IP (po_declared o))) [] x y = d_not_equal)
    _ _ _ _ _ _ _ _ _ Fe Fa).
  - (* later listed values are answered not equal to earlier ones *)
    intros ty L Hk.
    revert Hk. destruct (po_values o) as [vs0|] eqn:Ev; intro Hk; cbv iota in Hk.
    + exact (Proofs.pi_values_distinct.pi_values_distinct_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        H Ev (Proofs.pi_functor.pf_kl_in _ _ _ _ Hk)).
    + discriminate Hk.
  - intros x y (B & HB & Hq & Hpv) Hne.
    destruct (dI fuel (pi_dec_collage IP (po_declared o))) as [q|why] eqn:Eb;
      cbn [ask] in Hne; [|discriminate Hne].
    exact (proj2 (HdR fuel _ q B Eb HB [] x y Hq) Hne Hpv).
  - intros x y (B & HB & (Hc & s & S1 & S2) & Hpv) Hne.
    destruct (dI fuel (pi_dec_collage IP (po_declared o))) as [q|why] eqn:Eb;
      cbn [ask] in Hne; [|discriminate Hne].
    refine (proj2 (HdR fuel _ q B Eb HB [] y x (conj Hc (ex_intro _ s (conj S2 S1)))) Hne _).
    apply Spec.base_decide_sound.pv_symm. exact Hpv.
  - (* two images a decider says equal one wanted value *)
    intros g wa we Hg Ia Ie.
    destruct (Proofs.pi_functor.pf_forall2_in_l _ _ _ Fe g Hg)
      as (c1 & _ & _ & (ty & L & K1 & K2 & N1) & I1).
    destruct (Proofs.pi_functor.pf_forall2_in_l _ _ _ Fa g Hg)
      as (c2 & _ & _ & (ty2 & L2 & K12 & K22 & N2) & I2).
    rewrite K1 in K12. injection K12 as <-. rewrite K2 in K22. injection K22 as <-.
    rewrite Ia in I1. injection I1 as E1. rewrite <- E1 in N1.
    rewrite Ie in I2. injection I2 as E2. rewrite <- E2 in N2.
    revert K2. destruct (po_values o) as [vs0|] eqn:Ev; intro K2; cbv iota in K2;
      [|discriminate K2].
    rewrite <- Hw in Hg. apply in_map_iff in Hg. destruct Hg as ([g0 v] & Eg & Hgv).
    cbn [fst] in Eg. subst g0.
    destruct (pnu_agree_img _ _ _ _ _ _ _ _ Hna Hgv) as (wa' & Ia' & Qa).
    rewrite Ia in Ia'. injection Ia' as <-.
    destruct (pnu_agree_img _ _ _ _ _ _ _ _ Hna' Hgv) as (we' & Ie' & Qe).
    rewrite Ie in Ie'. injection Ie' as <-.
    pose proof (Hty g v ty Hgv K1) as Sv.
    unfold Spec.pi_universal.pu_sortI, Spec.pi_universal.pu_sort_with,
      Spec.pi_universal.pu_th_with in Sv.
    rewrite <- (Proofs.declare_monotone.declare_monotone_compose_proof
      _ _ _ _ _ _ _ _ _ IP (po_declared o)) in Sv.
    set (B := Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (inst_collage IP))) [v]) in Sv.
    assert (HB : forall p, In p B -> Spec.pi_universal.pu_obj_accepted java_tys obj_test
        Ty_eq_dec (Spec.base_sig.sig_sorts
          (Spec.base_collage.col_sig (pi_dec_collage IP (po_declared o)))) p = true).
    { intros p Hp. unfold B, Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. rewrite Esig. exact (proj2 Hp). }
    assert (Slift : forall u, In u L ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
        (Spec.base_saturate_correct.col_theory
           (pi_declare (pi_dec_collage IP (po_declared o)) B)) [] u = Some (inl ty)).
    { intros u Hu. eapply DMS; [apply incl_nil_l|].
      rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
      exact (Proofs.pi_values_sorted.pi_values_sorted_proof
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        HdR H Ev K2 Hu). }
    pose proof (Slift _ (nth_error_In _ _ N1)) as Sa.
    pose proof (Slift _ (nth_error_In _ _ N2)) as Se.
    assert (Hc : Spec.base_decide_sound.ctx_declared
      (Spec.base_saturate_correct.col_theory
         (pi_declare (pi_dec_collage IP (po_declared o)) B)) []).
    { intros x s0 []. }
    exists B. split; [exact HB|]. split.
    { split; [exact Hc|]. exists (inl ty). split; assumption. }
    destruct (dI fuel (pi_dec_collage IP (po_declared o))) as [q|why] eqn:Eb;
      cbn [ask] in Qa, Qe; [|discriminate Qa].
    pose proof (HdR fuel _ q B Eb HB) as AR.
    pose proof (proj1 (AR [] _ v (conj Hc (ex_intro _ (inl ty) (conj Sa Sv)))) Qa) as Pa.
    pose proof (proj1 (AR [] _ v (conj Hc (ex_intro _ (inl ty) (conj Se Sv)))) Qe) as Pe.
    eapply Spec.base_decide_sound.pv_trans; [exact Pa|].
    apply Spec.base_decide_sound.pv_symm. exact Pe.
Qed.

