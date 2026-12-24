(* Proofs for piece sigma-pointwise (statements in Spec/sigma_pointwise.v).
   Part 1: counting. sigma_pointwise_sizes follows from
   sigma_pointwise_rows (the rows of Sigma are in bijection with the
   disjoint union over the fibre), because row ids are not repeated in
   the source tables (sat_presents) nor in the Sigma tables (saturation,
   sat_x of Proofs/base_saturate_correct.v).
   Part 2: main_of_gaps proves
   sigma_pointwise_rows from four stated gaps (pw_gap_trans_sort,
   pw_gap_trans_prov, pw_gap_reflect, pw_gap_onto) plus
   sigma_sat_presents_proof. The gaps are not proved here.
   Part 3: the four gaps are proved as rows
   sigma-pw-trans-sort, sigma-pw-trans-prov, sigma-pw-reflect,
   sigma-pw-onto, so sigma_pointwise_rows_proof and
   sigma_pointwise_sizes_proof are closed. sigma_pointwise_fks_proof is
   pwf_fks of Proofs/sigma_pointwise_fks.v. sigma_pointwise_types is
   NOT proved: Proofs/sigma_pointwise_types.v reduces it to five named
   gaps (pw_ty_gap_land, pw_ty_gap_pres, pw_ty_gap_reflect,
   pw_ty_gap_onto, pw_ty_gap_att) by sigma_pointwise_types_of_gaps. *)

From Stdlib Require Import List Lia PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_free Spec.base_schema Spec.base_mapping
  Spec.base_instance
  Spec.base_collage Spec.base_translate Spec.base_saturate
  Spec.base_saturate_correct Spec.base_decide_sound Spec.base_mapping_eqs
  Spec.base_schema_check Spec.base_mapping_check Spec.base_instance_check
  Spec.base_diverge_guard Spec.sigma_tables Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_saturate_correct Proofs.sigma_tables.
From CqlCoq Require Import Spec.sigma_sat_presents Proofs.sigma_sat_presents.
From CqlCoq Require Proofs.sigma_pw_trans_sort Proofs.sigma_pw_trans_prov
  Proofs.sigma_pw_reflect Proofs.sigma_pw_onto.
From CqlCoq Require Proofs.sigma_pointwise_fks Proofs.sigma_pointwise_types.
From CqlCoq Require Proofs.sigma_pointwise_types_lpa Proofs.sigma_pointwise_types_pa
  Proofs.sigma_pointwise_types_pres Proofs.sigma_pointwise_types_onto
  Proofs.sigma_pointwise_types_refl4 Proofs.sigma_pointwise_types_refl5
  Proofs.sigma_pointwise_types_refl6 Proofs.sigma_pointwise_types_refl7
  Proofs.sigma_pointwise_types_refl8 Proofs.sigma_pointwise_types_refl9.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

(* ------------------------------------------------------------------ *)
(* Generic counting over a disjoint union.                             *)
(* ------------------------------------------------------------------ *)

Lemma pw_nodup_app {A : Type} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> In x l2 -> False) ->
  NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros N1 N2 D; simpl; [exact N2|].
  inversion N1 as [|? ? Na N1']; subst.
  constructor.
  - intro H. apply in_app_or in H. destruct H as [H|H].
    + exact (Na H).
    + exact (D a (or_introl eq_refl) H).
  - apply IH; [exact N1'|exact N2|]. intros x H1 H2. exact (D x (or_intror H1) H2).
Qed.

Lemma pw_flat_map_length {B : Type} (en : B -> list nat) (fib : list B) :
  length (flat_map en fib) = list_sum (map (fun s => length (en s)) fib).
Proof.
  induction fib as [|a fib IH]; simpl; [reflexivity|].
  rewrite length_app, IH. reflexivity.
Qed.

Lemma pw_flat_map_nodup {B : Type} (en : B -> list nat) (fib : list B) :
  NoDup fib -> (forall s, In s fib -> NoDup (en s)) ->
  (forall s s' x, In s fib -> In s' fib -> In x (en s) -> In x (en s') -> s = s') ->
  NoDup (flat_map en fib).
Proof.
  induction fib as [|a fib IH]; intros Nf Ne D; simpl; [constructor|].
  inversion Nf as [|? ? Na Nf']; subst.
  apply pw_nodup_app.
  - apply Ne. left. reflexivity.
  - apply IH; [exact Nf'| |].
    + intros s Hs. apply Ne. right. exact Hs.
    + intros s s' x Hs Hs' H1 H2. exact (D s s' x (or_intror Hs) (or_intror Hs') H1 H2).
  - intros x H1 H2. apply in_flat_map in H2. destruct H2 as (s' & Hs' & H2).
    pose proof (D a s' x (or_introl eq_refl) (or_intror Hs') H1 H2) as E.
    subst s'. exact (Na Hs').
Qed.

Lemma pw_count_bij {B : Type} (fib : list B) (en : B -> list nat)
    (tgt : list nat) (row : nat -> option nat) :
  NoDup fib ->
  (forall s, In s fib -> NoDup (en s)) ->
  (forall s s' x, In s fib -> In s' fib -> In x (en s) -> In x (en s') -> s = s') ->
  NoDup tgt ->
  (forall s x, In s fib -> In x (en s) -> exists y, row x = Some y /\ In y tgt) ->
  (forall s s' x x' y, In s fib -> In x (en s) -> In s' fib -> In x' (en s') ->
     row x = Some y -> row x' = Some y -> s = s' /\ x = x') ->
  (forall y, In y tgt -> exists s x, In s fib /\ In x (en s) /\ row x = Some y) ->
  length tgt = list_sum (map (fun s => length (en s)) fib).
Proof.
  intros Nf Ne D Nt Into Inj Onto.
  rewrite <- pw_flat_map_length.
  set (L := flat_map en fib).
  set (f := fun x => match row x with Some y => y | None => 0 end).
  assert (NL : NoDup L) by (apply pw_flat_map_nodup; assumption).
  assert (NM : NoDup (map f L)).
  { apply NoDup_map_NoDup_ForallPairs; [|exact NL].
    intros a b Ha Hb E.
    apply in_flat_map in Ha. destruct Ha as (s & Hs & Ha).
    apply in_flat_map in Hb. destruct Hb as (s' & Hs' & Hb).
    destruct (Into s a Hs Ha) as (ya & Ra & _).
    destruct (Into s' b Hs' Hb) as (yb & Rb & _).
    unfold f in E. rewrite Ra, Rb in E. subst yb.
    exact (proj2 (Inj s s' a b ya Hs Ha Hs' Hb Ra Rb)). }
  assert (I1 : incl (map f L) tgt).
  { intros y Hy. apply in_map_iff in Hy. destruct Hy as (x & <- & Hx).
    apply in_flat_map in Hx. destruct Hx as (s & Hs & Hx).
    destruct (Into s x Hs Hx) as (y & R & Hy). unfold f. rewrite R. exact Hy. }
  assert (I2 : incl tgt (map f L)).
  { intros y Hy. destruct (Onto y Hy) as (s & x & Hs & Hx & R).
    apply in_map_iff. exists x. split.
    - unfold f. rewrite R. reflexivity.
    - apply in_flat_map. exists s. split; assumption. }
  pose proof (NoDup_incl_length NM I1) as Le1.
  pose proof (NoDup_incl_length Nt I2) as Le2.
  rewrite length_map in Le1, Le2. lia.
Qed.


(* ------------------------------------------------------------------ *)
(* Rows of an entity in saturation tables.                             *)
(* ------------------------------------------------------------------ *)

Section RowsOf.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Local Abbreviation TB := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma pw_sat_en_in (T : TB) (en : En) (x : nat) :
    In x (sat_en En_eq_dec T en) <-> exists r, In (x, (en, r)) (sat_rows T).
  Proof.
    unfold sat_en, rows_of. rewrite map_map. simpl. split.
    - intro H. apply in_map_iff in H. destruct H as ([x' [e r]] & E & H).
      simpl in E. subst x'. apply filter_In in H. destruct H as [H P].
      simpl in P. destruct (En_eq_dec e en) as [->|_]; [|discriminate].
      exists r. exact H.
    - intros (r & H). apply in_map_iff. exists (x, (en, r)). split; [reflexivity|].
      apply filter_In. split; [exact H|]. simpl.
      destruct (En_eq_dec en en) as [_|N]; [reflexivity|contradiction].
  Qed.

  Lemma pw_nodup_fst_filter {B : Type} (p : nat * B -> bool) (l : list (nat * B)) :
    NoDup (map fst l) -> NoDup (map fst (filter p l)).
  Proof.
    induction l as [|a l IH]; simpl; intro N; [constructor|].
    inversion N as [|? ? Na N']; subst.
    destruct (p a); simpl; [|apply IH; exact N'].
    constructor; [|apply IH; exact N'].
    intro H. apply Na. apply in_map_iff in H. destruct H as (b & E & H).
    apply filter_In in H. apply in_map_iff. exists b. split; [exact E|exact (proj1 H)].
  Qed.

  Lemma pw_sat_en_nodup (T : TB) (en : En) :
    NoDup (map fst (sat_rows T)) -> NoDup (sat_en En_eq_dec T en).
  Proof.
    intro N. unfold sat_en, rows_of. rewrite map_map. simpl.
    apply pw_nodup_fst_filter. exact N.
  Qed.

  Lemma pw_nodup_fst_fun {B : Type} (l : list (nat * B)) (x : nat) (a b : B) :
    NoDup (map fst l) -> In (x, a) l -> In (x, b) l -> a = b.
  Proof.
    induction l as [|[y c] l IH]; simpl; [contradiction|].
    intros N Ha Hb. inversion N as [|? ? Nc N']; subst.
    destruct Ha as [Ha|Ha]; destruct Hb as [Hb|Hb].
    - injection Ha as <- <-. injection Hb as <-. reflexivity.
    - injection Ha as <- <-. exfalso. apply Nc. apply in_map_iff.
      exists (y, b). split; [reflexivity|exact Hb].
    - injection Hb as <- <-. exfalso. apply Nc. apply in_map_iff.
      exists (y, a). split; [reflexivity|exact Ha].
    - exact (IH N' Ha Hb).
  Qed.

  Lemma pw_sat_en_disj (T : TB) (s s' : En) (x : nat) :
    NoDup (map fst (sat_rows T)) ->
    In x (sat_en En_eq_dec T s) -> In x (sat_en En_eq_dec T s') -> s = s'.
  Proof.
    intros N H1 H2. apply pw_sat_en_in in H1. apply pw_sat_en_in in H2.
    destruct H1 as (r & H1). destruct H2 as (r' & H2).
    pose proof (pw_nodup_fst_fun _ _ _ _ N H1 H2) as E.
    injection E as E _. exact E.
  Qed.
End RowsOf.

(* The Sigma tables have no repeated row ids. *)
Lemma pw_out_nodup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (dv : diverge_opts)
    (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel : nat) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dv d fuel M I = sgt_ok o ->
  NoDup (map fst (sat_rows (sgt_out_tables o))).
Proof.
  intro H.
  destruct (proj1 (sigma_tables_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
              Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dv d fuel M I o) H) as (_ & _ & _ & HS & _).
  exact (proj1 (sat_x En2_eq_dec Fk2_eq_dec Gen_eq_dec (map_dst M)
                  (fun _ _ => True) (fun _ _ _ _ _ _ => Logic.I) d fuel
                  (sgt_out_col o) (sgt_out_tables o) (fun _ _ _ => Logic.I) HS)).
Qed.

(* ------------------------------------------------------------------ *)
(* sizes from rows.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma sigma_pointwise_sizes_of_rows :
  sigma_pointwise_rows -> sigma_pointwise_sizes.
Proof.
  intros HR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o t HS Ht.
  pose proof (HR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o t HS Ht) as (Into & Inj & Onto).
  cbv zeta in Into, Inj, Onto.
  destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HP & _ & Hsig).
  destruct HP as (NI & _).
  pose proof (pw_out_nodup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hsig) as NO.
  unfold sat_size, pointwise_count.
  apply (pw_count_bij (fibre En1_eq_dec En2_eq_dec M t) (sat_en En1_eq_dec TI)
           _ (pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec
                               Gen_eq_dec M TI (sgt_out_tables o))).
  - unfold fibre. apply NoDup_filter, NoDup_nodup.
  - intros s _. apply pw_sat_en_nodup. exact NI.
  - intros s s' x _ _ H1 H2. exact (pw_sat_en_disj _ _ _ _ _ NI H1 H2).
  - apply pw_sat_en_nodup. exact NO.
  - exact Into.
  - exact Inj.
  - exact Onto.
Qed.



(* ------------------------------------------------------------------ *)
(* Facts about key_lookup, sat_repr and the fibre.                     *)
(* ------------------------------------------------------------------ *)

Lemma pw_key_lookup_in {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup Kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (Kd k k') as [->|_]; intro H.
  - injection H as <-. left. reflexivity.
  - right. exact (IH H).
Qed.

Lemma pw_key_lookup_some {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  In (k, v) l -> exists v', key_lookup Kd k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [contradiction|].
  intro H. destruct (Kd k k') as [_|N]; [eexists; reflexivity|].
  destruct H as [H|H]; [injection H as E _; congruence|exact (IH H)].
Qed.

Section Repr.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Local Abbreviation TB := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  Lemma pw_repr_of_row (T : TB) (x : nat) (e : En) r :
    NoDup (map fst (sat_rows T)) -> In (x, (e, r)) (sat_rows T) ->
    sat_repr T x = Some r.
  Proof.
    intros N H. unfold sat_repr.
    destruct (pw_key_lookup_some Nat.eq_dec x _ _ H) as ([e' r'] & K).
    rewrite K. apply (pw_key_lookup_in Nat.eq_dec) in K.
    pose proof (pw_nodup_fst_fun _ _ _ _ N H K) as E. injection E as _ <-.
    reflexivity.
  Qed.
End Repr.

Lemma pw_fibre_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (t : En2) (s : En1) :
  In s (fibre En1_eq_dec En2_eq_dec M t) -> map_en_img En1_eq_dec M s = Some t.
Proof.
  unfold fibre. intro H. apply filter_In in H. destruct H as [_ H].
  destruct (map_en_img En1_eq_dec M s) as [t'|]; [|discriminate].
  destruct (En2_eq_dec t' t) as [->|_]; [reflexivity|discriminate].
Qed.

(* ------------------------------------------------------------------ *)
(* The remaining gaps, each a statement about terms of the source      *)
(* presentation I and of the Sigma presentation J = sgt_out_pres o,    *)
(* under pw_setting.  sigma_pointwise_rows follows from them           *)
(* (main_of_gaps below) together with sigma_sat_presents_proof.        *)
(* ------------------------------------------------------------------ *)

(* Gap 1. Translation along M sends a term of the source entity s of I
   to a term of the entity M(s) of J (total, sort kept). *)
Definition pw_gap_trans_sort : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    forall (s : En1) (t : En2) (u : term V Ty Sym Fk1 Att1 Gen Sk Obj),
    map_en_img En1_eq_dec M s = Some t ->
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I s u ->
    exists u', map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u = tr_ok u' /\
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres o) t u'.

(* Gap 2. Translation along M keeps provable equality of entity-sorted
   terms: I-provable implies J-provable. *)
Definition pw_gap_trans_prov : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    forall (s : En1) (u1 u2 : term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w1 w2 : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I s u1 ->
    pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I u1 u2 ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u1 = tr_ok w1 -> map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u2 = tr_ok w2 ->
    pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres o) w1 w2.

(* Gap 3 (the lift argument, needs is_dopf). Translations of terms of
   two entities s, s' over one target entity t that are J-provably
   equal come from one entity, and are I-provably equal. *)
Definition pw_gap_reflect : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    forall (t : En2) (s s' : En1) (u u' : term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w w' : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    In s (fibre En1_eq_dec En2_eq_dec M t) ->
    In s' (fibre En1_eq_dec En2_eq_dec M t) ->
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I s u ->
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I s' u' ->
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u = tr_ok w -> map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u' = tr_ok w' ->
    pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres o) w w' ->
    s = s' /\ pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I u u'.

(* Gap 4 (lifting paths, needs is_dopf and carrying schema provability
   into J under substitution). Every term of the entity t of J is
   J-provably equal to the translation of a term of I of some entity in
   the fibre of t. *)
Definition pw_gap_onto : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                      (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    pw_setting V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dv d fuel M I TI o ->
    forall (t : En2) (w : term V Ty Sym Fk2 Att2 Gen Sk Obj),
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres o) t w ->
    exists (s : En1) (u : term V Ty Sym Fk1 Att1 Gen Sk Obj)
           (w' : term V Ty Sym Fk2 Att2 Gen Sk Obj),
      In s (fibre En1_eq_dec En2_eq_dec M t) /\
      pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I s u /\
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M u = tr_ok w' /\
      pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres o) w w'.

(* ------------------------------------------------------------------ *)
(* rows from the gaps.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma main_of_gaps :
  pw_gap_trans_sort -> pw_gap_trans_prov -> pw_gap_reflect -> pw_gap_onto ->
  sigma_pointwise_rows.
Proof.
  intros G1 G2 G3 G4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o t HS Ht.
  cbv zeta.
  specialize (G1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o HS).
  specialize (G2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o HS).
  specialize (G3 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o HS).
  specialize (G4 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    java_tys obj_test fk_var dv d fuel M I TI o HS).
  destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HPI & Hd & Hsig).
  pose proof (sigma_sat_presents_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dv d fuel M I o Hd Hsig) as HPJ.
  destruct HPI as (NI & RI & EvI & UqI & _ & _).
  destruct HPJ as (NJ & RJ & EvJ & UqJ & _ & _).
  set (To := sgt_out_tables o) in *.
  set (J := sgt_out_pres o) in *.
  set (row := pw_row V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec M TI To).
  unfold pres_provable in *.
  (* the row of a source row, with its witnesses *)
  assert (Hrow : forall s x r,
    In s (fibre En1_eq_dec En2_eq_dec M t) -> In (x, (s, r)) (sat_rows TI) ->
    exists w y R,
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M r = tr_ok w /\
      row x = Some y /\ In (y, (t, R)) (sat_rows To) /\
      provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) [] w R).
  { intros s x r Hs Hr.
    pose proof (pw_repr_of_row TI x s r NI Hr) as Rep.
    destruct (G1 s t r (pw_fibre_img _ _ _ _ _ Hs) (RI x s r Hr)) as (w & Hw & Pw).
    destruct (EvJ t w Pw) as (y & R & Ny & Hy & Pr).
    exists w, y, R. split; [exact Hw|]. split; [|split; [exact Hy|exact Pr]].
    unfold row, pw_row. rewrite Rep, Hw. exact Ny. }
  split; [|split].
  - (* into *)
    intros s x Hs Hx. apply pw_sat_en_in in Hx. destruct Hx as (r & Hr).
    destruct (Hrow s x r Hs Hr) as (w & y & R & _ & Ry & Hy & _).
    exists y. split; [exact Ry|]. apply pw_sat_en_in. exists R. exact Hy.
  - (* one to one *)
    intros s s' x x' y Hs Hx Hs' Hx' Ry Ry'.
    apply pw_sat_en_in in Hx. destruct Hx as (r & Hr).
    apply pw_sat_en_in in Hx'. destruct Hx' as (r' & Hr').
    destruct (Hrow s x r Hs Hr) as (w & y1 & R & Hw & Ry1 & Hy1 & Pw).
    destruct (Hrow s' x' r' Hs' Hr') as (w' & y2 & R' & Hw' & Ry2 & Hy2 & Pw').
    rewrite Ry in Ry1. injection Ry1 as <-.
    rewrite Ry' in Ry2. injection Ry2 as <-.
    pose proof (pw_nodup_fst_fun _ _ _ _ NJ Hy1 Hy2) as E. injection E as <-.
    assert (Pww : provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) [] w w').
    { eapply pv_trans; [exact Pw|apply pv_symm; exact Pw']. }
    destruct (G3 t s s' r r' w w' Hs Hs' (RI x s r Hr) (RI x' s' r' Hr') Hw Hw' Pww)
      as [<- Prr].
    split; [reflexivity|].
    exact (UqI x x' s s r r' Hr Hr' Prr).
  - (* onto *)
    intros y Hy. apply pw_sat_en_in in Hy. destruct Hy as (R & HR).
    destruct (G4 t R (RJ y t R HR)) as (s & u & w' & Hs & Pu & Tu & PRw').
    destruct (EvI s u Pu) as (x & r & _ & Hx & Pur).
    destruct (Hrow s x r Hs Hx) as (w & y0 & R0 & Hw & Ry0 & Hy0 & Pw).
    pose proof (G2 s u r w' w Pu Pur Tu Hw) as Pw'w.
    assert (PRR0 : provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
        (col_theory (inst_collage J)) [] R R0).
    { eapply pv_trans; [exact PRw'|]. eapply pv_trans; [exact Pw'w|exact Pw]. }
    pose proof (UqJ y y0 t t R R0 HR Hy0 PRR0) as <-.
    exists s, x. split; [exact Hs|]. split; [|exact Ry0].
    apply pw_sat_en_in. exists r. exact Hx.
Qed.

(* ------------------------------------------------------------------ *)
(* rows and sizes: the four gaps are proved as their own rows.         *)
(* ------------------------------------------------------------------ *)

Lemma sigma_pointwise_rows_proof : Spec.sigma_pointwise.sigma_pointwise_rows.
Proof.
  apply main_of_gaps.
  - exact Proofs.sigma_pw_trans_sort.sigma_pw_trans_sort_proof.
  - exact Proofs.sigma_pw_trans_prov.sigma_pw_trans_prov_proof.
  - exact Proofs.sigma_pw_reflect.sigma_pw_reflect_proof.
  - exact Proofs.sigma_pw_onto.sigma_pw_onto_proof.
Qed.

Lemma sigma_pointwise_sizes_proof : Spec.sigma_pointwise.sigma_pointwise_sizes.
Proof.
  exact (sigma_pointwise_sizes_of_rows sigma_pointwise_rows_proof).
Qed.

Lemma sigma_pointwise_fks_proof : Spec.sigma_pointwise.sigma_pointwise_fks.
Proof. exact Proofs.sigma_pointwise_fks.pwf_fks. Qed.

(* sigma_pointwise_types: reduced  to the two
   open Props refl6_DA and refl4_eqsT. The five gaps of
   Proofs/sigma_pointwise_types.v: land, pres, onto, att are proved
   (sigma_pointwise_types_lpa/pres/onto/pa.v); reflect comes from
   refl5.pw_ty_gap_reflect_of_refl5 with refl4_den from
   refl6.refl4_den_of_DA. *)
Lemma sigma_pointwise_types_of_open :
  Proofs.sigma_pointwise_types_refl6.refl6_DA ->
  Proofs.sigma_pointwise_types_refl4.refl4_eqsT ->
  Spec.sigma_pointwise.sigma_pointwise_types.
Proof.
  intros DA EQ.
  exact (Proofs.sigma_pointwise_types.sigma_pointwise_types_of_gaps
           Proofs.sigma_pointwise_types_lpa.pw_ty_gap_land_proof
           Proofs.sigma_pointwise_types_pres.pw_ty_gap_pres_proof
           (Proofs.sigma_pointwise_types_refl5.pw_ty_gap_reflect_of_refl5
              (Proofs.sigma_pointwise_types_refl6.refl4_den_of_DA DA) EQ)
           Proofs.sigma_pointwise_types_onto.pw_ty_gap_onto_proof
           Proofs.sigma_pointwise_types_pa.pw_ty_gap_att_proof).
Qed.

(* sigma_pointwise_types_proof: refl6_DA from refl7.v, refl4_eqsT from
   refl8.refl4_eqsT_of_sch with refl4_den (refl7.v) and refl8_eqsT_sch
   (refl9.v). *)
Lemma sigma_pointwise_types_proof : Spec.sigma_pointwise.sigma_pointwise_types.
Proof.
  exact (sigma_pointwise_types_of_open
           Proofs.sigma_pointwise_types_refl7.refl6_DA_proof
           (Proofs.sigma_pointwise_types_refl8.refl4_eqsT_of_sch
              Proofs.sigma_pointwise_types_refl7.refl4_den_proof
              Proofs.sigma_pointwise_types_refl9.refl8_eqsT_sch_proof)).
Qed.

Print Assumptions pw_out_nodup.
Print Assumptions sigma_pointwise_sizes_of_rows.
Print Assumptions main_of_gaps.
Print Assumptions sigma_pointwise_rows_proof.
Print Assumptions sigma_pointwise_sizes_proof.
Print Assumptions sigma_pointwise_fks_proof.
Print Assumptions Proofs.sigma_pointwise_types.sigma_pointwise_types_of_gaps.
Print Assumptions sigma_pointwise_types_of_open.
Print Assumptions sigma_pointwise_types_proof.
