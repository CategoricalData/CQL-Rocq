(* Proofs for piece pi-counit. Statements: Spec/pi_counit.v.
   Proved here: pi_counit_parts_proof, pi_counit_ends_proof,
   pi_counit_gen_img_proof, pi_counit_sk_img_proof. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type
  Spec.base_typeside_check Spec.delta_inst Spec.pi_inst Spec.pi_universal
  Spec.pi_pres Spec.pi_counit.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

(* ------------------------------------------------------------------ *)
(* Helpers on lists.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma key_lookup_in {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
  (k : K) (l : list (K * X)) (v : X) :
  Spec.base_saturate.key_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (d k k') as [<-|_]; [intros [= <-]; left; reflexivity|].
  intros H; right; exact (IH H).
Qed.

Lemma key_lookup_diag {K : Type} (d : forall x y : K, {x = y} + {x <> y})
  (k b : K) (l : list K) :
  Spec.base_saturate.key_lookup d k (map (fun r => (r, r)) l) = Some b -> b = k.
Proof.
  intros H. apply key_lookup_in in H.
  apply in_map_iff in H. destruct H as [r [Hr _]].
  injection Hr as -> ->. reflexivity.
Qed.

Lemma Forall2_map_eq {A B C : Type} (R : A -> B -> Prop) (F : B -> C) (G : A -> C)
  (l : list A) (l' : list B) :
  Forall2 R l l' -> (forall a b, R a b -> F b = G a) -> map F l' = map G l.
Proof.
  intros H HR. induction H; cbn; [reflexivity|].
  rewrite (HR _ _ H), IHForall2. reflexivity.
Qed.

Lemma Forall2_in_r {A B : Type} (R : A -> B -> Prop) (l : list A) (l' : list B) (b : B) :
  Forall2 R l l' -> In b l' -> exists a, In a l /\ R a b.
Proof.
  intros H. induction H; cbn; [intros []|].
  intros [<-|Hi].
  - exists x. split; [left; reflexivity | exact H].
  - destruct (IHForall2 Hi) as [a [Ha Hr]]. exists a. split; [right; exact Ha | exact Hr].
Qed.

(* A row x of tables whose rows are all represented by generators. *)
Lemma repr_gen_shape {V Ty Sym Fk Att Sk Obj En : Type}
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att (En * nat) Sk Obj)
  (ids : list (nat * (En * nat))) (x : nat)
  (t : Spec.base_term.term V Ty Sym Fk Att (En * nat) Sk Obj) :
  Spec.base_saturate.sat_rows T
  = map (fun p => (fst p, (fst (snd p),
                   @Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj (snd p))))
        ids ->
  Spec.base_saturate.sat_repr T x = Some t ->
  exists a, t = Spec.base_term.t_gen a.
Proof.
  intros Hrows H.
  unfold Spec.base_saturate.sat_repr in H. rewrite Hrows in H.
  destruct (Spec.base_saturate.key_lookup Nat.eq_dec x _) as [[e t']|] eqn:E;
    [|discriminate].
  injection H as <-.
  apply key_lookup_in in E. apply in_map_iff in E.
  destruct E as [p [Hp _]]. injection Hp as _ _ <-.
  exists (snd p). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The two maps that can stop.                                         *)
(* ------------------------------------------------------------------ *)

Lemma pc_map_forall2 (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
  {A B : Type}
  (f : A -> pi_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (l : list A) (l' : list B) :
  @pc_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B f l
  = pcr_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ l' ->
  Forall2 (fun a b => f a = pcr_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ b) l l'.
Proof.
  revert l'. induction l as [|a l IH]; intros l' H; cbn in H.
  - injection H as <-. constructor.
  - destruct (f a) eqn:Ef; [|discriminate].
    destruct (pc_map _ _ _ _ _ _ _ _ _ _ _ _ _ f l) eqn:Em; [|discriminate].
    injection H as <-. constructor; [exact Ef | exact (IH _ eq_refl)].
Qed.

Lemma pu_map_forall2 {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj : Type} {A B : Type}
  (f : A -> Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj B)
  (l : list A) (l' : list B) :
  Spec.pi_universal.pu_map f l = Spec.pi_universal.pu_ok l' ->
  Forall2 (fun a b => f a = Spec.pi_universal.pu_ok b) l l'.
Proof.
  revert l'. induction l as [|a l IH]; intros l' H; cbn in H.
  - injection H as <-. constructor.
  - unfold Spec.pi_universal.pu_bind at 1 in H.
    destruct (f a) eqn:Ef; [|discriminate].
    unfold Spec.pi_universal.pu_bind in H.
    destruct (Spec.pi_universal.pu_map f l) eqn:Em; [|discriminate].
    injection H as <-. constructor; [exact Ef | exact (IH _ eq_refl)].
Qed.

(* One image per entry, keyed by the entry's first part. *)
Lemma pu_map_keyed {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj : Type} {K Y X : Type}
  (g : K -> Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj X)
  (l : list (K * Y)) (l' : list (K * X)) :
  Spec.pi_universal.pu_map
    (fun p => Spec.pi_universal.pu_bind (g (fst p))
                (fun u => Spec.pi_universal.pu_ok (fst p, u))) l
  = Spec.pi_universal.pu_ok l' ->
  map fst l' = map fst l
  /\ (forall k u, In (k, u) l' -> g k = Spec.pi_universal.pu_ok u).
Proof.
  intros H. apply pu_map_forall2 in H.
  assert (HR : forall (a : K * Y) (b : K * X),
             Spec.pi_universal.pu_bind (g (fst a))
               (fun u => Spec.pi_universal.pu_ok (fst a, u))
             = Spec.pi_universal.pu_ok b ->
             fst b = fst a /\ g (fst a) = Spec.pi_universal.pu_ok (snd b)).
  { intros a b Hab. unfold Spec.pi_universal.pu_bind in Hab.
    destruct (g (fst a)); [|discriminate].
    injection Hab as <-. split; reflexivity. }
  split.
  - eapply Forall2_map_eq; [exact H|]. intros a b Hab. exact (proj1 (HR a b Hab)).
  - intros k u Hin. destruct (Forall2_in_r _ _ _ _ H Hin) as [a [_ Ha]].
    destruct (HR a _ Ha) as [Hk Hg]. cbn in Hk, Hg. rewrite <- Hk in Hg. exact Hg.
Qed.

(* ------------------------------------------------------------------ *)
(* Taking a finished run apart.                                        *)
(* ------------------------------------------------------------------ *)

Ltac crunch H :=
  repeat (cbn beta iota in H;
          match type of H with
          | context [match ?x with _ => _ end] =>
              lazymatch x with
              | match _ with _ => _ end => fail
              | _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
              end
          end).

(* The tables of a finished pi_pres run: every row is represented by a
   generator. *)
Lemma pi_pres_repr_gen (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M IT AI o PP x t :
  Spec.pi_pres.pi_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M IT AI o = Spec.pi_pres.ppr_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _ PP ->
  Spec.base_saturate.sat_repr (Spec.pi_pres.ppo_tables _ _ _ _ _ _ _ _ _ PP) x
  = Some t ->
  exists a, t = Spec.base_term.t_gen a.
Proof.
  intros H Hr.
  unfold Spec.pi_pres.pi_pres, Spec.pi_pres.pp_bind in H.
  crunch H.
  injection H as <-.
  cbn [Spec.pi_pres.ppo_tables] in Hr.
  eapply repr_gen_shape; [|exact Hr]. reflexivity.
Qed.

Ltac open_run H :=
  unfold pi_counit, pc_identity, pc_bind in H;
  crunch H;
  injection H as H; subst.

Ltac open_flat Hf :=
  unfold Spec.pi_universal.pu_flat in Hf;
  let Eg := fresh "Eg" in
  let Es := fresh "Es" in
  destruct (Spec.pi_universal.pu_map _ (Spec.base_instance.inst_gens _)) eqn:Eg;
  cbn [Spec.pi_universal.pu_bind] in Hf; [|discriminate Hf];
  destruct (Spec.pi_universal.pu_map _ (Spec.base_instance.inst_sks _)) eqn:Es;
  cbn [Spec.pi_universal.pu_bind] in Hf; [|discriminate Hf];
  injection Hf as <-.

(* ------------------------------------------------------------------ *)
(* The four propositions.                                              *)
(* ------------------------------------------------------------------ *)

Theorem pi_counit_parts_proof : pi_counit_parts.
Proof.
  unfold pi_counit_parts.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dI dY fuel size M IP c _ _ H.
  open_run H.
  cbn [pco_tables pco_talg pco_pi pco_pres pco_delta pco_hom pco_tf
       Spec.pi_universal.ph_gens Spec.pi_universal.ph_sks].
  repeat match goal with |- _ /\ _ => split end;
    try assumption; try reflexivity.
  - unfold Spec.pi_inst.pi_inst. rewrite E. assumption.
  - match goal with
    | Hm : @pc_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ |- _ =>
        apply pc_map_forall2 in Hm
    end.
    eapply Forall2_map_eq; [eassumption|].
    intros qa qb Hab. cbn beta in Hab. unfold pc_null_value in Hab.
    destruct (Spec.delta_inst.delta_reprT _ _ _ _ _ _ _ _ _ _ _ _ _ _); [|discriminate].
    injection Hab as <-. reflexivity.
Qed.

Theorem pi_counit_ends_proof : pi_counit_ends.
Proof.
  unfold pi_counit_ends.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dI dY fuel size M IP c _ _ H.
  open_run H.
  cbn [pco_tables pco_talg pco_pi pco_pres pco_delta pco_hom pco_tf].
  match goal with
  | Hf : Spec.pi_universal.pu_flat _ _ _ _ _ _ _ _ _ _ _ = Spec.pi_universal.pu_ok _ |- _ =>
      open_flat Hf
  end.
  cbn [Spec.base_transform.tf_src Spec.base_transform.tf_dst
       Spec.base_transform.tf_gens Spec.base_transform.tf_sks].
  split; [reflexivity|]. split; [reflexivity|].
  split; eapply pu_map_keyed; eassumption.
Qed.

Theorem pi_counit_gen_img_proof : pi_counit_gen_img.
Proof.
  unfold pi_counit_gen_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dI dY fuel size M IP c r u _ _ H Hin.
  open_run H.
  cbn [pco_tables pco_talg pco_pi pco_pres pco_delta pco_hom pco_tf] in *.
  match goal with
  | Hf : Spec.pi_universal.pu_flat _ _ _ _ _ _ _ _ _ _ _ = Spec.pi_universal.pu_ok _ |- _ =>
      open_flat Hf
  end.
  cbn [Spec.base_transform.tf_gens] in Hin.
  destruct (pu_map_keyed _ _ _ Eg) as [_ Hg].
  specialize (Hg _ _ Hin).
  unfold Spec.pi_universal.pu_flat_gen, Spec.pi_universal.pu_bind,
    Spec.pi_universal.pu_eval_row in Hg.
  destruct (Spec.base_saturate.sat_repr _ (snd r)) as [t|] eqn:Er; [|discriminate].
  match goal with
  | Hp : Spec.pi_pres.pi_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ |- _ =>
      destruct (pi_pres_repr_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Er) as [ra ->]
  end.
  cbn [Spec.pi_universal.pu_eval Spec.pi_universal.ph_gens] in Hg.
  destruct (Spec.base_saturate.key_lookup _ ra _) as [rb|] eqn:Eb; [|discriminate].
  apply key_lookup_diag in Eb. subst rb.
  unfold Spec.pi_universal.pu_part in Hg.
  destruct (Spec.base_saturate.key_lookup En2_eq_dec (fst ra) _) as [P|] eqn:EP;
    [|discriminate].
  destruct (nth_error (Spec.pi_inst.pp_elems P) (snd ra)) as [alpha|] eqn:Ea;
    [|discriminate].
  destruct (Spec.base_saturate.sat_gen _ _ _ tt) as [xg|] eqn:Ex; [|discriminate].
  destruct (Spec.base_transform.tf_gen_img _ _ _) as [u'|] eqn:Eu; [|discriminate].
  injection Hg as <-.
  exists ra, P, alpha, xg.
  repeat split; assumption.
Qed.

Theorem pi_counit_sk_img_proof : pi_counit_sk_img.
Proof.
  unfold pi_counit_sk_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dI dY fuel size M IP c y u _ _ H Hin.
  open_run H.
  cbn [pco_tables pco_talg pco_pi pco_pres pco_delta pco_hom pco_tf] in *.
  match goal with
  | Hf : Spec.pi_universal.pu_flat _ _ _ _ _ _ _ _ _ _ _ = Spec.pi_universal.pu_ok _ |- _ =>
      open_flat Hf
  end.
  cbn [Spec.base_transform.tf_sks] in Hin.
  destruct (pu_map_keyed _ _ _ Es) as [_ Hg].
  specialize (Hg _ _ Hin).
  destruct y as [g | [x att]].
  - cbn [Spec.pi_universal.pu_flat_sk Spec.pi_universal.ph_sks] in Hg.
    destruct (Spec.base_saturate.key_lookup _ g _) as [u'|] eqn:Egk; [|discriminate].
    injection Hg as <-.
    apply key_lookup_in in Egk.
    match goal with
    | Hm : @pc_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ |- _ =>
        apply pc_map_forall2 in Hm;
        destruct (Forall2_in_r _ _ _ _ Hm Egk) as [p [_ Hp]]
    end.
    cbn beta in Hp. unfold pc_null_value in Hp.
    destruct (Spec.delta_inst.delta_reprT _ _ _ _ _ _ _ _ _ _ _ _ _ _) eqn:Ed;
      [|discriminate].
    injection Hp as Hg' <-. subst g. exact Ed.
  - cbn [Spec.pi_universal.pu_flat_sk] in Hg.
    unfold Spec.pi_universal.pu_bind, Spec.pi_universal.pu_eval_row in Hg.
    destruct (Spec.base_saturate.sat_repr _ x) as [t|] eqn:Er; [|discriminate].
    match goal with
    | Hp : Spec.pi_pres.pi_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = _ |- _ =>
        destruct (pi_pres_repr_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Er) as [ra ->]
    end.
    cbn [Spec.pi_universal.pu_eval Spec.pi_universal.ph_gens] in Hg.
    destruct (Spec.base_saturate.key_lookup _ ra _) as [rb|] eqn:Eb; [|discriminate].
    apply key_lookup_diag in Eb. subst rb.
    destruct (Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) ra _) as [l|] eqn:El;
      [|discriminate].
    destruct (Spec.base_saturate.key_lookup Att2_eq_dec att l) as [u'|] eqn:Eu;
      [|discriminate].
    injection Hg as <-.
    exists ra, l. repeat split; assumption.
Qed.
