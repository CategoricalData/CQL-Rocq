(* Proofs for piece sigma-trans. Statements: Spec/sigma_trans.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas (prefix sgtr_) come first: list plumbing for st_map,
   the generator and labelled-null steps, the stop forms, and the
   presentation facts taken from the proved sigma_tables / sigma_pres
   neighbours. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_diverge_guard Spec.base_transform Spec.sigma_pres
  Spec.sigma_tables Spec.sigma_trans Proofs.sigma_pres Proofs.sigma_tables.
Set Warnings "-register-all".

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ------------------------------------------------------------------ *)
(* Generic list plumbing.                                              *)
(* ------------------------------------------------------------------ *)

Lemma sgtr_forall2_fst {K X Y : Type} (P : K * X -> K * Y -> Prop)
  (L : list (K * X)) (L' : list (K * Y)) :
  Forall2 (fun p q => fst q = fst p /\ P p q) L L' -> map fst L' = map fst L.
Proof.
  induction 1 as [|p q L1 L2 [Hq _] _ IH]; cbn.
  - reflexivity.
  - rewrite IH, Hq. reflexivity.
Qed.

Lemma sgtr_forall2_mono {A B : Type} (R R' : A -> B -> Prop)
  (L : list A) (L' : list B) :
  (forall a b, R a b -> R' a b) -> Forall2 R L L' -> Forall2 R' L L'.
Proof.
  intros HR. induction 1 as [|a b L1 L2 Hab _ IH].
  - constructor.
  - constructor; [apply HR; exact Hab | exact IH].
Qed.

Lemma sgtr_assoc_first {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
  (L : list (K * X)) (k : K) (u : X) :
  (forall q, In q L -> fst q = k -> snd q = u) ->
  (exists q, In q L /\ fst q = k) ->
  assoc_lookup Kd k L = Some u.
Proof.
  induction L as [|a L IH]; intros Hall [q [Hin Hk]].
  - contradiction.
  - destruct a as [k' x]. cbn [assoc_lookup].
    destruct (Kd k k') as [e|ne].
    + f_equal. exact (Hall (k', x) (or_introl eq_refl) (eq_sym e)).
    + destruct Hin as [Hq|Hin].
      * rewrite <- Hq in Hk. cbn in Hk. exfalso. exact (ne (eq_sym Hk)).
      * apply IH; [intros q' H1 H2; apply (Hall q'); [right; exact H1 | exact H2] | exists q; split; assumption].
Qed.

Lemma sgtr_map_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B : Type}
  (f : A -> sigma_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj B)
  (L : list A) (gs : list B) :
  st_map f L = str_ok gs <-> Forall2 (fun a b => f a = str_ok b) L gs.
Proof.
  revert gs. induction L as [|a L IH]; intros gs; cbn [st_map].
  - split.
    + intro H. injection H as <-. constructor.
    + intro H. inversion H; subst. reflexivity.
  - destruct (f a) as [b|w] eqn:Fa.
    + destruct (st_map f L) as [bs|w'] eqn:Ms.
      * split.
        -- intro H. injection H as <-. constructor; [exact Fa | exact (proj1 (IH bs) eq_refl)].
        -- intro H. inversion H as [|a' b' L' gs' Hab HL]; subst.
           cbn in Hab. rewrite Fa in Hab. injection Hab as <-.
           pose proof (proj2 (IH gs') HL) as H2.
           injection H2 as <-. reflexivity.
      * split.
        -- intro H. discriminate H.
        -- intro H. inversion H as [|a' b' L' gs' Hab HL]; subst.
           pose proof (proj2 (IH gs') HL) as H2. discriminate H2.
    + split.
      * intro H. discriminate H.
      * intro H. inversion H as [|a' b' L' gs' Hab HL]; subst.
        cbn in Hab. rewrite Fa in Hab. discriminate Hab.
Qed.

Lemma sgtr_map_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B : Type}
  (f : A -> sigma_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj B)
  (L : list A) (e : sigma_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :
  st_map f L = str_stop e -> exists a, In a L /\ f a = str_stop e.
Proof.
  induction L as [|a L IH]; intros H; cbn [st_map] in H.
  - discriminate H.
  - destruct (f a) as [b|w] eqn:Fa; cbn in H.
    + destruct (st_map f L) as [bs|w'] eqn:Ms; cbn in H.
      * discriminate H.
      * injection H as <-. destruct (IH eq_refl) as [x [Hx Fx]].
        exists x. split; [right; exact Hx | exact Fx].
    + cbn in H. injection H as <-. exists a. split; [left; reflexivity | exact Fa].
Qed.

(* ------------------------------------------------------------------ *)
(* Generators: one step of the image map.                              *)
(* ------------------------------------------------------------------ *)

Lemma sgtr_gen_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
  (Gen1_eq_dec : EqDec Gen1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (p : Gen1 * En2)
  (q : Gen1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj) :
  sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h p = str_ok q <->
  (fst q = fst p /\
   exists v, Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = Some v /\
     Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
       = Spec.base_translate.tr_ok (snd q)).
Proof.
  unfold sigma_trans_gen.
  destruct p as [g x]; destruct q as [g' t]; cbn [fst snd].
  destruct (Spec.base_transform.tf_gen_img Gen1_eq_dec h g) as [v|] eqn:Hv.
  - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v)
      as [u|te] eqn:Hm.
    + split.
      * intro H. inversion H; subst.
        split; [reflexivity | ].
        exists v. cbn. split; [first [reflexivity | exact Hv] | exact Hm].
      * intros [Hg [v' [Hv' Hm']]]. cbn in Hv'.
        assert (Ev : v' = v) by (first [(injection Hv' as E; symmetry; exact E) | (injection (eq_trans (eq_sym Hv) Hv') as E; symmetry; exact E)]). subst v'.
        cbn in Hg. subst g'.
        assert (Eu : u = t) by congruence.
        subst u. reflexivity.
    + split.
      * intro H. discriminate H.
      * intros [_ [v' [Hv' Hm']]]. cbn in Hv'.
        assert (Ev : v' = v) by (first [(injection Hv' as E; symmetry; exact E) | (injection (eq_trans (eq_sym Hv) Hv') as E; symmetry; exact E)]). subst v'.
        congruence.
  - split.
    + intro H. discriminate H.
    + intros [_ [v' [Hv' _]]]. congruence.
Qed.

Lemma sgtr_gen_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
  (Gen1_eq_dec : EqDec Gen1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (p : Gen1 * En2) (e : sigma_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :
  sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h p = str_stop e ->
  (Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = None /\
     e = sts_missing (Spec.base_transform.tfm_gen (fst p))) \/
  (exists v te, Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = Some v /\
     Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
       = Spec.base_translate.tr_err te /\
     e = sts_gen_trans (fst p) te).
Proof.
  unfold sigma_trans_gen.
  destruct p as [g x]; cbn [fst].
  destruct (Spec.base_transform.tf_gen_img Gen1_eq_dec h g) as [v|] eqn:Hv.
  - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v)
      as [u|te] eqn:Hm.
    + intro H. discriminate H.
    + intro H. injection H as <-. right. exists v, te.
      split; [first [reflexivity | exact Hv] | split; [exact Hm | reflexivity]].
  - intro H. injection H as <-. left. split; reflexivity.
Qed.

Lemma sgtr_map_gen_iff {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
  (Gen1_eq_dec : EqDec Gen1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (L : list (Gen1 * En2))
  (gs : list (Gen1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj)) :
  st_map (sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h) L = str_ok gs <->
  Forall2 (fun p q => fst q = fst p /\
     exists v, Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = Some v /\
       Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
         = Spec.base_translate.tr_ok (snd q)) L gs.
Proof.
  rewrite sgtr_map_ok. split.
  - intro H. eapply sgtr_forall2_mono; [|exact H].
    intros a b Hab. exact (proj1 (sgtr_gen_ok V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h a b) Hab).
  - intro H. eapply sgtr_forall2_mono; [|exact H].
    intros a b Hab. exact (proj2 (sgtr_gen_ok V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h a b) Hab).
Qed.

Lemma sgtr_sk_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
  (Sk1_eq_dec : EqDec Sk1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (p : Sk1 * Ty)
  (q : Sk1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj) :
  sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h p = str_ok q <->
  (fst q = fst p /\
   exists v, Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = Some v /\
     Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
       = Spec.base_translate.tr_ok (snd q)).
Proof.
  unfold sigma_trans_sk.
  destruct p as [g x]; destruct q as [g' t]; cbn [fst snd].
  destruct (Spec.base_transform.tf_sk_img Sk1_eq_dec h g) as [v|] eqn:Hv.
  - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v)
      as [u|te] eqn:Hm.
    + split.
      * intro H. inversion H; subst.
        split; [reflexivity | ].
        exists v. cbn. split; [first [reflexivity | exact Hv] | exact Hm].
      * intros [Hg [v' [Hv' Hm']]]. cbn in Hv'.
        assert (Ev : v' = v) by (first [(injection Hv' as E; symmetry; exact E) | (injection (eq_trans (eq_sym Hv) Hv') as E; symmetry; exact E)]). subst v'.
        cbn in Hg. subst g'.
        assert (Eu : u = t) by congruence.
        subst u. reflexivity.
    + split.
      * intro H. discriminate H.
      * intros [_ [v' [Hv' Hm']]]. cbn in Hv'.
        assert (Ev : v' = v) by (first [(injection Hv' as E; symmetry; exact E) | (injection (eq_trans (eq_sym Hv) Hv') as E; symmetry; exact E)]). subst v'.
        congruence.
  - split.
    + intro H. discriminate H.
    + intros [_ [v' [Hv' _]]]. congruence.
Qed.

Lemma sgtr_sk_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
  (Sk1_eq_dec : EqDec Sk1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (p : Sk1 * Ty) (e : sigma_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :
  sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h p = str_stop e ->
  (Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = None /\
     e = sts_missing (Spec.base_transform.tfm_sk (fst p))) \/
  (exists v te, Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = Some v /\
     Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
       = Spec.base_translate.tr_err te /\
     e = sts_sk_trans (fst p) te).
Proof.
  unfold sigma_trans_sk.
  destruct p as [g x]; cbn [fst].
  destruct (Spec.base_transform.tf_sk_img Sk1_eq_dec h g) as [v|] eqn:Hv.
  - destruct (Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v)
      as [u|te] eqn:Hm.
    + intro H. discriminate H.
    + intro H. injection H as <-. right. exists v, te.
      split; [first [reflexivity | exact Hv] | split; [exact Hm | reflexivity]].
  - intro H. injection H as <-. left. split; reflexivity.
Qed.

Lemma sgtr_map_sk_iff {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
  (Sk1_eq_dec : EqDec Sk1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (L : list (Sk1 * Ty))
  (gs : list (Sk1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj)) :
  st_map (sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h) L = str_ok gs <->
  Forall2 (fun p q => fst q = fst p /\
     exists v, Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = Some v /\
       Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
         = Spec.base_translate.tr_ok (snd q)) L gs.
Proof.
  rewrite sgtr_map_ok. split.
  - intro H. eapply sgtr_forall2_mono; [|exact H].
    intros a b Hab. exact (proj1 (sgtr_sk_ok V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h a b) Hab).
  - intro H. eapply sgtr_forall2_mono; [|exact H].
    intros a b Hab. exact (proj2 (sgtr_sk_ok V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h a b) Hab).
Qed.

Lemma sgtr_forall2_in_l {A B : Type} (R : A -> B -> Prop) (L : list A) (L' : list B) :
  Forall2 R L L' -> forall p, In p L -> exists q, In q L' /\ R p q.
Proof.
  induction 1 as [|a b L1 L2 Hab _ IH]; intros p Hp.
  - contradiction.
  - destruct Hp as [<-|Hp].
    + exists b. split; [left; reflexivity | exact Hab].
    + destruct (IH p Hp) as [q [Hq HR]]. exists q. split; [right; exact Hq | exact HR].
Qed.

Lemma sgtr_forall2_in_r {A B : Type} (R : A -> B -> Prop) (L : list A) (L' : list B) :
  Forall2 R L L' -> forall q, In q L' -> exists p, In p L /\ R p q.
Proof.
  induction 1 as [|a b L1 L2 Hab _ IH]; intros q Hq.
  - contradiction.
  - destruct Hq as [<-|Hq].
    + exists a. split; [left; reflexivity | exact Hab].
    + destruct (IH q Hq) as [p [Hp HR]]. exists p. split; [right; exact Hp | exact HR].
Qed.

(* The presentation of a finished sigma_tables answer is sigma_pres's output. *)
Lemma sgtr_pres_of_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
  (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
  (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
  (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
  (dv : Spec.base_diverge_guard.diverge_opts)
  (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
         (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuel : nat)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (o : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I = Spec.sigma_tables.sgt_ok o ->
  Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
    = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o).
Proof.
  intro H.
  pose proof sigma_tables_ok_iff_proof as K. unfold sigma_tables_ok_iff in K.
  destruct (proj1 (K V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I o) H) as [P _].
  exact P.
Qed.

(* The generators and labelled nulls of the presentation keep their names
   and the labelled nulls keep their types, in order. *)
Lemma sgtr_pres_names {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
  (Att1_eq_dec : EqDec Att1)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj) :
  Spec.sigma_pres.sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
    = Spec.sigma_pres.sp_ok J ->
  map fst (Spec.base_instance.inst_gens J) = map fst (Spec.base_instance.inst_gens I) /\
  Spec.base_instance.inst_sks J = Spec.base_instance.inst_sks I.
Proof.
  intro H.
  pose proof sigma_pres_ok_iff_proof as K. unfold sigma_pres_ok_iff in K.
  destruct (proj1 (K V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) H)
    as [_ [Hk [Hg _]]].
  split.
  - exact (sgtr_forall2_fst _ _ _ Hg).
  - exact Hk.
Qed.

(* The image of a generator of the source's presentation, looked up in the
   generator list of the built transform. *)
Lemma sgtr_gen_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (Gen1_eq_dec : EqDec Gen1)
  (L : list (Gen1 * En2))
  (gs : list (Gen1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj))
  (g : Gen1) (u : Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj)
  (Hall : forall q, In q gs -> fst q = g -> snd q = u)
  (Hex : exists q, In q gs /\ fst q = g) :
  assoc_lookup Gen1_eq_dec g gs = Some u.
Proof.
  apply sgtr_assoc_first; assumption.
Qed.

(* The shape of a stop: which step of sigma_trans reported it. *)
Lemma sgtr_stop_shape {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
  (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
  (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
  (Gen1_eq_dec : EqDec Gen1) (Sk1_eq_dec : EqDec Sk1) (Gen2_eq_dec : EqDec Gen2)
  (Sk2_eq_dec : EqDec Sk2) (Obj_eq_dec : EqDec Obj)
  (o1 : Spec.base_diverge_guard.diverge_opts)
  (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
          (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
  (fuel1 : nat)
  (o2 : Spec.base_diverge_guard.diverge_opts)
  (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
          (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
  (fuel2 : nat)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (e : sigma_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :
  sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h = str_stop e ->
  (exists w0, e = sts_src w0 /\
     Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
       o1 d1 fuel1 M (Spec.base_transform.tf_src h) = Spec.sigma_tables.sgt_stop w0) \/
  (exists w0, e = sts_dst w0 /\
     (exists s1, Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
       o1 d1 fuel1 M (Spec.base_transform.tf_src h) = Spec.sigma_tables.sgt_ok s1) /\
     Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       o2 d2 fuel2 M (Spec.base_transform.tf_dst h) = Spec.sigma_tables.sgt_stop w0) \/
  (exists s1 s2,
     Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
       o1 d1 fuel1 M (Spec.base_transform.tf_src h) = Spec.sigma_tables.sgt_ok s1 /\
     Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       o2 d2 fuel2 M (Spec.base_transform.tf_dst h) = Spec.sigma_tables.sgt_ok s2 /\
     ((exists a, In a (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1)) /\
        sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h a = str_stop e) \/
      (exists a, In a (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1)) /\
        sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h a = str_stop e))).
Proof.
  intro H. unfold sigma_trans in H. revert H.
  destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
       o1 d1 fuel1 M (Spec.base_transform.tf_src h)) as [s1|w1] eqn:E1; cbn.
  - destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       o2 d2 fuel2 M (Spec.base_transform.tf_dst h)) as [s2|w2] eqn:E2; cbn.
    + destruct (st_map (sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h)
          (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1))) as [gs|e3] eqn:Eg; cbn.
      * destruct (st_map (sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h)
          (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1))) as [ss|e4] eqn:Es; cbn.
        -- intro H. discriminate H.
        -- intro H. inversion H; subst.
           destruct (sgtr_map_stop _ _ _ Es) as [a [Ha Fa]].
           right; right. exists s1, s2.
           split; [first [reflexivity | first [reflexivity | exact E1]] | split; [first [reflexivity | exact E2] | right; exists a; split; [exact Ha | exact Fa]]].
      * intro H. inversion H; subst.
        destruct (sgtr_map_stop _ _ _ Eg) as [a [Ha Fa]].
        right; right. exists s1, s2.
        split; [first [reflexivity | first [reflexivity | exact E1]] | split; [first [reflexivity | exact E2] | left; exists a; split; [exact Ha | exact Fa]]].
    + intro H. inversion H; subst.
      right; left. exists w2.
      split; [reflexivity | split; [exists s1; first [reflexivity | exact E1] | first [reflexivity | first [reflexivity | exact E2]]]].
  - intro H. inversion H; subst.
    left. exists w1. split; [reflexivity | first [reflexivity | first [reflexivity | exact E1]]].
Qed.

(* Forward direction of the ok answer: the decomposition of sigma_trans_ok_iff. *)
Lemma sgtr_ok_fwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type}
  (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
  (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
  (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
  (Gen1_eq_dec : EqDec Gen1) (Sk1_eq_dec : EqDec Sk1) (Gen2_eq_dec : EqDec Gen2)
  (Sk2_eq_dec : EqDec Sk2) (Obj_eq_dec : EqDec Obj)
  (o1 : Spec.base_diverge_guard.diverge_opts)
  (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
          (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
  (fuel1 : nat)
  (o2 : Spec.base_diverge_guard.diverge_opts)
  (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
          (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
  (fuel2 : nat)
  (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
  (o : sigma_trans_out V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj) :
  sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h = str_ok o ->
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
    o1 d1 fuel1 M (Spec.base_transform.tf_src h) = Spec.sigma_tables.sgt_ok (sto_src o) /\
  Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    o2 d2 fuel2 M (Spec.base_transform.tf_dst h) = Spec.sigma_tables.sgt_ok (sto_dst o) /\
  Spec.base_transform.tf_src (sto_trans o) = Spec.sigma_tables.sgt_out_pres (sto_src o) /\
  Spec.base_transform.tf_dst (sto_trans o) = Spec.sigma_tables.sgt_out_pres (sto_dst o) /\
  Forall2
    (fun (p : Gen1 * En2)
         (q : Gen1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj) =>
       fst q = fst p /\
       exists v, Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = Some v /\
         Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
           = Spec.base_translate.tr_ok (snd q))
    (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres (sto_src o)))
    (Spec.base_transform.tf_gens (sto_trans o)) /\
  Forall2
    (fun (p : Sk1 * Ty)
         (q : Sk1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj) =>
       fst q = fst p /\
       exists v, Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = Some v /\
         Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
           = Spec.base_translate.tr_ok (snd q))
    (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres (sto_src o)))
    (Spec.base_transform.tf_sks (sto_trans o)).
Proof.
  intro H. unfold sigma_trans in H. revert H.
  destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
       o1 d1 fuel1 M (Spec.base_transform.tf_src h)) as [s1|w1] eqn:E1; cbn.
  - destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
       Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
       o2 d2 fuel2 M (Spec.base_transform.tf_dst h)) as [s2|w2] eqn:E2; cbn.
    + destruct (st_map (sigma_trans_gen V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h)
          (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres s1))) as [gs|e3] eqn:Eg; cbn.
      * destruct (st_map (sigma_trans_sk V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h)
          (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres s1))) as [ss|e4] eqn:Es; cbn.
        -- intro H. inversion H; subst. cbn.
           split; [first [reflexivity | first [reflexivity | exact E1]] | split; [first [reflexivity | exact E2] | split; [reflexivity | split; [reflexivity | split]]]].
           ++ exact (proj1 (sgtr_map_gen_iff _ _ _ _ _ _ _ _) Eg).
           ++ exact (proj1 (sgtr_map_sk_iff _ _ _ _ _ _ _ _) Es).
        -- intro H. discriminate H.
      * intro H. discriminate H.
    + intro H. discriminate H.
  - intro H. discriminate H.
Qed.


(* ================================================================== *)
(* The six claims of Spec/sigma_trans.v.                              *)
(* ================================================================== *)

Lemma sigma_trans_ok_iff_proof : sigma_trans_ok_iff.
Proof.
  unfold sigma_trans_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h o.
  split.
  - intro H. apply sgtr_ok_fwd. exact H.
  - intros [H1 [H2 [H3 [H4 [H5 H6]]]]].
    unfold sigma_trans. rewrite H1, H2. cbn.
    rewrite (proj2 (sgtr_map_gen_iff V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h _ _) H5).
    cbn.
    rewrite (proj2 (sgtr_map_sk_iff V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h _ _) H6).
    cbn.
    destruct o as [s d [P1 P2 gs ss]]. cbn in *. subst P1 P2. reflexivity.
Qed.

Lemma sigma_trans_src_stop_iff_proof : sigma_trans_src_stop_iff.
Proof.
  unfold sigma_trans_src_stop_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h w.
  split.
  - intro H. apply sgtr_stop_shape in H.
    destruct H as [[w0 [Ee Hw]] | [[w0 [Ee _]] | [s1 [s2 [E1 [E2 Hor]]]]]].
    + injection Ee as Ew. subst w0. exact Hw.
    + discriminate Ee.
    + destruct Hor as [[a [Ha Ga]] | [a [Ha Ga]]].
      * destruct (sgtr_gen_stop _ _ _ _ _ _ _ _ Ga) as [[_ Ee'] | [v [te [_ [_ Ee']]]]]; discriminate Ee'.
      * destruct (sgtr_sk_stop _ _ _ _ _ _ _ _ Ga) as [[_ Ee'] | [v [te [_ [_ Ee']]]]]; discriminate Ee'.
  - intro H. unfold sigma_trans. rewrite H. reflexivity.
Qed.

Lemma sigma_trans_dst_stop_iff_proof : sigma_trans_dst_stop_iff.
Proof.
  unfold sigma_trans_dst_stop_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h w.
  split.
  - intro H. apply sgtr_stop_shape in H.
    destruct H as [[w0 [Ee _]] | [[w0 [Ee [Hs Hd]]] | [s1 [s2 [E1 [E2 Hor]]]]]].
    + discriminate Ee.
    + injection Ee as Ew. subst w0. exact (conj Hs Hd).
    + destruct Hor as [[a [Ha Ga]] | [a [Ha Ga]]].
      * destruct (sgtr_gen_stop _ _ _ _ _ _ _ _ Ga) as [[_ Ee'] | [v [te [_ [_ Ee']]]]]; discriminate Ee'.
      * destruct (sgtr_sk_stop _ _ _ _ _ _ _ _ Ga) as [[_ Ee'] | [v [te [_ [_ Ee']]]]]; discriminate Ee'.
  - intros [[s1 Hs] Hd]. unfold sigma_trans. rewrite Hs. cbn. rewrite Hd. reflexivity.
Qed.

Lemma sigma_trans_gen_img_proof : sigma_trans_gen_img.
Proof.
  unfold sigma_trans_gen_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h o g Hok Hin.
  apply sgtr_ok_fwd in Hok. destruct Hok as [Hs [Hd [Ht1 [Ht2 [Hg _]]]]].
  apply sgtr_pres_of_ok in Hs. apply sgtr_pres_names in Hs. destruct Hs as [Hn _].
  rewrite <- Hn in Hin. apply in_map_iff in Hin. destruct Hin as [q [Hq Hqin]].
  destruct (sgtr_forall2_in_l _ _ _ Hg q Hqin) as [q' [Hq' Hr]].
  destruct Hr as [Hfq [v [Hv Hm]]].
  exists v. exists (snd q'). split; [| split].
  - rewrite <- Hq. exact Hv.
  - exact Hm.
  - unfold Spec.base_transform.tf_gen_img. apply sgtr_assoc_first.
    + intros q0 Hq0 Hk0.
      destruct (sgtr_forall2_in_r _ _ _ Hg q0 Hq0) as [p [Hp Hr0]].
      destruct Hr0 as [Hfp [v0 [Hv0 Hm0]]].
      assert (Hpg : fst p = g) by (rewrite <- Hfp; exact Hk0).
      rewrite Hpg in Hv0. rewrite Hq in Hv.
      rewrite Hv in Hv0. injection Hv0 as E.
      rewrite <- E in Hm0. rewrite Hm in Hm0. injection Hm0 as Es. exact (eq_sym Es).
    + exists q'. split; [exact Hq' | exact (eq_trans Hfq Hq)].
Qed.

Lemma sigma_trans_sk_img_proof : sigma_trans_sk_img.
Proof.
  unfold sigma_trans_sk_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h o s Hok Hin.
  apply sgtr_ok_fwd in Hok. destruct Hok as [Hs [Hd [Ht1 [Ht2 [_ Hsk]]]]].
  apply sgtr_pres_of_ok in Hs. apply sgtr_pres_names in Hs. destruct Hs as [_ Hk].
  rewrite <- Hk in Hin. apply in_map_iff in Hin. destruct Hin as [q [Hq Hqin]].
  destruct (sgtr_forall2_in_l _ _ _ Hsk q Hqin) as [q' [Hq' Hr]].
  destruct Hr as [Hfq [v [Hv Hm]]].
  exists v. exists (snd q'). split; [| split].
  - rewrite <- Hq. exact Hv.
  - exact Hm.
  - unfold Spec.base_transform.tf_sk_img. apply sgtr_assoc_first.
    + intros q0 Hq0 Hk0.
      destruct (sgtr_forall2_in_r _ _ _ Hsk q0 Hq0) as [p [Hp Hr0]].
      destruct Hr0 as [Hfp [v0 [Hv0 Hm0]]].
      assert (Hpg : fst p = s) by (rewrite <- Hfp; exact Hk0).
      rewrite Hpg in Hv0. rewrite Hq in Hv.
      rewrite Hv in Hv0. injection Hv0 as E.
      rewrite <- E in Hm0. rewrite Hm in Hm0. injection Hm0 as Es. exact (eq_sym Es).
    + exists q'. split; [exact Hq' | exact (eq_trans Hfq Hq)].
Qed.

Lemma sigma_trans_error_true_proof : sigma_trans_error_true.
Proof.
  unfold sigma_trans_error_true.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h e H.
  apply sgtr_stop_shape in H.
  destruct H as [[w0 [Ee _]] | [[w0 [Ee _]] | [s1 [s2 [E1 [E2 Hor]]]]]].
  - subst e. cbn. exact I.
  - subst e. cbn. exact I.
  - apply sgtr_pres_of_ok in E1. apply sgtr_pres_names in E1. destruct E1 as [Hn Hk].
    destruct Hor as [[a [Ha Ga]] | [a [Ha Ga]]].
    + assert (Hin : In (fst a) (map fst (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h))))
        by (rewrite <- Hn; apply in_map; exact Ha).
      destruct (sgtr_gen_stop _ _ _ _ _ _ _ _ Ga) as [[Hnone Ee] | [v [te [Hv [Hm Ee]]]]].
      * subst e. cbn. split; [exact Hin | exact Hnone].
      * subst e. cbn. split; [exact Hin | exists v; split; [exact Hv | exact Hm]].
    + assert (Hin : In (fst a) (map fst (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h))))
        by (rewrite <- Hk; apply in_map; exact Ha).
      destruct (sgtr_sk_stop _ _ _ _ _ _ _ _ Ga) as [[Hnone Ee] | [v [te [Hv [Hm Ee]]]]].
      * subst e. cbn. split; [exact Hin | exact Hnone].
      * subst e. cbn. split; [exact Hin | exists v; split; [exact Hv | exact Hm]].
Qed.

Print Assumptions sigma_trans_ok_iff_proof.
Print Assumptions sigma_trans_src_stop_iff_proof.
Print Assumptions sigma_trans_dst_stop_iff_proof.
Print Assumptions sigma_trans_gen_img_proof.
Print Assumptions sigma_trans_sk_img_proof.
Print Assumptions sigma_trans_error_true_proof.
