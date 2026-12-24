(* Proofs for piece sigma-pres. Statements: Spec/sigma_pres.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas come first: the generator and equation lists are
   characterised by Forall2 (both directions), and the error answer is
   traced back to the entry that failed. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.sigma_pres.

(* ------------------------------------------------------------------ *)
(* Generators.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma sigma_gens_fwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  forall (l : list (Gen * En1)) (l' : list (Gen * En2)),
    sigma_gens (Sk := Sk) En1_eq_dec M l = inl l' ->
    Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
        fst p' = fst p /\ map_en_img En1_eq_dec M (snd p) = Some (snd p')) l l'.
Proof.
  induction l as [|[g e] l IH]; intros l' H; simpl in H.
  - injection H as <-. constructor.
  - case_eq (map_en_img En1_eq_dec M e); [intros e' He | intros He];
      rewrite He in H; simpl in H.
    + case_eq (sigma_gens (Sk := Sk) En1_eq_dec M l); [intros gs Hs | intros err Hs];
        rewrite Hs in H; simpl in H.
      * injection H as <-. constructor.
        -- simpl. split; [reflexivity | exact He].
        -- exact (IH gs Hs).
      * discriminate H.
    + discriminate H.
Qed.

Lemma sigma_gens_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  forall (l : list (Gen * En1)) (l' : list (Gen * En2)),
    Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
        fst p' = fst p /\ map_en_img En1_eq_dec M (snd p) = Some (snd p')) l l' ->
    sigma_gens (Sk := Sk) En1_eq_dec M l = inl l'.
Proof.
  intros l l' Ht. induction Ht as [|[g e] [g' e'] l1 l2 Hxy Ht IH].
  - reflexivity.
  - destruct Hxy as [Hg He]. cbn in Hg, He. subst g'.
    cbn [sigma_gens]. rewrite He, IH. reflexivity.
Qed.

Lemma sigma_gens_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  forall (l : list (Gen * En1)) (err : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj),
    sigma_gens (Sk := Sk) En1_eq_dec M l = inr err ->
    exists g en, err = se_no_en_image g en /\ In (g, en) l /\
                 map_en_img En1_eq_dec M en = None.
Proof.
  induction l as [|[g e] l IH]; intros err H; simpl in H.
  - discriminate H.
  - case_eq (map_en_img En1_eq_dec M e); [intros e' He | intros He];
      rewrite He in H; simpl in H.
    + case_eq (sigma_gens (Sk := Sk) En1_eq_dec M l); [intros gs Hs | intros err' Hs];
        rewrite Hs in H; simpl in H.
      * discriminate H.
      * injection H as Heq. rewrite <- Heq.
        destruct (IH err' Hs) as [g' [en [E [Hin Hn]]]].
        exists g', en. split; [exact E | split; [right; exact Hin | exact Hn]].
    + injection H as Heq. rewrite <- Heq.
      exists g, e. split; [reflexivity | split; [left; reflexivity | exact He]].
Qed.

(* ------------------------------------------------------------------ *)
(* Equations.                                                          *)
(* ------------------------------------------------------------------ *)

Lemma sigma_eq_fwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
  (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) :
  sigma_eq V_eq_dec Fk1_eq_dec Att1_eq_dec M q = inl q' ->
  map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
  map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_ok (ieq_rhs q').
Proof.
  unfold sigma_eq. intro H.
  case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q));
    [intros a Ha | intros te Ha]; rewrite Ha in H; simpl in H.
  - case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q));
      [intros b Hb | intros te Hb]; rewrite Hb in H; simpl in H.
    + injection H as <-. split; reflexivity.
    + discriminate H.
  - discriminate H.
Qed.

Lemma sigma_eq_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
  (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) :
  map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_ok (ieq_lhs q') ->
  map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_ok (ieq_rhs q') ->
  sigma_eq V_eq_dec Fk1_eq_dec Att1_eq_dec M q = inl q'.
Proof.
  intros Hl Hr. unfold sigma_eq. rewrite Hl. simpl. rewrite Hr.
  destruct q'. reflexivity.
Qed.

Lemma sigma_eq_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
  (err : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj) :
  sigma_eq V_eq_dec Fk1_eq_dec Att1_eq_dec M q = inr err ->
  (exists te, err = se_eq_lhs q te /\
     map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_err te) \/
  (exists te, err = se_eq_rhs q te /\
     map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_err te).
Proof.
  unfold sigma_eq. intro H.
  case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q));
    [intros a Ha | intros te Ha]; rewrite Ha in H; simpl in H.
  - case_eq (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q));
      [intros b Hb | intros te Hb]; rewrite Hb in H; simpl in H.
    + discriminate H.
    + injection H as Heq. right. exists te. split; [symmetry; exact Heq | reflexivity].
  - injection H as Heq. left. exists te. split; [symmetry; exact Heq | reflexivity].
Qed.

Lemma sigma_eqs_fwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  forall (l : list (inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj))
         (l' : list (inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj)),
    sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inl l' ->
    Forall2 (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
                 (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q)
            = tr_ok (ieq_lhs q') /\
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q)
            = tr_ok (ieq_rhs q')) l l'.
Proof.
  induction l as [|q l IH]; intros l' H; simpl in H.
  - injection H as <-. constructor.
  - case_eq (sigma_eq V_eq_dec Fk1_eq_dec Att1_eq_dec M q);
      [intros q0 Hq | intros err Hq]; rewrite Hq in H; simpl in H.
    + case_eq (sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M l);
        [intros qs Hs | intros err Hs]; rewrite Hs in H; simpl in H.
      * injection H as <-. constructor.
        -- exact (sigma_eq_fwd V_eq_dec Fk1_eq_dec Att1_eq_dec M q q0 Hq).
        -- exact (IH qs Hs).
      * discriminate H.
    + discriminate H.
Qed.

Lemma sigma_eqs_bwd {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  forall (l : list (inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj))
         (l' : list (inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj)),
    Forall2 (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
                 (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q)
            = tr_ok (ieq_lhs q') /\
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q)
            = tr_ok (ieq_rhs q')) l l' ->
    sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inl l'.
Proof.
  intros l l' Ht. induction Ht as [|q q' l1 l2 Hqq Ht IH].
  - reflexivity.
  - destruct Hqq as [Hl Hr]. simpl.
    rewrite (sigma_eq_bwd V_eq_dec Fk1_eq_dec Att1_eq_dec M q q' Hl Hr).
    rewrite IH. reflexivity.
Qed.

Lemma sigma_eqs_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
  forall (l : list (inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj))
         (err : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj),
    sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inr err ->
    exists q, In q l /\
      ((exists te, err = se_eq_lhs q te /\
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_err te) \/
       (exists te, err = se_eq_rhs q te /\
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_err te)).
Proof.
  induction l as [|q l IH]; intros err H; simpl in H.
  - discriminate H.
  - case_eq (sigma_eq V_eq_dec Fk1_eq_dec Att1_eq_dec M q);
      [intros q' Hq | intros err' Hq]; rewrite Hq in H; simpl in H.
    + case_eq (sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M l);
        [intros qs Hs | intros err'' Hs]; rewrite Hs in H; simpl in H.
      * discriminate H.
      * injection H as Heq. rewrite <- Heq.
        destruct (IH err'' Hs) as [q0 [Hin Hc]].
        exists q0. split; [right; exact Hin | exact Hc].
    + injection H as Heq. rewrite <- Heq.
      destruct (sigma_eq_err V_eq_dec Fk1_eq_dec Att1_eq_dec M q err' Hq) as [Hc | Hc].
      * exists q. split; [left; reflexivity | left; exact Hc].
      * exists q. split; [left; reflexivity | right; exact Hc].
Qed.

(* ------------------------------------------------------------------ *)
(* The two statements.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma sigma_pres_ok_iff_proof : sigma_pres_ok_iff.
Proof.
  unfold sigma_pres_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J.
  unfold sigma_pres.
  split.
  - intro H.
    case_eq (sigma_gens (Sk := Sk) En1_eq_dec M (inst_gens I));
      [intros gs Hg | intros err Hg]; rewrite Hg in H; simpl in H.
    + case_eq (sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M (inst_eqs I));
        [intros qs He | intros err He]; rewrite He in H; simpl in H.
      * injection H as <-.
        cbn [inst_sch inst_sks inst_gens inst_eqs].
        split; [reflexivity | ].
        split; [reflexivity | ].
        split.
        -- exact (sigma_gens_fwd (Sk := Sk) En1_eq_dec M _ _ Hg).
        -- exact (sigma_eqs_fwd V_eq_dec Fk1_eq_dec Att1_eq_dec M _ _ He).
      * discriminate H.
    + discriminate H.
  - intros [Hs [Hk [Hg He]]].
    destruct J as [Js Jg Jk Je].
    cbn [inst_sch inst_sks inst_gens inst_eqs] in *.
    subst Js Jk.
    rewrite (sigma_gens_bwd (Sk := Sk) En1_eq_dec M _ _ Hg).
    rewrite (sigma_eqs_bwd V_eq_dec Fk1_eq_dec Att1_eq_dec M _ _ He).
    reflexivity.
Qed.

Lemma sigma_pres_error_true_proof : sigma_pres_error_true.
Proof.
  unfold sigma_pres_error_true.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I e.
  unfold sigma_pres.
  intro H.
  case_eq (sigma_gens (Sk := Sk) En1_eq_dec M (inst_gens I));
    [intros gs Hg | intros err Hg]; rewrite Hg in H; simpl in H.
  - case_eq (sigma_eqs V_eq_dec Fk1_eq_dec Att1_eq_dec M (inst_eqs I));
      [intros qs He | intros err He]; rewrite He in H; simpl in H.
    + discriminate H.
    + injection H as Heq. subst e.
      destruct (sigma_eqs_err V_eq_dec Fk1_eq_dec Att1_eq_dec M (inst_eqs I) err He)
        as [q [Hin [[te [E Ht]] | [te [E Ht]]]]];
        subst err; simpl; exact (conj Hin Ht).
  - injection H as Heq. subst e.
    destruct (sigma_gens_err (Sk := Sk) En1_eq_dec M (inst_gens I) err Hg)
      as [g [en [E [Hin Hn]]]].
    subst err; simpl; exact (conj Hin Hn).
Qed.

Print Assumptions sigma_pres_ok_iff_proof.
Print Assumptions sigma_pres_error_true_proof.
