(* Proofs for piece pi-trans-check. Statements: Spec/pi_trans_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix ptc_) are above the proofs. Reuses the proved
   lemmas of Proofs.base_transform_shape (bt_) and Proofs.sigma_trans_check
   (sct_). No axioms. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_transform Spec.base_transform_shape
  Spec.base_decide Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.pi_trans Spec.sigma_trans_check Spec.pi_trans_check.
From CqlCoq Require Import Proofs.base_transform_shape Proofs.sigma_trans_check.

(* ------------------------------------------------------------------ *)
(* Checks 1 and 2.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma ptc_correct : pi_trans_check_correct.
Proof.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    XM XH M h.
  cbv zeta.
  unfold pi_trans_check.
  destruct (Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
              OV_eq_dec NM_eq_dec RT_eq_dec XH XM) eqn:E1.
  - pose proof (proj1 (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec
                  OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XH XM) E1) as HP.
    destruct (Spec.sigma_trans_check.schema_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
                Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                (Spec.base_mapping.map_src M)) eqn:E2.
    + pose proof (proj1 (sct_schema_equalsb_correct V Ty En1 Sym Fk1 Att1 Obj V_eq_dec
                  Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                  (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                  (Spec.base_mapping.map_src M)) E2) as HQ.
      simpl.
      split.
      * split.
        -- intros _. split; assumption.
        -- intros _. reflexivity.
      * split.
        -- intros d x. split.
           ++ discriminate.
           ++ intros [NP _]. exfalso. exact (NP HP).
        -- intros s x. split.
           ++ discriminate.
           ++ intros [_ [NQ _]]. exfalso. exact (NQ HQ).
    + assert (NQ : ~ Spec.sigma_trans_check.schema_equals
                       (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                       (Spec.base_mapping.map_src M)).
      { intro HQ.
        pose proof (proj2 (sct_schema_equalsb_correct V Ty En1 Sym Fk1 Att1 Obj V_eq_dec
                  Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
                  (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                  (Spec.base_mapping.map_src M)) HQ) as H'.
        rewrite H' in E2. discriminate. }
      simpl.
      split.
      * split.
        -- discriminate.
        -- intros [_ HQ']. exfalso. exact (NQ HQ').
      * split.
        -- intros d x. split.
           ++ discriminate.
           ++ intros [NP _]. exfalso. exact (NP HP).
        -- intros s x. split.
           ++ intro H. inversion H; subst. split; [exact HP | split; [exact NQ | split; reflexivity]].
           ++ intros [_ [_ [Hs Hx']]]. subst. reflexivity.
  - assert (NP : ~ Spec.base_transform_shape.sch_xp_same XH XM).
    { intro HP.
      pose proof (proj2 (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec
                  OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec XH XM) HP) as H'.
      rewrite H' in E1. discriminate. }
    simpl.
    split.
    + split.
      * discriminate.
      * intros [HP' _]. exfalso. exact (NP HP').
    + split.
      * intros d x. split.
        -- intro H. inversion H; subst. split; [exact NP | split; reflexivity].
        -- intros [_ [Hd Hx']]. subst. reflexivity.
      * intros s x. split.
        -- discriminate.
        -- intros [HP' _]. exfalso. exact (NP HP').
Qed.

Definition pi_trans_check_correct_proof : pi_trans_check_correct :=
  ptc_correct.

(* ------------------------------------------------------------------ *)
(* Check 1 and 2 read only h's source instance.                        *)
(* ------------------------------------------------------------------ *)

Lemma ptc_src_only : pi_trans_check_src_only.
Proof.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
    XM XH M h h' Hsrc.
  unfold pi_trans_check.
  rewrite Hsrc.
  reflexivity.
Qed.

Definition pi_trans_check_src_only_proof : pi_trans_check_src_only :=
  ptc_src_only.

(* ------------------------------------------------------------------ *)
(* pi_trans_checked: checks 1 and 2, then pi_trans, then check 3.      *)
(* ------------------------------------------------------------------ *)

Lemma ptc_checked_spec : pi_trans_checked_spec.
Proof.
  intros TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls
    java_tys obj_test cls_enum
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
    Obj_eq_dec dI1 dI2 dY fuel size XM XH M h.
  cbv zeta.
  unfold pi_trans_checked.
  destruct (pi_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
              RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Obj_eq_dec XM XH M h) as [|d x|s x] eqn:Ec.
  - destruct (Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec dI1 dI2 dY fuel size M h)
             as [o|w] eqn:Es.
    + (* pi_trans finished with o: check 3 on o *)
      destruct (pi_trans_valid V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                  Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec
                  dI1 dI2 fuel h o) as [|e] eqn:Ev.
      * simpl. split.
        -- intros o'. split.
           ++ intro H. injection H as Ho. subst o'.
              split; [reflexivity | split; [reflexivity | exact Ev]].
           ++ intros [_ [H1 H2]]. injection H1 as Ho. subst o'. reflexivity.
        -- split.
           ++ intros o' e'. split.
              ** intro H. discriminate H.
              ** intros [_ [H1 H2]]. injection H1 as Ho. subst o'.
                 rewrite Ev in H2. discriminate H2.
           ++ split.
              ** intros w'. split; [intro H; discriminate H | intros [_ H]; discriminate H].
              ** split.
                 --- intros d' x'. split; [intro H; discriminate H | intro H; discriminate H].
                 --- intros S' x'. split; [intro H; discriminate H | intro H; discriminate H].
      * simpl. split.
        -- intros o'. split.
           ++ intro H. discriminate H.
           ++ intros [_ [H1 H2]]. injection H1 as Ho. subst o'.
              rewrite Ev in H2. discriminate H2.
        -- split.
           ++ intros o' e'. split.
              ** intro H. injection H as Ho e'0. subst o' e'.
                 split; [reflexivity | split; [reflexivity | exact Ev]].
              ** intros [_ [H1 H2]]. injection H1 as Ho. subst o'.
                 rewrite Ev in H2. injection H2 as He. subst e'. reflexivity.
           ++ split.
              ** intros w'. split; [intro H; discriminate H | intros [_ H]; discriminate H].
              ** split.
                 --- intros d' x'. split; [intro H; discriminate H | intro H; discriminate H].
                 --- intros S' x'. split; [intro H; discriminate H | intro H; discriminate H].
    + (* pi_trans stopped *)
      simpl. split.
      * intros o'. split.
        -- intro H. discriminate H.
        -- intros [_ [H _]]. discriminate H.
      * split.
        -- intros o' e'. split.
           ++ intro H. discriminate H.
           ++ intros [_ [H _]]. discriminate H.
        -- split.
           ++ intros w'. split.
              ** intro H. injection H as Hw. subst w'. split; reflexivity.
              ** intros [_ H]. injection H as Hw. subst w'. reflexivity.
           ++ split.
              ** intros d' x'. split; [intro H; discriminate H | intro H; discriminate H].
              ** intros S' x'. split; [intro H; discriminate H | intro H; discriminate H].
  - (* refused at typing *)
    simpl. split.
    + intros o. split; [intro H; discriminate H | intros [H _]; discriminate H].
    + split.
      * intros o e. split; [intro H; discriminate H | intros [H _]; discriminate H].
      * split.
        -- intros w. split; [intro H; discriminate H | intros [H _]; discriminate H].
        -- split.
           ++ intros d' x'. split.
              ** intro H. injection H as Hd Hx. subst d' x'. reflexivity.
              ** intro H. injection H as Hd Hx. subst d' x'. reflexivity.
           ++ intros S' x'. split; [intro H; discriminate H | intro H; discriminate H].
  - (* refused at evaluation *)
    simpl. split.
    + intros o. split; [intro H; discriminate H | intros [H _]; discriminate H].
    + split.
      * intros o e. split; [intro H; discriminate H | intros [H _]; discriminate H].
      * split.
        -- intros w. split; [intro H; discriminate H | intros [H _]; discriminate H].
        -- split.
           ++ intros d' x'. split; [intro H; discriminate H | intro H; discriminate H].
           ++ intros S' x'. split.
              ** intro H. injection H as Hs Hx. subst S' x'. reflexivity.
              ** intro H. injection H as Hs Hx. subst S' x'. reflexivity.
Qed.

Definition pi_trans_checked_spec_proof : pi_trans_checked_spec :=
  ptc_checked_spec.

(* ================================================================== *)
(* Check 3: pi_trans_valid_ok_iff and pi_trans_valid_refusals.         *)
(* ================================================================== *)

Set Warnings "-notation-for-abbreviation".
From CqlCoq Require Proofs.base_term.

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---------------- generic list facts ---------------- *)

Lemma ptc_first_none {A E : Type} (f : A -> option E) (l : list A) :
  ptv_first f l = None <-> forall a, In a l -> f a = None.
Proof.
  induction l as [|a l IH]; simpl.
  - split; [intros _ a [] | reflexivity].
  - destruct (f a) eqn:Hfa.
    + split; [discriminate |].
      intro H. specialize (H a (or_introl eq_refl)). congruence.
    + rewrite IH. split.
      * intros H b [<-|Hb]; [exact Hfa | apply H; exact Hb].
      * intros H b Hb. apply H. right. exact Hb.
Qed.

Lemma ptc_first_some {A E : Type} (f : A -> option E) (l : list A) (e : E) :
  ptv_first f l = Some e -> exists a, In a l /\ f a = Some e.
Proof.
  induction l as [|a l IH]; simpl; [discriminate |].
  destruct (f a) eqn:Hfa; intro H.
  - injection H as <-. exists a. split; [left; reflexivity | exact Hfa].
  - destruct (IH H) as [b [Hb Hf]]. exists b. split; [right; exact Hb | exact Hf].
Qed.

Lemma ptc_map_inl {A B E : Type} (f : A -> B + E) (l : list A) (bs : list B) :
  ptv_map f l = inl bs -> Forall2 (fun a b => f a = inl b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; simpl; intros bs H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|e] eqn:Ef; [|discriminate].
    destruct (ptv_map f l) as [bs'|e] eqn:Em; [|discriminate].
    injection H as <-. constructor; [exact Ef | apply IH; reflexivity].
Qed.

Lemma ptc_map_inr {A B E : Type} (f : A -> B + E) (l : list A) (e : E) :
  ptv_map f l = inr e -> exists a, In a l /\ f a = inr e.
Proof.
  induction l as [|a l IH]; simpl; intro H; [discriminate |].
  destruct (f a) as [b|e0] eqn:Ef.
  - destruct (ptv_map f l) as [bs'|e1] eqn:Em; [discriminate |].
    injection H as <-. destruct (IH eq_refl) as [c [Hc Hf]].
    exists c. split; [right; exact Hc | exact Hf].
  - injection H as <-. exists a. split; [left; reflexivity | exact Ef].
Qed.

Lemma ptc_map_ex {A B E : Type} (f : A -> B + E) (l : list A) :
  (forall a, In a l -> exists b, f a = inl b) ->
  exists bs, ptv_map f l = inl bs.
Proof.
  induction l as [|a l IH]; simpl; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb]. rewrite Hb.
    destruct (IH (fun c Hc => H c (or_intror Hc))) as [bs Hbs]. rewrite Hbs.
    exists (b :: bs). reflexivity.
Qed.

Lemma ptc_F2_in_l {A B : Type} (R : A -> B -> Prop) (l : list A) (bs : list B) :
  Forall2 R l bs -> forall a, In a l -> exists b, In b bs /\ R a b.
Proof.
  induction 1 as [|x y l bs Rxy _ IH]; intros a Ha; simpl in Ha; [contradiction |].
  destruct Ha as [<-|Ha].
  - exists y. split; [left; reflexivity | exact Rxy].
  - destruct (IH a Ha) as [b [Hb Rb]]. exists b. split; [right; exact Hb | exact Rb].
Qed.

Lemma ptc_F2_in_r {A B : Type} (R : A -> B -> Prop) (l : list A) (bs : list B) :
  Forall2 R l bs -> forall b, In b bs -> exists a, In a l /\ R a b.
Proof.
  induction 1 as [|x y l bs Rxy _ IH]; intros b Hb; simpl in Hb; [contradiction |].
  destruct Hb as [<-|Hb].
  - exists x. split; [left; reflexivity | exact Rxy].
  - destruct (IH b Hb) as [a [Ha Ra]]. exists a. split; [right; exact Ha | exact Ra].
Qed.

(* ---------------- failure of ptv_subst ---------------- *)

Section PtcSl.
  Variables V Ty Sym G1 G2 Obj E : Type.
  Variable psi : G1 -> Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set
                  G2 Obj + E.

  Fixpoint ptc_sl
    (ts : list (Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G1 Obj))
    : list (Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G2 Obj) + E :=
  match ts with
  | [] => inl []
  | u :: us =>
      match ptv_subst psi u with
      | inr e => inr e
      | inl u' =>
          match ptc_sl us with
          | inr e => inr e
          | inl us' => inl (u' :: us')
          end
      end
  end.
End PtcSl.
Arguments ptc_sl {V Ty Sym G1 G2 Obj E} psi ts.

Lemma ptc_sl_err {V Ty Sym G1 G2 Obj E : Type}
    (psi : G1 -> Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set
                  G2 Obj + E)
    (ls : list (Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G1 Obj))
    (e : E) :
  Forall (fun t => forall e, ptv_subst psi t = inr e -> exists y, psi y = inr e) ls ->
  ptc_sl psi ls = inr e -> exists y, psi y = inr e.
Proof.
  revert e.
  induction ls as [|a ls IH]; simpl; intros e HF H; [discriminate |].
  inversion HF as [|a' l' Ha Hl]; subst.
  destruct (ptv_subst psi a) as [u'|e1] eqn:Ea.
  - destruct (ptc_sl psi ls) as [us'|e2] eqn:El; [discriminate |].
    injection H as <-. exact (IH _ Hl eq_refl).
  - injection H as <-. exact (Ha _ eq_refl).
Qed.

Lemma ptc_subst_err {V Ty Sym G1 G2 Obj E : Type}
    (psi : G1 -> Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set
                  G2 Obj + E)
    (t : Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G1 Obj)
    (e : E) :
  ptv_subst psi t = inr e -> exists y, psi y = inr e.
Proof.
  revert e.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
            Empty_set G1 Obj
            (fun t => forall e, ptv_subst psi t = inr e -> exists y, psi y = inr e)
            _ _ _ _ _ _ _ t).
  - intros x e H. discriminate H.
  - intros f args IH e H.
    change (match ptc_sl psi args with
            | inr e0 => inr e0
            | inl args' => inl (Spec.base_term.t_sym f args')
            end = inr e) in H.
    destruct (ptc_sl psi args) as [as'|e0] eqn:Es; [discriminate H |].
    injection H as <-. exact (ptc_sl_err psi args e0 IH Es).
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s e H. exists s. exact H.
  - intros o ty e H. discriminate H.
Qed.


Lemma ptc_in_concat {A : Type} (q : A) (b : list A) (L : list (list A)) :
  In b L -> In q b -> In q (concat L).
Proof.
  induction L as [|c L IH]; simpl; [intros [] |].
  intros [<-|Hb] Hq; apply in_or_app; [left; exact Hq | right; exact (IH Hb Hq)].
Qed.

Lemma ptc_concat_in {A : Type} (q : A) (L : list (list A)) :
  In q (concat L) -> exists b, In b L /\ In q b.
Proof.
  induction L as [|c L IH]; simpl; [intros [] |].
  intro H. apply in_app_or in H as [H|H].
  - exists c. split; [left; reflexivity | exact H].
  - destruct (IH H) as [b [Hb Hq]]. exists b. split; [right; exact Hb | exact Hq].
Qed.


Section PiTransValidProof.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation out :=
    (Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tab1 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tab2 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation alg1 := (Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation trS :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation dp2 :=
    (Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ttm1 := (Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation tm1 := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation err :=
    (pi_trans_valid_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation teq :=
    (ptv_teq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

  Local Abbreviation img := (ptv_img En2_eq_dec).
  Local Abbreviation srcfks := (ptv_src_fks En2_eq_dec).
  Local Abbreviation srcatts := (ptv_src_atts En2_eq_dec).
  Local Abbreviation dstfk := (ptv_dst_fk En2_eq_dec Fk2_eq_dec).
  Local Abbreviation dstatt := (ptv_dst_att En2_eq_dec Att2_eq_dec).
  Local Abbreviation psi_ := (@ptv_psi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation rowfk := (ptv_row_fk En2_eq_dec).
  Local Abbreviation rowatt :=
    (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation roweqs :=
    (ptv_row_eqs Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation talgeq :=
    (@ptv_talg_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec).
  Local Abbreviation teqs_ :=
    (ptv_teqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec).
  Local Abbreviation teqchk :=
    (ptv_teq_check Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec).
  Local Abbreviation sides_ :=
    (ptv_sides Fk1_eq_dec En2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation failure_ :=
    (ptv_failure Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
       Sk1_eq_dec Gen2_eq_dec).
  Local Abbreviation tables_ :=
    (pi_trans_valid_tables V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
       Obj_eq_dec).
  Local Abbreviation respects_ :=
    (pi_trans_respects V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
       Obj_eq_dec).
  Local Abbreviation tx1 := (Spec.base_talg.trans_x Fk1_eq_dec Gen1_eq_dec).
  Local Abbreviation tx2 := (Spec.base_talg.trans_x Fk1_eq_dec Gen2_eq_dec).
  Local Abbreviation eqb_ :=
    (Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
       Sk1_eq_dec Obj_eq_dec).

  Variable T1 : tab1.
  Variable A1 : alg1.
  Variable T2 : tab2.
  Variable h : trS.
  Variable dp : dp2.
  Variable o : out.

  (* ---- psi ---- *)

  Lemma ptc_psi_err (y : Spec.base_talg.talg_gen Sk1 Att1) (e : err) :
    psi_ T1 T2 h y = inr e ->
    (exists x, e = pve_sk_no_repr y x)
    \/ (exists m, e = pve_sk_no_trans y m)
    \/ (exists w, e = pve_sk_no_into y w).
  Proof.
    intro H. unfold ptv_psi in H. cbv beta iota zeta in H.
    destruct y as [s | [x a]].
    - destruct (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h
                  (Spec.base_term.t_sk s)) as [u2|m] eqn:Ea.
      + destruct (tx2 T2 u2) as [r|w]; [discriminate H |].
        injection H as <-. right. right. eexists. reflexivity.
      + injection H as <-. right. left. eexists. reflexivity.
    - destruct (Spec.base_saturate.sat_repr T1 x) as [q|].
      + destruct (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h
                    (Spec.base_term.t_att a q)) as [u2|m] eqn:Ea.
        * destruct (tx2 T2 u2) as [r|w]; [discriminate H |].
          injection H as <-. right. right. eexists. reflexivity.
        * injection H as <-. right. left. eexists. reflexivity.
      + injection H as <-. left. eexists. reflexivity.
  Qed.

  Lemma ptc_psi_fail (y : Spec.base_talg.talg_gen Sk1 Att1) (e : err) :
    psi_ T1 T2 h y = inr e -> failure_ T1 A1 T2 h dp o e.
  Proof.
    intro H. destruct (ptc_psi_err y e H) as [[x ->]|[[m ->]|[w ->]]];
      exact H.
  Qed.

  Lemma ptc_subst_fail (u : Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj) (e : err) :
    ptv_subst (psi_ T1 T2 h) u = inr e -> failure_ T1 A1 T2 h dp o e.
  Proof.
    intro H. destruct (ptc_subst_err _ _ _ H) as [y Hy].
    exact (ptc_psi_fail y e Hy).
  Qed.

  (* ---- foreign key equations ---- *)

  Lemma ptc_rowfk_inl (x : En2 * nat) (fz : Fk2 * (En2 * nat)) (q : teq) :
    rowfk o x fz = inl q ->
    exists y want, img o x = Some y /\ img o (snd fz) = Some want
                   /\ q = pte_fk (fst x) (snd x) (fst fz) y want.
  Proof.
    intro H. unfold ptv_row_fk in H. cbv zeta in H.
    destruct (img o x) as [y|] eqn:Ex; [|discriminate].
    destruct (img o (snd fz)) as [w|] eqn:Ez; [|discriminate].
    injection H as <-. exists y, w. repeat split; first [reflexivity | assumption].
  Qed.

  Lemma ptc_rowfk_inr (x : En2 * nat) (fz : Fk2 * (En2 * nat)) (e : err) :
    rowfk o x fz = inr e ->
    (img o x = None /\ e = pve_no_image (fst x) (snd x))
    \/ (exists y, img o x = Some y /\ img o (snd fz) = None
                  /\ e = pve_fk_no_image (fst x) (snd x) (fst fz)
                           (fst (snd fz)) (snd (snd fz))).
  Proof.
    intro H. unfold ptv_row_fk in H. cbv zeta in H.
    destruct (img o x) as [y|] eqn:Ex.
    - destruct (img o (snd fz)) as [w|] eqn:Ez; [discriminate |].
      injection H as <-. right. exists y. repeat split; first [reflexivity | assumption].
    - injection H as <-. left. split; reflexivity.
  Qed.

  Lemma ptc_rowfk_mk (x : En2 * nat) (f : Fk2) (z y want : En2 * nat) :
    img o x = Some y -> img o z = Some want ->
    rowfk o x (f, z) = inl (pte_fk (fst x) (snd x) f y want).
  Proof.
    intros Hx Hz. unfold ptv_row_fk. cbv zeta. simpl. rewrite Hx, Hz. reflexivity.
  Qed.

  (* ---- attribute equations ---- *)

  Lemma ptc_rowatt_inl (x : En2 * nat) (av : Att2 * tm1) (q : teq) :
    ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      T1 T2 h o x av = inl q ->
    exists u1 y r,
      tx1 T1 (snd av) = Spec.base_talg.ta_ok u1
      /\ ptv_first_var u1 = None
      /\ img o x = Some y
      /\ ptv_subst (psi_ T1 T2 h) u1 = inl r
      /\ q = pte_att (fst x) (snd x) (fst av) (snd av) y r.
  Proof.
    intro H. unfold ptv_row_att in H. cbv zeta in H.
    destruct (tx1 T1 (snd av)) as [u1|w] eqn:Eu; [|discriminate].
    destruct (ptv_first_var u1) as [z|] eqn:Ez; [discriminate |].
    destruct (img o x) as [y|] eqn:Ey; [|discriminate].
    destruct (ptv_subst (psi_ T1 T2 h) u1) as [r|e] eqn:Er; [|discriminate].
    injection H as <-. exists u1, y, r. repeat split; first [reflexivity | assumption].
  Qed.

  Lemma ptc_rowatt_inr (x : En2 * nat) (av : Att2 * tm1) (e : err) :
    ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      T1 T2 h o x av = inr e ->
    (exists w, tx1 T1 (snd av) = Spec.base_talg.ta_stop w
               /\ e = pve_att_no_into (fst x) (snd x) (fst av) (snd av) w)
    \/ (exists u1 z, tx1 T1 (snd av) = Spec.base_talg.ta_ok u1
                     /\ ptv_first_var u1 = Some z
                     /\ e = pve_variable (pse_att (fst x) (snd x) (fst av) (snd av)) z)
    \/ (exists u1, tx1 T1 (snd av) = Spec.base_talg.ta_ok u1
                   /\ ptv_first_var u1 = None /\ img o x = None
                   /\ e = pve_no_image (fst x) (snd x))
    \/ (exists u1 y, tx1 T1 (snd av) = Spec.base_talg.ta_ok u1
                     /\ ptv_first_var u1 = None /\ img o x = Some y
                     /\ ptv_subst (psi_ T1 T2 h) u1 = inr e).
  Proof.
    intro H. unfold ptv_row_att in H. cbv zeta in H.
    destruct (tx1 T1 (snd av)) as [u1|w] eqn:Eu.
    - destruct (ptv_first_var u1) as [z|] eqn:Ez.
      + injection H as <-. right. left. exists u1, z. repeat split; first [reflexivity | assumption].
      + destruct (img o x) as [y|] eqn:Ey.
        * destruct (ptv_subst (psi_ T1 T2 h) u1) as [r|e1] eqn:Er; [discriminate |].
          injection H as <-. right. right. right. exists u1, y.
          repeat split; first [reflexivity | assumption].
        * injection H as <-. right. right. left. exists u1.
          repeat split; first [reflexivity | assumption].
    - injection H as <-. left. exists w. split; reflexivity.
  Qed.

  Lemma ptc_rowatt_mk (x : En2 * nat) (a : Att2) (v : tm1) u1 y r :
    tx1 T1 v = Spec.base_talg.ta_ok u1 -> ptv_first_var u1 = None ->
    img o x = Some y -> ptv_subst (psi_ T1 T2 h) u1 = inl r ->
    ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      T1 T2 h o x (a, v) = inl (pte_att (fst x) (snd x) a v y r).
  Proof.
    intros Hu Hf Hy Hr. unfold ptv_row_att. cbv zeta. simpl.
    rewrite Hu, Hf, Hy, Hr. reflexivity.
  Qed.

  (* ---- type algebra equations ---- *)

  Lemma ptc_talgeq_inl (lr : ttm1 * ttm1) (b : list teq) :
    talgeq T1 T2 h lr = inl b ->
    ptv_first_var (fst lr) = None /\ ptv_first_var (snd lr) = None
    /\ ((eqb_ (fst lr) (snd lr) = true /\ b = [])
        \/ (eqb_ (fst lr) (snd lr) = false
            /\ exists l' r', ptv_subst (psi_ T1 T2 h) (fst lr) = inl l'
                             /\ ptv_subst (psi_ T1 T2 h) (snd lr) = inl r'
                             /\ b = [pte_talg (fst lr) (snd lr) l' r'])).
  Proof.
    intro H. unfold ptv_talg_eq in H. cbv zeta in H.
    destruct (ptv_first_var (fst lr)) as [z|] eqn:E1; [discriminate |].
    destruct (ptv_first_var (snd lr)) as [z|] eqn:E2; [discriminate |].
    repeat split; try assumption.
    destruct (eqb_ (fst lr) (snd lr)) eqn:Eb.
    - injection H as <-. left. split; reflexivity.
    - right. split; [reflexivity |].
      destruct (ptv_subst (psi_ T1 T2 h) (fst lr)) as [l'|e] eqn:Hl; [|discriminate].
      destruct (ptv_subst (psi_ T1 T2 h) (snd lr)) as [r'|e] eqn:Hr; [|discriminate].
      injection H as <-. exists l', r'. repeat split; first [reflexivity | assumption].
  Qed.

  Lemma ptc_talgeq_inr (lr : ttm1 * ttm1) (e : err) :
    talgeq T1 T2 h lr = inr e ->
    (exists z, ptv_first_var (fst lr) = Some z
               /\ e = pve_variable (pse_talg (fst lr) (snd lr)) z)
    \/ (ptv_first_var (fst lr) = None
        /\ exists z, ptv_first_var (snd lr) = Some z
                     /\ e = pve_variable (pse_talg (fst lr) (snd lr)) z)
    \/ (ptv_first_var (fst lr) = None /\ ptv_first_var (snd lr) = None
        /\ (ptv_subst (psi_ T1 T2 h) (fst lr) = inr e
            \/ exists l', ptv_subst (psi_ T1 T2 h) (fst lr) = inl l'
                          /\ ptv_subst (psi_ T1 T2 h) (snd lr) = inr e)).
  Proof.
    intro H. unfold ptv_talg_eq in H. cbv zeta in H.
    destruct (ptv_first_var (fst lr)) as [z|] eqn:E1.
    - injection H as <-. left. exists z. split; reflexivity.
    - destruct (ptv_first_var (snd lr)) as [z|] eqn:E2.
      + injection H as <-. right. left. split; [reflexivity |].
        exists z. split; reflexivity.
      + right. right. split; [reflexivity |]. split; [reflexivity |].
        destruct (eqb_ (fst lr) (snd lr)); [discriminate |].
        destruct (ptv_subst (psi_ T1 T2 h) (fst lr)) as [l'|e1] eqn:Hl.
        * destruct (ptv_subst (psi_ T1 T2 h) (snd lr)) as [r'|e2] eqn:Hr;
            [discriminate |].
          injection H as <-. right. exists l'. split; reflexivity.
        * injection H as <-. left. reflexivity.
  Qed.

  Lemma ptc_talgeq_mk_true (l r : ttm1) :
    ptv_first_var l = None -> ptv_first_var r = None -> eqb_ l r = true ->
    talgeq T1 T2 h (l, r) = inl [].
  Proof.
    intros H1 H2 Hb. unfold ptv_talg_eq. cbv zeta. simpl. rewrite H1, H2, Hb.
    reflexivity.
  Qed.

  Lemma ptc_talgeq_mk_false (l r : ttm1) l' r' :
    ptv_first_var l = None -> ptv_first_var r = None -> eqb_ l r = false ->
    ptv_subst (psi_ T1 T2 h) l = inl l' -> ptv_subst (psi_ T1 T2 h) r = inl r' ->
    talgeq T1 T2 h (l, r) = inl [pte_talg l r l' r'].
  Proof.
    intros H1 H2 Hb Hl Hr. unfold ptv_talg_eq. cbv zeta. simpl.
    rewrite H1, H2, Hb, Hl, Hr. reflexivity.
  Qed.

  (* ---- the equations of one row ---- *)

  Lemma ptc_roweqs_inl (x : En2 * nat) (b : list teq) :
    roweqs T1 T2 h o x = inl b ->
    exists fs avs q1 q2,
      srcfks o x = Some fs /\ ptv_map (rowfk o x) fs = inl q1
      /\ srcatts o x = Some avs
      /\ ptv_map (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec
                    Gen2_eq_dec T1 T2 h o x) avs = inl q2
      /\ b = q1 ++ q2.
  Proof.
    intro H. unfold ptv_row_eqs in H.
    destruct (srcfks o x) as [fs|] eqn:Ef; [|discriminate].
    destruct (ptv_map (rowfk o x) fs) as [q1|e] eqn:E1; [|discriminate].
    destruct (srcatts o x) as [avs|] eqn:Ea; [|discriminate].
    destruct (ptv_map (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec
                    Gen2_eq_dec T1 T2 h o x) avs) as [q2|e] eqn:E2; [|discriminate].
    injection H as <-. exists fs, avs, q1, q2. repeat split; assumption.
  Qed.

  Lemma ptc_roweqs_inr (x : En2 * nat) (e : err) :
    roweqs T1 T2 h o x = inr e ->
    (srcfks o x = None /\ e = pve_src_no_fks (fst x) (snd x))
    \/ (exists fs, srcfks o x = Some fs /\ ptv_map (rowfk o x) fs = inr e)
    \/ (exists fs q1, srcfks o x = Some fs /\ ptv_map (rowfk o x) fs = inl q1
                      /\ srcatts o x = None
                      /\ e = pve_src_no_atts (fst x) (snd x))
    \/ (exists fs q1 avs, srcfks o x = Some fs /\ ptv_map (rowfk o x) fs = inl q1
                          /\ srcatts o x = Some avs
                          /\ ptv_map (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec
                                Sk1_eq_dec Gen2_eq_dec T1 T2 h o x) avs = inr e).
  Proof.
    intro H. unfold ptv_row_eqs in H.
    destruct (srcfks o x) as [fs|] eqn:Ef.
    - destruct (ptv_map (rowfk o x) fs) as [q1|e1] eqn:E1.
      + destruct (srcatts o x) as [avs|] eqn:Ea.
        * destruct (ptv_map (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec
                    Sk1_eq_dec Gen2_eq_dec T1 T2 h o x) avs) as [q2|e2] eqn:E2;
            [discriminate |].
          injection H as <-. right. right. right. exists fs, q1, avs.
          repeat split; assumption.
        * injection H as <-. right. right. left. exists fs, q1.
          repeat split; first [reflexivity | assumption].
      + injection H as He. right. left. exists fs. split; [reflexivity | rewrite <- He; exact E1].
    - injection H as <-. left. split; reflexivity.
  Qed.

  Lemma ptc_roweqs_mk (x : En2 * nat) fs avs q1 q2 :
    srcfks o x = Some fs -> ptv_map (rowfk o x) fs = inl q1 ->
    srcatts o x = Some avs ->
    ptv_map (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec Sk1_eq_dec
               Gen2_eq_dec T1 T2 h o x) avs = inl q2 ->
    roweqs T1 T2 h o x = inl (q1 ++ q2).
  Proof.
    intros H1 H2 H3 H4. unfold ptv_row_eqs. rewrite H1, H2, H3, H4. reflexivity.
  Qed.


  (* ---- the decider question ---- *)

  Local Abbreviation ttm2 := (Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation seq :=
    (ptv_src_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

  Lemma ptc_ask_none (e0 : seq) l' r' :
    ptv_ask T2 dp e0 l' r' = None ->
    exists L R, ptv_reprT T2 l' = inl L /\ ptv_reprT T2 r' = inl R
                /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_equal.
  Proof.
    intro H. unfold ptv_ask in H.
    destruct (ptv_reprT T2 l') as [L|s] eqn:E1; [|discriminate].
    destruct (ptv_reprT T2 r') as [R|s] eqn:E2; [|discriminate].
    destruct (Spec.base_decide.ask dp [] L R) eqn:Ea; try discriminate.
    exists L, R. repeat split; assumption.
  Qed.

  Lemma ptc_ask_mk (e0 : seq) l' r' L R :
    ptv_reprT T2 l' = inl L -> ptv_reprT T2 r' = inl R ->
    Spec.base_decide.ask dp [] L R = Spec.base_decide.d_equal ->
    ptv_ask T2 dp e0 l' r' = None.
  Proof.
    intros H1 H2 H3. unfold ptv_ask. rewrite H1, H2, H3. reflexivity.
  Qed.

  Lemma ptc_ask_some (e0 : seq) l' r' (e : err) :
    ptv_ask T2 dp e0 l' r' = Some e ->
    (exists s, ptv_reprT T2 l' = inr s /\ e = pve_back e0 s)
    \/ (exists L s, ptv_reprT T2 l' = inl L /\ ptv_reprT T2 r' = inr s
                    /\ e = pve_back e0 s)
    \/ (exists L R, ptv_reprT T2 l' = inl L /\ ptv_reprT T2 r' = inl R
                    /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_not_equal
                    /\ e = pve_not_provable e0 L R)
    \/ (exists L R why, ptv_reprT T2 l' = inl L /\ ptv_reprT T2 r' = inl R
                    /\ Spec.base_decide.ask dp [] L R
                       = Spec.base_decide.d_undecided why
                    /\ e = pve_undecided e0 L R why).
  Proof.
    intro H. unfold ptv_ask in H.
    destruct (ptv_reprT T2 l') as [L|s] eqn:E1.
    - destruct (ptv_reprT T2 r') as [R|s] eqn:E2.
      + destruct (Spec.base_decide.ask dp [] L R) eqn:Ea;
          [discriminate | | ].
        * injection H as <-. right. right. left. exists L, R.
          repeat split; assumption.
        * injection H as <-. right. right. right. exists L, R, why.
          repeat split; assumption.
      + injection H as <-. right. left. exists L, s. repeat split; assumption.
    - injection H as <-. left. exists s. split; reflexivity.
  Qed.

  (* ---- the checks of one carried-over equation ---- *)

  Lemma ptc_fkchk_none (t : En2) (j : nat) (f : Fk2) (y want : En2 * nat) :
    teqchk T2 dp o (pte_fk t j f y want) = None <-> dstfk o y f = Some want.
  Proof.
    unfold ptv_teq_check. cbv iota.
    destruct (dstfk o y f) as [got|]; split; intro H; try discriminate.
    - destruct (ptv_key_eq_dec En2_eq_dec want got) as [E|n]; [rewrite E; reflexivity | discriminate].
    - injection H as E. subst got. destruct (ptv_key_eq_dec En2_eq_dec want want) as [_|n];
        [reflexivity | exfalso; apply n; reflexivity].
  Qed.

  Lemma ptc_fkchk_some (t : En2) (j : nat) (f : Fk2) (y want : En2 * nat) (e : err) :
    teqchk T2 dp o (pte_fk t j f y want) = Some e ->
    (dstfk o y f = None /\ e = pve_fk_no_value t j f (fst y) (snd y))
    \/ (exists got, dstfk o y f = Some got /\ want <> got
                    /\ e = pve_fk_differs t j f want got).
  Proof.
    unfold ptv_teq_check. cbv iota. intro H.
    destruct (dstfk o y f) as [got|] eqn:Ed.
    - destruct (ptv_key_eq_dec En2_eq_dec want got) as [E|n]; [discriminate |].
      injection H as <-. right. exists got. split; [reflexivity | split; [exact n | reflexivity]].
    - injection H as <-. left. split; reflexivity.
  Qed.

  Lemma ptc_attchk_none (t : En2) (j : nat) (a : Att2) (v : tm1) (y : En2 * nat)
      (r : ttm2) :
    teqchk T2 dp o (pte_att t j a v y r) = None ->
    exists w w1 L R, dstatt o y a = Some w
      /\ tx2 T2 w = Spec.base_talg.ta_ok w1
      /\ ptv_reprT T2 w1 = inl L /\ ptv_reprT T2 r = inl R
      /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_equal.
  Proof.
    unfold ptv_teq_check. cbv iota. intro H.
    destruct (dstatt o y a) as [w|] eqn:Ed; [|discriminate].
    destruct (tx2 T2 w) as [w1|why] eqn:Et; [|discriminate].
    destruct (ptc_ask_none _ _ _ H) as [L [R [H1 [H2 H3]]]].
    exists w, w1, L, R. repeat split; assumption.
  Qed.

  Lemma ptc_attchk_mk (t : En2) (j : nat) (a : Att2) (v : tm1) (y : En2 * nat)
      (r : ttm2) w w1 L R :
    dstatt o y a = Some w -> tx2 T2 w = Spec.base_talg.ta_ok w1 ->
    ptv_reprT T2 w1 = inl L -> ptv_reprT T2 r = inl R ->
    Spec.base_decide.ask dp [] L R = Spec.base_decide.d_equal ->
    teqchk T2 dp o (pte_att t j a v y r) = None.
  Proof.
    intros H1 H2 H3 H4 H5. unfold ptv_teq_check. cbv iota.
    rewrite H1, H2. exact (ptc_ask_mk _ _ _ _ _ H3 H4 H5).
  Qed.

  Lemma ptc_attchk_some (t : En2) (j : nat) (a : Att2) (v : tm1) (y : En2 * nat)
      (r : ttm2) (e : err) :
    teqchk T2 dp o (pte_att t j a v y r) = Some e ->
    (dstatt o y a = None /\ e = pve_att_no_value t j a (fst y) (snd y))
    \/ (exists w why, dstatt o y a = Some w
                      /\ tx2 T2 w = Spec.base_talg.ta_stop why
                      /\ e = pve_att_dst_no_into t j a w why)
    \/ (exists w w1, dstatt o y a = Some w
                     /\ tx2 T2 w = Spec.base_talg.ta_ok w1
                     /\ ptv_ask T2 dp (pse_att t j a v) w1 r = Some e).
  Proof.
    unfold ptv_teq_check. cbv iota. intro H.
    destruct (dstatt o y a) as [w|] eqn:Ed.
    - destruct (tx2 T2 w) as [w1|why] eqn:Et.
      + right. right. exists w, w1. repeat split; assumption.
      + injection H as <-. right. left. exists w, why. repeat split; first [reflexivity | assumption].
    - injection H as <-. left. split; reflexivity.
  Qed.

  (* ---- generator one ---- *)

  Lemma ptc_gen_none x :
    ptv_gen_one En2_eq_dec o x = None ->
    exists y, img o x = Some y /\ fst y = fst x.
  Proof.
    unfold ptv_gen_one. intro H.
    destruct (img o x) as [y|]; [|discriminate].
    destruct (En2_eq_dec (fst y) (fst x)) as [E|n]; [|discriminate].
    exists y. split; [reflexivity | exact E].
  Qed.

  Lemma ptc_gen_mk x y :
    img o x = Some y -> fst y = fst x -> ptv_gen_one En2_eq_dec o x = None.
  Proof.
    intros H E. unfold ptv_gen_one. rewrite H.
    destruct (En2_eq_dec (fst y) (fst x)) as [_|n]; [reflexivity | exfalso; exact (n E)].
  Qed.

  Lemma ptc_gen_some x (e : err) :
    ptv_gen_one En2_eq_dec o x = Some e ->
    (img o x = None /\ e = pve_no_image (fst x) (snd x))
    \/ (exists y, img o x = Some y /\ fst y <> fst x
                  /\ e = pve_wrong_entity (fst x) (snd x) (fst y) (snd y)).
  Proof.
    unfold ptv_gen_one. intro H.
    destruct (img o x) as [y|] eqn:Ei.
    - destruct (En2_eq_dec (fst y) (fst x)) as [E|n]; [discriminate |].
      injection H as <-. right. exists y. repeat split; exact n.
    - injection H as <-. left. split; reflexivity.
  Qed.


  (* ---- the list of carried-over equations ---- *)

  Definition ptc_srcq (q : teq) : Prop :=
    match q with
    | pte_fk t j f y want =>
        In (t, j) (ptv_rows o)
        /\ exists fs z, srcfks o (t, j) = Some fs /\ In (f, z) fs
                        /\ img o (t, j) = Some y /\ img o z = Some want
    | pte_att t j a v y r =>
        In (t, j) (ptv_rows o)
        /\ exists avs u1, srcatts o (t, j) = Some avs /\ In (a, v) avs
                          /\ img o (t, j) = Some y
                          /\ tx1 T1 v = Spec.base_talg.ta_ok u1
                          /\ ptv_first_var u1 = None
                          /\ ptv_subst (psi_ T1 T2 h) u1 = inl r
    | pte_talg l r l' r' =>
        In (l, r) (Spec.base_talg.talg_eqs A1)
        /\ ptv_first_var l = None /\ ptv_first_var r = None
        /\ eqb_ l r = false
        /\ ptv_subst (psi_ T1 T2 h) l = inl l'
        /\ ptv_subst (psi_ T1 T2 h) r = inl r'
    end.

  Lemma ptc_row_src (t : En2) (j : nat) (b : list teq) :
    In (t, j) (ptv_rows o) ->
    roweqs T1 T2 h o (t, j) = inl b ->
    forall q, In q b -> ptc_srcq q.
  Proof.
    intros Hr H q Hq.
    destruct (ptc_roweqs_inl _ _ H) as [fs [avs [q1 [q2 [Hf [H1 [Ha [H2 ->]]]]]]]].
    apply in_app_or in Hq as [Hq|Hq].
    - destruct (ptc_F2_in_r _ _ _ (ptc_map_inl _ _ _ H1) q Hq) as [[f z] [Hfz Hk]].
      destruct (ptc_rowfk_inl _ _ _ Hk) as [y [want [Hy [Hw ->]]]].
      simpl in *. split; [exact Hr |]. exists fs, z. repeat split; assumption.
    - destruct (ptc_F2_in_r _ _ _ (ptc_map_inl _ _ _ H2) q Hq) as [[a v] [Hav Hk]].
      destruct (ptc_rowatt_inl _ _ _ Hk) as [u1 [y [r [Hu [Hv [Hy [Hr2 ->]]]]]]].
      simpl in *. split; [exact Hr |]. exists avs, u1. repeat split; assumption.
  Qed.

  Lemma ptc_row_cover (t : En2) (j : nat) (b : list teq) :
    roweqs T1 T2 h o (t, j) = inl b ->
    exists fs avs, srcfks o (t, j) = Some fs /\ srcatts o (t, j) = Some avs
      /\ (forall f z, In (f, z) fs ->
            exists y want, img o (t, j) = Some y /\ img o z = Some want
                           /\ In (pte_fk t j f y want) b)
      /\ (forall a v, In (a, v) avs ->
            exists u1 y r, tx1 T1 v = Spec.base_talg.ta_ok u1
                           /\ ptv_first_var u1 = None /\ img o (t, j) = Some y
                           /\ ptv_subst (psi_ T1 T2 h) u1 = inl r
                           /\ In (pte_att t j a v y r) b).
  Proof.
    intro H.
    destruct (ptc_roweqs_inl _ _ H) as [fs [avs [q1 [q2 [Hf [H1 [Ha [H2 ->]]]]]]]].
    exists fs, avs. split; [exact Hf |]. split; [exact Ha |]. split.
    - intros f z Hfz.
      destruct (ptc_F2_in_l _ _ _ (ptc_map_inl _ _ _ H1) (f, z) Hfz) as [q [Hq Hk]].
      destruct (ptc_rowfk_inl _ _ _ Hk) as [y [want [Hy [Hw ->]]]].
      simpl in *. exists y, want. repeat split; try assumption.
      apply in_or_app. left. exact Hq.
    - intros a v Hav.
      destruct (ptc_F2_in_l _ _ _ (ptc_map_inl _ _ _ H2) (a, v) Hav) as [q [Hq Hk]].
      destruct (ptc_rowatt_inl _ _ _ Hk) as [u1 [y [r [Hu [Hv [Hy [Hr2 ->]]]]]]].
      simpl in *. exists u1, y, r. repeat split; try assumption.
      apply in_or_app. right. exact Hq.
  Qed.

  Lemma ptc_teqs_inl (qs : list teq) :
    teqs_ T1 A1 T2 h o = inl qs ->
    exists qs0 ts,
      ptv_map (roweqs T1 T2 h o) (ptv_rows o) = inl qs0
      /\ ptv_map (talgeq T1 T2 h) (Spec.base_talg.talg_eqs A1) = inl ts
      /\ qs = concat qs0 ++ concat ts.
  Proof.
    intro H. unfold ptv_teqs in H.
    destruct (ptv_map (roweqs T1 T2 h o) (ptv_rows o)) as [qs0|e] eqn:E1;
      [|discriminate].
    destruct (ptv_map (talgeq T1 T2 h) (Spec.base_talg.talg_eqs A1)) as [ts|e]
      eqn:E2; [|discriminate].
    injection H as <-. exists qs0, ts. repeat split; reflexivity.
  Qed.

  Lemma ptc_teqs_mk (qs0 : list (list teq)) (ts : list (list teq)) :
    ptv_map (roweqs T1 T2 h o) (ptv_rows o) = inl qs0 ->
    ptv_map (talgeq T1 T2 h) (Spec.base_talg.talg_eqs A1) = inl ts ->
    teqs_ T1 A1 T2 h o = inl (concat qs0 ++ concat ts).
  Proof.
    intros H1 H2. unfold ptv_teqs. rewrite H1, H2. reflexivity.
  Qed.

  Lemma ptc_teqs_src (qs : list teq) :
    teqs_ T1 A1 T2 h o = inl qs -> forall q, In q qs -> ptc_srcq q.
  Proof.
    intros H q Hq.
    destruct (ptc_teqs_inl _ H) as [qs0 [ts [H1 [H2 ->]]]].
    apply in_app_or in Hq as [Hq|Hq].
    - destruct (ptc_concat_in _ _ Hq) as [b [Hb Hqb]].
      destruct (ptc_F2_in_r _ _ _ (ptc_map_inl _ _ _ H1) b Hb) as [[t j] [Hx Hk]].
      exact (ptc_row_src t j b Hx Hk q Hqb).
    - destruct (ptc_concat_in _ _ Hq) as [b [Hb Hqb]].
      destruct (ptc_F2_in_r _ _ _ (ptc_map_inl _ _ _ H2) b Hb) as [[l r] [Hx Hk]].
      destruct (ptc_talgeq_inl _ _ Hk) as [H3 [H4 [[Hb1 ->]|[Hb1 [l' [r' [Hl [Hr ->]]]]]]]].
      + destruct Hqb.
      + simpl in *. destruct Hqb as [<-|[]]. simpl.
        repeat split; assumption.
  Qed.

  Lemma ptc_teqs_cover (qs : list teq) :
    teqs_ T1 A1 T2 h o = inl qs ->
    (forall t j, In (t, j) (ptv_rows o) ->
       exists fs avs, srcfks o (t, j) = Some fs /\ srcatts o (t, j) = Some avs
        /\ (forall f z, In (f, z) fs ->
              exists y want, img o (t, j) = Some y /\ img o z = Some want
                             /\ In (pte_fk t j f y want) qs)
        /\ (forall a v, In (a, v) avs ->
              exists u1 y r, tx1 T1 v = Spec.base_talg.ta_ok u1
                             /\ ptv_first_var u1 = None /\ img o (t, j) = Some y
                             /\ ptv_subst (psi_ T1 T2 h) u1 = inl r
                             /\ In (pte_att t j a v y r) qs))
    /\ (forall l r, In (l, r) (Spec.base_talg.talg_eqs A1) ->
          ptv_first_var l = None /\ ptv_first_var r = None
          /\ (eqb_ l r = false ->
              exists l' r', ptv_subst (psi_ T1 T2 h) l = inl l'
                            /\ ptv_subst (psi_ T1 T2 h) r = inl r'
                            /\ In (pte_talg l r l' r') qs)).
  Proof.
    intro H.
    destruct (ptc_teqs_inl _ H) as [qs0 [ts [H1 [H2 ->]]]].
    split.
    - intros t j Hx.
      destruct (ptc_F2_in_l _ _ _ (ptc_map_inl _ _ _ H1) (t, j) Hx) as [b [Hb Hk]].
      destruct (ptc_row_cover t j b Hk) as [fs [avs [Hf [Ha [Hc1 Hc2]]]]].
      exists fs, avs. split; [exact Hf |]. split; [exact Ha |]. split.
      + intros f z Hfz. destruct (Hc1 f z Hfz) as [y [want [Hy [Hw Hin]]]].
        exists y, want. repeat split; try assumption.
        apply in_or_app. left. exact (ptc_in_concat _ _ _ Hb Hin).
      + intros a v Hav. destruct (Hc2 a v Hav) as [u1 [y [r [Hu [Hv [Hy [Hs Hin]]]]]]].
        exists u1, y, r. repeat split; try assumption.
        apply in_or_app. left. exact (ptc_in_concat _ _ _ Hb Hin).
    - intros l r Hlr.
      destruct (ptc_F2_in_l _ _ _ (ptc_map_inl _ _ _ H2) (l, r) Hlr) as [b [Hb Hk]].
      destruct (ptc_talgeq_inl _ _ Hk) as [H3 [H4 [[Hb1 ->]|[Hb1 [l' [r' [Hl [Hr ->]]]]]]]].
      + simpl in *. repeat split; try assumption. intro Hf. rewrite Hb1 in Hf. discriminate.
      + simpl in *. repeat split; try assumption. intros _. exists l', r'.
        repeat split; try assumption.
        apply in_or_app. right. exact (ptc_in_concat _ _ _ Hb (or_introl eq_refl)).
  Qed.


  (* ---- accepted tables, and the respects statement ---- *)

  Local Abbreviation sks_ :=
    (@ptv_sks_check V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
       Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec).

  Lemma ptc_tables_ok_respects :
    tables_ T1 A1 T2 h dp o = ptv_ok -> respects_ T1 A1 T2 h dp o.
  Proof.
    intro H. unfold pi_trans_valid_tables in H.
    destruct (ptv_first (ptv_gen_one En2_eq_dec o) (ptv_rows o)) as [e|] eqn:Ea;
      [discriminate |].
    destruct (sks_ T1 T2 h A1) as [e|] eqn:Eb; [discriminate |].
    destruct (teqs_ T1 A1 T2 h o) as [qs|e] eqn:Ec; [|discriminate].
    destruct (ptv_first (teqchk T2 dp o) qs) as [e|] eqn:Ed; [discriminate |].
    clear H.
    refine (conj _ (conj _ (conj _ _))).
    - intros x Hx. exact (ptc_gen_none x (proj1 (ptc_first_none _ _) Ea x Hx)).
    - intros y ty Hin. unfold ptv_sks_check in Eb.
      pose proof (proj1 (ptc_first_none _ _) Eb (y, ty) Hin) as Hp. simpl in Hp.
      destruct (psi_ T1 T2 h y) as [u|e] eqn:Ep; [|discriminate].
      exists u. reflexivity.
    - intros x Hx. destruct x as [t j].
      destruct (ptc_teqs_cover qs Ec) as [Hc1 Hc2].
      destruct (Hc1 t j Hx) as [fs [avs [Hf [Ha [Hfk Hat]]]]].
      exists fs, avs. split; [exact Hf |]. split; [exact Ha |]. split.
      + intros f z Hfz. destruct (Hfk f z Hfz) as [y [want [Hy [Hw Hin]]]].
        exists y, want. split; [exact Hy |]. split; [exact Hw |].
        exact (proj1 (ptc_fkchk_none _ _ _ _ _)
                 (proj1 (ptc_first_none _ _) Ed _ Hin)).
      + intros a v Hav.
        destruct (Hat a v Hav) as [u1 [y [r [Hu [Hv [Hy [Hs Hin]]]]]]].
        destruct (ptc_attchk_none _ _ _ _ _ _
                    (proj1 (ptc_first_none _ _) Ed _ Hin))
          as [w [w1 [L [R [Hd [Ht [HL [HR Hask]]]]]]]].
        exists L, R. split; [|exact Hask].
        exists y, u1, r, w, w1. repeat split; assumption.
    - intros l r Hlr. destruct (ptc_teqs_cover qs Ec) as [Hc1 Hc2].
      destruct (Hc2 l r Hlr) as [H1 [H2 H3]].
      split; [exact H1 |]. split; [exact H2 |]. intro Hf.
      destruct (H3 Hf) as [l' [r' [Hl [Hr Hin]]]].
      destruct (ptc_ask_none _ _ _ (proj1 (ptc_first_none _ _) Ed _ Hin))
        as [L [R [HL [HR Hask]]]].
      exists L, R. split; [|exact Hask].
      exact (conj H1 (conj H2 (ex_intro _ l' (ex_intro _ r'
               (conj Hl (conj Hr (conj HL HR))))))).
  Qed.


  Lemma ptc_respects_tables_ok :
    respects_ T1 A1 T2 h dp o -> tables_ T1 A1 T2 h dp o = ptv_ok.
  Proof.
    intros [R1 [R2 [R3 R4]]]. unfold pi_trans_valid_tables.
    assert (Ea : ptv_first (ptv_gen_one En2_eq_dec o) (ptv_rows o) = None).
    { apply ptc_first_none. intros x Hx. destruct (R1 x Hx) as [y [Hy E]].
      exact (ptc_gen_mk x y Hy E). }
    rewrite Ea.
    assert (Eb : sks_ T1 T2 h A1 = None).
    { unfold ptv_sks_check. apply ptc_first_none. intros p Hp.
      destruct p as [y ty]. destruct (R2 y ty Hp) as [u Hu]. simpl. rewrite Hu.
      reflexivity. }
    rewrite Eb.
    assert (Er : exists qs0, ptv_map (roweqs T1 T2 h o) (ptv_rows o) = inl qs0).
    { apply ptc_map_ex. intros x Hx. destruct x as [t j].
      destruct (R3 _ Hx) as [fs [avs [Hf [Ha [Hfk Hat]]]]].
      destruct (ptc_map_ex (rowfk o (t, j)) fs) as [q1 Hq1].
      { intros [f z] Hfz. destruct (Hfk f z Hfz) as [y [want [Hy [Hw _]]]].
        exists (pte_fk (fst (t, j)) (snd (t, j)) f y want).
        exact (ptc_rowfk_mk (t, j) f z y want Hy Hw). }
      destruct (ptc_map_ex (ptv_row_att Fk1_eq_dec En2_eq_dec Gen1_eq_dec
                  Sk1_eq_dec Gen2_eq_dec T1 T2 h o (t, j)) avs) as [q2 Hq2].
      { intros [a v] Hav. destruct (Hat a v Hav) as [L [R [Hs _]]].
        destruct Hs as [y [u1 [r [w [w1 [Hy [Hu [Hf1 [Hs [Hd [Ht [HL HR]]]]]]]]]]]].
        exists (pte_att (fst (t, j)) (snd (t, j)) a v y r).
        exact (ptc_rowatt_mk (t, j) a v u1 y r Hu Hf1 Hy Hs). }
      exists (q1 ++ q2). exact (ptc_roweqs_mk (t, j) fs avs q1 q2 Hf Hq1 Ha Hq2). }
    destruct Er as [qs0 Er].
    assert (Et : exists ts, ptv_map (talgeq T1 T2 h) (Spec.base_talg.talg_eqs A1)
                            = inl ts).
    { apply ptc_map_ex. intros [l r] Hlr.
      destruct (R4 l r Hlr) as [H1 [H2 H3]].
      destruct (eqb_ l r) eqn:Eb2.
      - exists []. exact (ptc_talgeq_mk_true l r H1 H2 Eb2).
      - destruct (H3 eq_refl) as [L [R [Hs _]]].
        destruct Hs as [_ [_ [l' [r' [Hl [Hr _]]]]]].
        exists [pte_talg l r l' r']. exact (ptc_talgeq_mk_false l r l' r' H1 H2 Eb2 Hl Hr). }
    destruct Et as [ts Et].
    rewrite (ptc_teqs_mk _ _ Er Et).
    set (qs := concat qs0 ++ concat ts).
    assert (Ec : teqs_ T1 A1 T2 h o = inl qs) by exact (ptc_teqs_mk _ _ Er Et).
    assert (Ed : ptv_first (teqchk T2 dp o) qs = None).
    { apply ptc_first_none. intros q Hq. pose proof (ptc_teqs_src qs Ec q Hq) as Hs.
      destruct q as [t j f y want|t j a v y r|l r l' r'].
      - destruct Hs as [Hx [fs [z [Hf [Hin [Hy Hw]]]]]].
        destruct (R3 _ Hx) as [fs' [avs' [Hf' [Ha' [Hfk Hat]]]]].
        rewrite Hf in Hf'. injection Hf' as <-.
        destruct (Hfk f z Hin) as [y' [want' [Hy' [Hw' Hd]]]].
        simpl in Hy'. rewrite Hy in Hy'. injection Hy' as <-.
        rewrite Hw in Hw'. injection Hw' as <-.
        exact (proj2 (ptc_fkchk_none _ _ _ _ _) Hd).
      - destruct Hs as [Hx [avs [u1 [Ha [Hin [Hy [Hu [Hf1 Hs]]]]]]]].
        destruct (R3 _ Hx) as [fs' [avs' [Hf' [Ha' [Hfk Hat]]]]].
        rewrite Ha in Ha'. injection Ha' as <-.
        destruct (Hat a v Hin) as [L [R [Hsd Hask]]].
        destruct Hsd as [y' [u1' [r' [w [w1 [Hy' [Hu' [Hf1' [Hs' [Hd [Ht [HL HR]]]]]]]]]]]].
        simpl in Hy'. rewrite Hy in Hy'. injection Hy' as <-.
        rewrite Hu in Hu'. injection Hu' as <-.
        rewrite Hs in Hs'. injection Hs' as <-.
        exact (ptc_attchk_mk t j a v y r w w1 L R Hd Ht HL HR Hask).
      - destruct Hs as [Hin [H1 [H2 [H3 [Hl Hr]]]]].
        destruct (R4 l r Hin) as [_ [_ H4]].
        destruct (H4 H3) as [L [R [Hsd Hask]]].
        destruct Hsd as [_ [_ [l'' [r'' [Hl' [Hr' [HL HR]]]]]]].
        rewrite Hl in Hl'. injection Hl' as <-.
        rewrite Hr in Hr'. injection Hr' as <-.
        exact (ptc_ask_mk _ _ _ _ _ HL HR Hask). }
    rewrite Ed. reflexivity.
  Qed.


  (* ---- refusals ---- *)

  Lemma ptc_row_fail (t : En2) (j : nat) (e : err) :
    In (t, j) (ptv_rows o) ->
    roweqs T1 T2 h o (t, j) = inr e ->
    failure_ T1 A1 T2 h dp o e.
  Proof.
    intros Hx H.
    destruct (ptc_roweqs_inr _ _ H) as [[Hf ->]|[[fs [Hf Hm]]|[[fs [q1 [Hf [H1 [Ha ->]]]]]|[fs [q1 [avs [Hf [H1 [Ha Hm]]]]]]]]].
    - simpl. split; assumption.
    - destruct (ptc_map_inr _ _ _ Hm) as [[f [t' k]] [Hin Hk]].
      destruct (ptc_rowfk_inr _ _ _ Hk) as [[Hi ->]|[y [Hi [Hz ->]]]].
      + simpl. split; assumption.
      + simpl. exists fs. repeat split; assumption.
    - simpl. split; assumption.
    - destruct (ptc_map_inr _ _ _ Hm) as [[a v] [Hin Hk]].
      destruct (ptc_rowatt_inr _ _ _ Hk)
        as [[w [Hu ->]]|[[u1 [z [Hu [Hz ->]]]]|[[u1 [Hu [Hz [Hi ->]]]]|[u1 [y [Hu [Hz [Hi Hs]]]]]]]].
      + simpl. exists avs. repeat split; assumption.
      + simpl. exists avs, u1. repeat split; assumption.
      + simpl. split; assumption.
      + exact (ptc_subst_fail _ _ Hs).
  Qed.

  Lemma ptc_talg_fail (l r : ttm1) (e : err) :
    In (l, r) (Spec.base_talg.talg_eqs A1) ->
    talgeq T1 T2 h (l, r) = inr e ->
    failure_ T1 A1 T2 h dp o e.
  Proof.
    intros Hin H.
    destruct (ptc_talgeq_inr _ _ H) as [[z [Hz ->]]|[[Hz [z [Hz2 ->]]]|[_ [_ Hs]]]].
    - simpl in *. split; [exact Hin | left; exact Hz].
    - simpl in *. split; [exact Hin | right; split; assumption].
    - destruct Hs as [Hs|[l' [_ Hs]]]; exact (ptc_subst_fail _ _ Hs).
  Qed.

  Lemma ptc_chk_fail (q : teq) (e : err) :
    ptc_srcq q -> teqchk T2 dp o q = Some e ->
    failure_ T1 A1 T2 h dp o e.
  Proof.
    intros Hs H. destruct q as [t j f y want|t j a v y r|l r l' r'].
    - destruct Hs as [Hx [fs [z [Hf [Hin [Hy Hw]]]]]].
      destruct (ptc_fkchk_some _ _ _ _ _ _ H) as [[Hd ->]|[got [Hd [Hn ->]]]].
      + destruct y as [t2 j2]. simpl. split; [exact Hy |]. split; [exact Hd |].
        exists fs, z. split; assumption.
      + simpl. split; [exact Hn |]. exists y, z, fs. repeat split; assumption.
    - destruct Hs as [Hx [avs [u1 [Ha [Hin [Hy [Hu [Hf1 Hs]]]]]]]].
      destruct (ptc_attchk_some _ _ _ _ _ _ _ H)
        as [[Hd ->]|[[w [why [Hd [Ht ->]]]]|[w [w1 [Hd [Ht Hk]]]]]].
      + destruct y as [t2 j2]. simpl. split; [exact Hy |]. split; [exact Hd |].
        exists avs, v. split; assumption.
      + simpl. exists y, avs, v. repeat split; assumption.
      + destruct (ptc_ask_some _ _ _ _ Hk)
          as [[s [H1 ->]]|[[L [s [H1 [H2 ->]]]]|[[L [R [H1 [H2 [H3 ->]]]]]|[L [R [why [H1 [H2 [H3 ->]]]]]]]]].
        * simpl. split; [exists avs; split; assumption |].
          exists y, u1, r, w, w1. repeat split; try assumption. left. exact H1.
        * simpl. split; [exists avs; split; assumption |].
          exists y, u1, r, w, w1. repeat split; try assumption. right. exists L. split; assumption.
        * simpl. split; [exists avs; split; assumption |]. split; [|exact H3].
          exists y, u1, r, w, w1. repeat split; assumption.
        * simpl. split; [exists avs; split; assumption |]. split; [|exact H3].
          exists y, u1, r, w, w1. repeat split; assumption.
    - destruct Hs as [Hin [H1 [H2 [H3 [Hl Hr]]]]].
      destruct (ptc_ask_some _ _ _ _ H)
        as [[s [E1 ->]]|[[L [s [E1 [E2 ->]]]]|[[L [R [E1 [E2 [E3 ->]]]]]|[L [R [why [E1 [E2 [E3 ->]]]]]]]]].
      + simpl. split; [exact Hin |]. exists l', r'. repeat split; try assumption. left. exact E1.
      + simpl. split; [exact Hin |]. exists l', r'. repeat split; try assumption. right. exists L. split; assumption.
      + simpl. split; [exact Hin |]. split; [|exact E3].
        split; [exact H1 |]. split; [exact H2 |]. exists l', r'. repeat split; assumption.
      + simpl. split; [exact Hin |]. split; [|exact E3].
        split; [exact H1 |]. split; [exact H2 |]. exists l', r'. repeat split; assumption.
  Qed.


  Lemma ptc_teqs_inr (e : err) :
    teqs_ T1 A1 T2 h o = inr e ->
    (exists t j, In (t, j) (ptv_rows o) /\ roweqs T1 T2 h o (t, j) = inr e)
    \/ (exists l r, In (l, r) (Spec.base_talg.talg_eqs A1)
                    /\ talgeq T1 T2 h (l, r) = inr e).
  Proof.
    intro H. unfold ptv_teqs in H.
    destruct (ptv_map (roweqs T1 T2 h o) (ptv_rows o)) as [qs0|e1] eqn:E1.
    - destruct (ptv_map (talgeq T1 T2 h) (Spec.base_talg.talg_eqs A1)) as [ts|e2]
        eqn:E2; [discriminate |].
      injection H as <-. right.
      destruct (ptc_map_inr _ _ _ E2) as [[l r] [Hin Hk]]. exists l, r.
      split; assumption.
    - injection H as <-. left.
      destruct (ptc_map_inr _ _ _ E1) as [[t j] [Hin Hk]]. exists t, j.
      split; assumption.
  Qed.

  Lemma ptc_tables_bad (e : err) :
    tables_ T1 A1 T2 h dp o = ptv_bad e -> failure_ T1 A1 T2 h dp o e.
  Proof.
    intro H. unfold pi_trans_valid_tables in H.
    destruct (ptv_first (ptv_gen_one En2_eq_dec o) (ptv_rows o)) as [e0|] eqn:Ea.
    { injection H as <-.
      destruct (ptc_first_some _ _ _ Ea) as [[t j] [Hx Hg]].
      destruct (ptc_gen_some _ _ Hg) as [[Hi ->]|[[t2 j2] [Hi [Hne ->]]]].
      - simpl. split; assumption.
      - simpl in *. split; [exact Hx |]. split; [exact Hi | exact Hne]. }
    destruct (sks_ T1 T2 h A1) as [e0|] eqn:Eb.
    { injection H as <-. unfold ptv_sks_check in Eb.
      destruct (ptc_first_some _ _ _ Eb) as [p [Hp Hf]].
      destruct (psi_ T1 T2 h (fst p)) as [u|e1] eqn:Ep; [discriminate |].
      injection Hf as <-. exact (ptc_psi_fail _ _ Ep). }
    destruct (teqs_ T1 A1 T2 h o) as [qs|e1] eqn:Ec.
    - destruct (ptv_first (teqchk T2 dp o) qs) as [e0|] eqn:Ed; [|discriminate].
      injection H as <-.
      destruct (ptc_first_some _ _ _ Ed) as [q [Hq Hc]].
      exact (ptc_chk_fail q _ (ptc_teqs_src qs Ec q Hq) Hc).
    - injection H as <-.
      destruct (ptc_teqs_inr _ Ec) as [[t [j [Hx Hk]]]|[l [r [Hin Hk]]]].
      + exact (ptc_row_fail t j _ Hx Hk).
      + exact (ptc_talg_fail l r _ Hin Hk).
  Qed.

End PiTransValidProof.

(* ------------------------------------------------------------------ *)
(* The two statements about check 3.                                   *)
(* ------------------------------------------------------------------ *)

Theorem pi_trans_valid_ok_iff_proof : pi_trans_valid_ok_iff.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Obj_eq_dec dI1 dI2 fuel h o.
  cbv zeta. unfold pi_trans_valid.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen1_eq_dec
              dI1 fuel (Spec.base_transform.tf_src h)) as [T1|w] eqn:S1.
  - destruct (Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h))
                T1) as [A1|w] eqn:S2.
    + destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen2_eq_dec dI2 fuel (Spec.base_transform.tf_dst h))
        as [T2|w] eqn:S3.
      * split.
        -- intro H. exists T1, A1, T2.
           refine (conj _ (conj _ (conj _ _)));
             [first [reflexivity | assumption] | first [reflexivity | assumption]
             | first [reflexivity | assumption]
             | apply ptc_tables_ok_respects; exact H].
        -- intros [T1' [A1' [T2' [H1 [H2 [H3 H4]]]]]].
           injection H1 as <-.
           rewrite S2 in H2. injection H2 as <-.
           injection H3 as <-.
           apply ptc_respects_tables_ok. exact H4.
      * split; [discriminate |].
        intros [T1' [A1' [T2' [H1 [H2 [H3 H4]]]]]].
        discriminate H3.
    + split; [discriminate |].
      intros [T1' [A1' [T2' [H1 [H2 [H3 H4]]]]]].
      injection H1 as <-. rewrite S2 in H2. discriminate H2.
  - split; [discriminate |].
    intros [T1' [A1' [T2' [H1 [H2 [H3 H4]]]]]].
    discriminate H1.
Qed.

Theorem pi_trans_valid_refusals_proof : pi_trans_valid_refusals.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Obj_eq_dec dI1 dI2 fuel h o e.
  cbv zeta. unfold pi_trans_valid.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen1_eq_dec
              dI1 fuel (Spec.base_transform.tf_src h)) as [T1|w] eqn:S1.
  - destruct (Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
                (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h))
                T1) as [A1|w] eqn:S2.
    + destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen2_eq_dec dI2 fuel (Spec.base_transform.tf_dst h))
        as [T2|w] eqn:S3.
      * intro H. apply ptc_tables_bad in H.
        destruct e; try (exfalso; exact H);
          refine (ex_intro _ T1 (ex_intro _ A1 (ex_intro _ T2
                   (conj _ (conj _ (conj _ H))))));
          first [reflexivity | assumption].
      * intro H. injection H as <-.
        refine (ex_intro _ T1 (ex_intro _ A1 (conj _ (conj _ _))));
          first [reflexivity | assumption].
    + intro H. injection H as <-. refine (ex_intro _ T1 (conj _ _)); first [reflexivity | assumption].
  - intro H. injection H as <-. reflexivity.
Qed.

Print Assumptions pi_trans_valid_ok_iff_proof.
Print Assumptions pi_trans_valid_refusals_proof.
