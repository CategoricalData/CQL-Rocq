(* Proofs for piece sd-counit. Statements: Spec/sd_counit.v.
   For each proposition <thm> of the spec, a term <thm>_proof: <thm>.
   Helpers, in order: an assoc_lookup fact, Forall2 facts, facts about the
   run plumbing (sdc_bind, sdc_map, sd_counit_gen, sd_counit_sk), and one
   inversion of sd_counit (sd_counit_inv) that all three propositions use. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.sd_counit Spec.base_term_type.
Set Warnings "-register-all".

(* As in the spec file: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.

(* ------------------------------------------------------------------ *)
(* Lists.                                                              *)
(* ------------------------------------------------------------------ *)

(* The first entry for k is v when v is the only value k has. *)
Lemma assoc_first : forall (K X : Type) (Kd : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X),
  In (k, v) l -> (forall v', In (k, v') l -> v' = v) ->
  Spec.base_term_type.assoc_lookup Kd k l = Some v.
Proof.
  intros K X Kd l. induction l as [|[k' v'] l IH]; intros k v Hin Huniq.
  - contradiction.
  - cbn [Spec.base_term_type.assoc_lookup]. destruct (Kd k k') as [Hk|Hne].
    + subst k'. f_equal. apply Huniq. left. reflexivity.
    + apply IH.
      * destruct Hin as [Heq|Hin]; [| exact Hin].
        injection Heq as Hk _. exfalso. apply Hne. symmetry. exact Hk.
      * intros v'' Hv. apply Huniq. right. exact Hv.
Qed.

Lemma F2_in_l : forall (A B : Type) (Q : A -> B -> Prop) (l : list A) (bs : list B),
  Forall2 Q l bs -> forall a, In a l -> exists b, In b bs /\ Q a b.
Proof.
  intros A B Q l bs H. induction H as [|x y l1 l2 Hxy H IH]; intros a Ha.
  - contradiction.
  - destruct Ha as [<-|Ha].
    + exists y. split; [left; reflexivity | exact Hxy].
    + destruct (IH a Ha) as [b [Hb Hq]]. exists b. split; [right; exact Hb | exact Hq].
Qed.

Lemma F2_in_r : forall (A B : Type) (Q : A -> B -> Prop) (l : list A) (bs : list B),
  Forall2 Q l bs -> forall b, In b bs -> exists a, In a l /\ Q a b.
Proof.
  intros A B Q l bs H. induction H as [|x y l1 l2 Hxy H IH]; intros b Hb.
  - contradiction.
  - destruct Hb as [<-|Hb].
    + exists x. split; [left; reflexivity | exact Hxy].
    + destruct (IH b Hb) as [a [Ha Hq]]. exists a. split; [right; exact Ha | exact Hq].
Qed.

Lemma F2_map_fst : forall (X Y Z : Type) (R : X * Y -> X * Z -> Prop)
    (l : list (X * Y)) (bs : list (X * Z)),
  Forall2 (fun p q => fst q = fst p /\ R p q) l bs -> map fst bs = map fst l.
Proof.
  intros X Y Z R l bs H. induction H as [|x y l1 l2 [Hf _] H IH].
  - reflexivity.
  - cbn. rewrite IH, Hf. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The run plumbing of sd_counit.v.                                    *)
(* ------------------------------------------------------------------ *)

Lemma sdc_bind_ok : forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type)
    (r : sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B) (b : B),
  sdc_bind r f = sdr_ok b -> exists a, r = sdr_ok a /\ f a = sdr_ok b.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B r f b H.
  destruct r as [a|w].
  - exists a. split; [reflexivity | exact H].
  - cbn in H. discriminate.
Qed.

Lemma sdc_map_cons_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    {f : A -> sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B}
    {a : A} {l : list A} {bs : list B}
    (H : sdc_map f (a :: l) = sdr_ok bs) :
  exists b bs', f a = sdr_ok b /\ sdc_map f l = sdr_ok bs' /\ bs = b :: bs'.
Proof.
  cbn [sdc_map] in H.
  revert H. destruct (f a) as [b|w] eqn:Ha; intro H.
  - revert H. destruct (sdc_map f l) as [bs'|w'] eqn:Hl; intro H; cbn in H.
    + injection H as <-. exists b, bs'. split; [reflexivity | split; [reflexivity | reflexivity]].
    + discriminate.
  - cbn in H. discriminate.
Qed.

Lemma sdc_map_F2 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    {f : A -> sd_counit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B}
    {Q : A -> B -> Prop} (Hf : forall a b, f a = sdr_ok b -> Q a b) :
  forall (l : list A) (bs : list B), sdc_map f l = sdr_ok bs -> Forall2 Q l bs.
Proof.
  induction l as [|a l IH]; intros bs Hm.
  - cbn in Hm. injection Hm as <-. constructor.
  - destruct (sdc_map_cons_inv Hm)
      as [b [bs' [Ha [Hl Hbs]]]].
    subst bs. constructor; [apply Hf; exact Ha | apply IH; exact Hl].
Qed.

(* sd_counit_gen: the pair it returns has the same row, and the image is
   J's representative of that row. *)
Lemma sd_counit_gen_rel {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (p : Spec.delta_inst.delta_row En1 * En2)
    (q : Spec.delta_inst.delta_row En1 * Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj) :
  @sd_counit_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT p = sdr_ok q ->
  fst q = fst p /\ Spec.base_saturate.sat_repr JT (snd (fst p)) = Some (snd q).
Proof.
  destruct p as [r e]. destruct q as [r' t]. intro H.
  unfold sd_counit_gen in H. cbn [fst snd] in H.
  revert H. destruct (Spec.base_saturate.sat_repr JT (snd r)) as [t0|] eqn:Hr; intro H.
  - inversion H; subst. cbn. split; [reflexivity | exact Hr].
  - discriminate H.
Qed.

Lemma sd_counit_sk_rel {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (p : Spec.base_talg.talg_gen Sk Att2 * Ty)
    (q : Spec.base_talg.talg_gen Sk Att2 * Spec.base_term.term V Ty Sym Fk2 Att2 Gen Sk Obj) :
  @sd_counit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT p = sdr_ok q ->
  fst q = fst p /\
  Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT
    (Spec.base_term.t_sk (fst p)) = Spec.delta_inst.dl_ok (snd q).
Proof.
  destruct p as [y ty]. destruct q as [y' t']. intro H.
  unfold sd_counit_sk in H. cbn [fst snd] in H.
  revert H.
  destruct (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT
              (Spec.base_term.t_sk y)) as [t|w] eqn:Hr; intro H.
  - inversion H; subst. cbn. split; [reflexivity | exact Hr].
  - discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Inversion of a finished run.                                        *)
(* ------------------------------------------------------------------ *)

Lemma sd_counit_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
  {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
  {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
  {En1_eq_dec : forall x y : En1, {x = y} + {x <> y}}
  {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
  {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
  {En2_eq_dec : forall x y : En2, {x = y} + {x <> y}}
  {Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}}
  {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
  {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}
  {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
  {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
  {dv : Spec.base_diverge_guard.diverge_opts}
  {d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
          (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj
          (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
             (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj)}
  {fuel : nat}
  {M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj}
  {JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj}
  {JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj}
  {o : sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  (H : sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         dv d fuel M JP JT JA = sdr_ok o) :
  Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M JT JA = Spec.delta_inst.dl_ok (sdo_delta o) /\
  Spec.sigma_tables.sigma_tables
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec
    (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
    (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
    Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres (sdo_delta o))
    = Spec.sigma_tables.sgt_ok (sdo_sigma o) /\
  Forall2 (fun p q => fst q = fst p /\
             Spec.base_saturate.sat_repr JT (snd (fst p)) = Some (snd q))
    (Spec.base_instance.inst_gens (Spec.sigma_tables.sgt_out_pres (sdo_sigma o)))
    (Spec.base_transform.tf_gens (sdo_trans o)) /\
  Forall2 (fun p q => fst q = fst p /\
             Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT
               (Spec.base_term.t_sk (fst p)) = Spec.delta_inst.dl_ok (snd q))
    (Spec.base_instance.inst_sks (Spec.sigma_tables.sgt_out_pres (sdo_sigma o)))
    (Spec.base_transform.tf_sks (sdo_trans o)) /\
  Spec.base_transform.tf_src (sdo_trans o)
    = Spec.sigma_tables.sgt_out_pres (sdo_sigma o) /\
  Spec.base_transform.tf_dst (sdo_trans o) = JP.
Proof.
  unfold sd_counit in H.
  destruct (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              M JT JA) as [D|wd] eqn:Hd.
  - cbn -[sdc_map sdc_bind] in H.
    destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
                (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
                Obj_eq_dec dv d fuel M (Spec.delta_inst.dlo_pres D)) as [K|wsg] eqn:Hsg.
    + cbn -[sdc_map sdc_bind] in H.
      apply sdc_bind_ok in H as [gs [Hg H]].
      apply sdc_bind_ok in H as [ss [Hs H]].
      cbn beta in H.
      injection H as <-.
      cbn [sdo_delta sdo_sigma sdo_trans Spec.base_transform.tf_gens
           Spec.base_transform.tf_sks Spec.base_transform.tf_src
           Spec.base_transform.tf_dst].
      split; [first [exact Hd | reflexivity] |].
      split; [first [exact Hsg | reflexivity] |].
      split; [exact (sdc_map_F2 (f := @sd_counit_gen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT)
                       (fun a b H' => sd_counit_gen_rel JT a b H') _ _ Hg) |].
      split; [exact (sdc_map_F2 (f := @sd_counit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj JT)
                       (fun a b H' => sd_counit_sk_rel JT a b H') _ _ Hs) |].
      split; reflexivity.
    + cbn -[sdc_map sdc_bind] in H. discriminate.
  - cbn -[sdc_map sdc_bind] in H. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Proofs.                                                             *)
(* ------------------------------------------------------------------ *)

Lemma sd_counit_ends_proof : sd_counit_ends.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA o H.
  pose proof (sd_counit_inv H) as [Hd [Hs [Hg [Hk [Hsrc Hdst]]]]].
  cbv zeta.
  split; [exact Hd |].
  split; [exact Hs |].
  split; [exact Hsrc |].
  split; [exact Hdst |].
  split; [exact (F2_map_fst _ _ _ _ _ _ Hg) |].
  exact (F2_map_fst _ _ _ _ _ _ Hk).
Qed.

Lemma sd_counit_gen_img_proof : sd_counit_gen_img.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA o r e H Hin.
  pose proof (sd_counit_inv H) as [_ [_ [Hg _]]].
  destruct (F2_in_l _ _ _ _ _ Hg (r, e) Hin) as [q [Hq [Hfst Hrep]]].
  destruct q as [r' t]. cbn in Hfst, Hrep. subst r'.
  exists t. split; [exact Hrep |].
  unfold Spec.base_transform.tf_gen_img. apply assoc_first.
  - exact Hq.
  - intros v' Hv.
    destruct (F2_in_r _ _ _ _ _ Hg (r, v') Hv) as [a [_ [Hfa Hra]]].
    cbn in Hfa, Hra. rewrite <- Hfa in Hra.
    rewrite Hrep in Hra. injection Hra as Hv'. symmetry. exact Hv'.
Qed.

Lemma sd_counit_sk_img_proof : sd_counit_sk_img.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dv d fuel M JP JT JA o y ty H Hin.
  pose proof (sd_counit_inv H) as [_ [_ [_ [Hk _]]]].
  destruct (F2_in_l _ _ _ _ _ Hk (y, ty) Hin) as [q [Hq [Hfst Hrel]]].
  destruct q as [y' t]. cbn in Hfst, Hrel. subst y'.
  exists t. split; [exact Hrel |].
  unfold Spec.base_transform.tf_sk_img. apply assoc_first.
  - exact Hq.
  - intros v' Hv.
    destruct (F2_in_r _ _ _ _ _ Hk (y, v') Hv) as [a [_ [Hfa Hra]]].
    cbn in Hfa, Hra. rewrite <- Hfa in Hra.
    rewrite Hrel in Hra. injection Hra as Hv'. symmetry. exact Hv'.
Qed.
