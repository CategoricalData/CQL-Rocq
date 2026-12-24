(* Proofs for piece sigma-tables. Statements: Spec/sigma_tables.v
  . For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas (prefix sgt_) come first: the two guarded-saturation
   inversions, the key-list transfer along the generator relation of
   sigma_pres, and the decomposition of an ok answer. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.sigma_pres Spec.sigma_tables
  Proofs.sigma_pres Proofs.base_saturate.

(* ------------------------------------------------------------------ *)
(* Guarded saturation: the two ways it can be read off.               *)
(* ------------------------------------------------------------------ *)

Lemma sgt_sg_run_ok_inv {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (dv : diverge_opts)
  (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate_guarded En_eq_dec Fk_eq_dec Gen_eq_dec dv d fuel sc C = gr_run (run_ok T) ->
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C = run_ok dv_ok /\
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T.
Proof.
  intro H. unfold saturate_guarded in H.
  case_eq (diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C);
    [intros v Hdg | intros w Hdg]; rewrite Hdg in H; simpl in H.
  - destruct v as [ | fk].
    + injection H as H'. split; [reflexivity | exact H'].
    + first [discriminate H | (injection H as H'; discriminate H')].
  - first [discriminate H | (injection H as H'; discriminate H')].
Qed.

Lemma sgt_sg_may_inv {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (dv : diverge_opts)
  (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj) (fk : Fk) :
  saturate_guarded En_eq_dec Fk_eq_dec Gen_eq_dec dv d fuel sc C = gr_may_diverge fk ->
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C = run_ok (dv_may_diverge fk).
Proof.
  intro H. unfold saturate_guarded in H.
  case_eq (diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C);
    [intros v Hdg | intros w Hdg]; rewrite Hdg in H; simpl in H.
  - destruct v as [ | fk0].
    + first [discriminate H | (injection H as H'; discriminate H')].
    + injection H as H'. subst fk0. reflexivity.
  - first [discriminate H | (injection H as H'; discriminate H')].
Qed.

Lemma sgt_sg_may_intro {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (dv : diverge_opts)
  (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj) (fk : Fk) :
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C = run_ok (dv_may_diverge fk) ->
  saturate_guarded En_eq_dec Fk_eq_dec Gen_eq_dec dv d fuel sc C = gr_may_diverge fk.
Proof.
  intro Hdg. unfold saturate_guarded. rewrite Hdg. reflexivity.
Qed.

Lemma sgt_sg_run_ok_intro {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (dv : diverge_opts)
  (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C = run_ok dv_ok ->
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  saturate_guarded En_eq_dec Fk_eq_dec Gen_eq_dec dv d fuel sc C = gr_run (run_ok T).
Proof.
  intros Hdg Hs. unfold saturate_guarded. rewrite Hdg. simpl. rewrite Hs. reflexivity.
Qed.

(* With diverge_warn false the check never refuses. *)
Lemma sgt_dg_warn_false {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (dv : diverge_opts) (sc : schema V Ty En Sym Fk Att Obj)
  (C : collage V Ty En Sym Fk Att Gen Sk Obj) (fk : Fk) :
  dv_warn dv = false ->
  diverge_guard En_eq_dec Fk_eq_dec Gen_eq_dec dv sc C <> run_ok (dv_may_diverge fk).
Proof.
  intro Hw. unfold diverge_guard.
  destruct (sat_en_collage sc C) as [zzz | w].
  - intro H. rewrite Hw in H. injection H as H'.
    unfold check_termination in H'. simpl in H'. discriminate H'.
  - intro H. first [discriminate H | (injection H as H'; discriminate H')].
Qed.

(* ------------------------------------------------------------------ *)
(* Generator rows, transferred along sigma_pres's generator relation. *)
(* ------------------------------------------------------------------ *)

Lemma sgt_key_forall2 {Gen En1 En2 : Type}
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (f : En1 -> option En2) :
  forall (l : list (Gen * En1)) (l' : list (Gen * En2)) (g : Gen) (e : En1),
    Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
        fst p' = fst p /\ f (snd p) = Some (snd p')) l l' ->
    key_lookup Gen_eq_dec g l = Some e ->
    exists e', f e = Some e' /\ key_lookup Gen_eq_dec g l' = Some e'.
Proof.
  intros l l' g e Hf.
  induction Hf as [ | [g0 e0] [g1 e1] l1 l2 [Hg He] Hf IH]; intro Hk.
  - simpl in Hk. discriminate Hk.
  - cbn in Hg, He. subst g1.
    simpl in Hk.
    destruct (Gen_eq_dec g g0) as [Heq | Hne].
    + subst g0. injection Hk as <-. exists e1. split; [exact He | ].
      simpl. destruct (Gen_eq_dec g g) as [_ | Hn]; [reflexivity | contradiction].
    + destruct (IH Hk) as [e' [Hfe Hk']]. exists e'. split; [exact Hfe | ].
      simpl. destruct (Gen_eq_dec g g0) as [Heq | _]; [contradiction | exact Hk'].
Qed.

Lemma sgt_key_in_first_keys {K X : Type}
  (K_eq_dec : forall x y : K, {x = y} + {x <> y}) :
  forall (l : list (K * X)) (k : K) (v : X),
    key_lookup K_eq_dec k l = Some v -> In (k, v) (first_keys K_eq_dec l).
Proof.
  induction l as [ | [k0 v0] l IH]; intros k v H; simpl in H.
  - first [discriminate H | (injection H as H'; discriminate H')].
  - simpl. destruct (K_eq_dec k k0) as [Heq | Hne].
    + injection H as <-. subst k0. left. reflexivity.
    + right. apply filter_In. split.
      * apply IH. exact H.
      * simpl. destruct (K_eq_dec k k0) as [Heq | _]; [contradiction | reflexivity].
Qed.

(* ------------------------------------------------------------------ *)
(* An ok answer, taken apart.                                          *)
(* ------------------------------------------------------------------ *)

Lemma sgt_ok_parts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
  (dv : diverge_opts)
  (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
               (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuel : nat)
  (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dv d fuel M I = sgt_ok o ->
  sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
    = sp_ok (sgt_out_pres o) /\
  sgt_out_col o = sigma_collage (sgt_out_pres o) /\
  saturate_guarded En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
    (inst_sch (sgt_out_pres o)) (sgt_out_col o) = gr_run (run_ok (sgt_out_tables o)) /\
  talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch (sgt_out_pres o)) (sgt_out_col o)
    (sgt_out_tables o) = ta_ok (sgt_out_talg o).
Proof.
  intro H. unfold sigma_tables in H.
  case_eq (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I);
    [intros J HP | intros e0 HP]; rewrite HP in H; simpl in H.
  - case_eq (saturate_guarded En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
               (inst_sch J) (sigma_collage J));
      [intros fk Hs | intros r Hs]; rewrite Hs in H; simpl in H.
    + first [discriminate H | (injection H as H'; discriminate H')].
    + destruct r as [T | w]; simpl in H.
      * case_eq (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                   Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                   (inst_sch J) (sigma_collage J) T);
          [intros A Ht | intros w' Ht]; rewrite Ht in H; simpl in H.
        -- injection H as <-. simpl.
           repeat split; first [reflexivity | assumption].
        -- first [discriminate H | (injection H as H'; discriminate H')].
      * first [discriminate H | (injection H as H'; discriminate H')].
  - first [discriminate H | (injection H as H'; discriminate H')].
Qed.

(* ------------------------------------------------------------------ *)
(* The statements.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma sigma_tables_ok_iff_proof : sigma_tables_ok_iff.
Proof.
  unfold sigma_tables_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I o.
  split.
  - intro H.
    destruct (sgt_ok_parts V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
                Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                Obj_eq_dec dv d fuel M I o H)
      as [HP [Hc [Hsg Ht]]].
    destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I
                (sgt_out_pres o)) HP) as [Hsch _].
    destruct (sgt_sg_run_ok_inv En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
                (inst_sch (sgt_out_pres o)) (sgt_out_col o) (sgt_out_tables o) Hsg)
      as [Hdg Hsat].
    rewrite Hsch in Hdg, Hsat, Ht.
    split; [exact HP | ].
    split; [exact Hc | ].
    split; [exact Hdg | ].
    split; [exact Hsat | exact Ht].
  - intros [HP [Hc [Hdg [Hsat Ht]]]].
    destruct o as [Jo Co To Ao]. cbn [sgt_out_pres sgt_out_col sgt_out_tables sgt_out_talg] in *.
    subst Co.
    destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I Jo) HP)
      as [Hsch _].
    rewrite <- Hsch in Hdg, Hsat, Ht.
    unfold sigma_tables. rewrite HP. simpl.
    rewrite (sgt_sg_run_ok_intro En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
               (inst_sch Jo) (sigma_collage Jo) To Hdg Hsat).
    rewrite Ht. reflexivity.
Qed.

Lemma sigma_tables_sat_stop_iff_proof : sigma_tables_sat_stop_iff.
Proof.
  unfold sigma_tables_sat_stop_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I w.
  split.
  - intro H. unfold sigma_tables in H.
    case_eq (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I);
      [intros J HP | intros e0 HP]; rewrite HP in H; simpl in H.
    + case_eq (saturate_guarded En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
                 (inst_sch J) (sigma_collage J));
        [intros fk Hs | intros r Hs]; rewrite Hs in H; simpl in H.
      * exfalso. congruence.
      * destruct r as [T | w']; simpl in H.
        -- case_eq (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                     (inst_sch J) (sigma_collage J) T);
             [intros A Ht | intros w'' Ht]; rewrite Ht in H; simpl in H.
           ++ exfalso. congruence.
           ++ exfalso. congruence.
        -- assert (Hw : w' = w) by congruence. subst w'.
           destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
               Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) HP)
             as [Hsch _].
           exists J. split; [reflexivity | ].
           rewrite Hsch in Hs. exact Hs.
    + exfalso. congruence.
  - intros [J [HP Hs]].
    destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) HP)
      as [Hsch _].
    unfold sigma_tables. rewrite HP. simpl.
    rewrite Hsch. rewrite Hs. reflexivity.
Qed.

Lemma sigma_tables_pres_error_proof : sigma_tables_pres_error.
Proof.
  unfold sigma_tables_pres_error.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I e H.
  unfold sigma_tables. rewrite H. reflexivity.
Qed.

Lemma sigma_tables_diverge_iff_proof : sigma_tables_diverge_iff.
Proof.
  unfold sigma_tables_diverge_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I fk.
  split.
  - intro H. unfold sigma_tables in H.
    case_eq (sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I);
      [intros J HP | intros e0 HP]; rewrite HP in H; simpl in H.
    + case_eq (saturate_guarded En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
                 (inst_sch J) (sigma_collage J));
        [intros fk' Hs | intros r Hs]; rewrite Hs in H; simpl in H.
      * assert (Hfk : fk' = fk) by congruence.
        destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
            Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) HP)
          as [Hsch _].
        exists J. split; [reflexivity | ].
        rewrite <- Hsch. rewrite <- Hfk.
        exact (sgt_sg_may_inv En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
                 (inst_sch J) (sigma_collage J) _ Hs).
      * destruct r as [T | w']; simpl in H.
        -- case_eq (talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                     Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                     (inst_sch J) (sigma_collage J) T);
             [intros A Ht | intros w'' Ht]; rewrite Ht in H; simpl in H.
           ++ exfalso. congruence.
           ++ exfalso. congruence.
        -- exfalso. congruence.
    + exfalso. congruence.
  - intros [J [HP Hdg]].
    destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) HP)
      as [Hsch _].
    rewrite <- Hsch in Hdg.
    unfold sigma_tables. rewrite HP. simpl.
    rewrite (sgt_sg_may_intro En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
               (inst_sch J) (sigma_collage J) fk Hdg).
    reflexivity.
Qed.

Lemma sigma_tables_gen_rows_proof : sigma_tables_gen_rows.
Proof.
  unfold sigma_tables_gen_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I o g e H Hin.
  destruct (sgt_ok_parts V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
              Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec dv d fuel M I o H)
    as [HP [Hc [Hsg Ht]]].
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I (sgt_out_pres o)) HP)
    as [Hsch [_ [Hg _]]].
  destruct (sgt_sg_run_ok_inv En2_eq_dec Fk2_eq_dec Gen_eq_dec dv d fuel
              (inst_sch (sgt_out_pres o)) (sgt_out_col o) (sgt_out_tables o) Hsg)
    as [_ Hsat].
  rewrite Hc, Hsch in Hsat.
  pose proof (first_keys_key _ _ Gen_eq_dec _ _ _ Hin) as Hk.
  destruct (sgt_key_forall2 Gen_eq_dec (map_en_img En1_eq_dec M)
              (inst_gens I) (inst_gens (sgt_out_pres o)) g e Hg Hk)
    as [e' [Hfe Hk']].
  assert (Hin2 : In (g, e') (first_keys Gen_eq_dec
                   (col_gens (sigma_collage (sgt_out_pres o))))).
  { exact (sgt_key_in_first_keys Gen_eq_dec _ g e' Hk'). }
  destruct (saturate_gens_have_rows_proof V Ty En2 Sym Fk2 Att2 Gen Sk Obj
              En2_eq_dec Fk2_eq_dec Gen_eq_dec d fuel (map_dst M)
              (sigma_collage (sgt_out_pres o)) (sgt_out_tables o) g e' Hsat Hin2)
    as [x [tg [Hx Hr]]].
  exists e', x, tg. split; [exact Hfe | split; [exact Hx | exact Hr]].
Qed.

Lemma sigma_tables_no_warn_proof : sigma_tables_no_warn.
Proof.
  unfold sigma_tables_no_warn.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I fk Hw H.
  destruct (proj1 (sigma_tables_diverge_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
      Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M I fk) H) as [J [HP Hdg]].
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I J) HP)
    as [Hsch _].
  rewrite <- Hsch in Hdg.
  exact (sgt_dg_warn_false En2_eq_dec Fk2_eq_dec Gen_eq_dec dv (inst_sch J)
           (sigma_collage J) fk Hw Hdg).
Qed.

Print Assumptions sigma_tables_ok_iff_proof.
Print Assumptions sigma_tables_sat_stop_iff_proof.
Print Assumptions sigma_tables_pres_error_proof.
Print Assumptions sigma_tables_gen_rows_proof.
Print Assumptions sigma_tables_diverge_iff_proof.
Print Assumptions sigma_tables_no_warn_proof.
