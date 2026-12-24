(* Proofs for piece declare-monotone (Spec/declare_monotone.v).
   Helpers first; then one <thm>_proof per named proposition.
   Sort and provability monotonicity at pi_declare reuse ks_wv_mono and
   pv_mono of Proofs/map_trans_respects_tables.v (pi_declare Z l is
   with_vals Z l by reflexivity, sigma_types_iff.v). No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_collage Spec.base_decide_free
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_instance
  Spec.base_sig Spec.base_term_type Spec.pi_inst Spec.pi_universal
  Spec.sigma_types_iff Spec.declare_monotone.
From CqlCoq Require Import Proofs.map_trans_respects_tables.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Helpers: how pi_declare composes.                                   *)
(* ------------------------------------------------------------------ *)

Section Helpers.

  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.

  Lemma dm_pd_nil : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj),
    Spec.pi_inst.pi_declare Z [] = Z.
  Proof.
    intros [s e a f g k eqs]. unfold Spec.pi_inst.pi_declare. cbn.
    rewrite app_nil_r. reflexivity.
  Qed.

  Lemma dm_pd_app : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
      (l1 l2 : list (Obj * Ty)),
    Spec.pi_inst.pi_declare (Spec.pi_inst.pi_declare Z l1) l2
    = Spec.pi_inst.pi_declare Z (l1 ++ l2).
  Proof.
    intros Z l1 l2. unfold Spec.pi_inst.pi_declare. cbn.
    rewrite map_app, app_assoc. reflexivity.
  Qed.

  Lemma dm_pd_dec : forall (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (js : list (Obj * Ty)),
    Spec.pi_inst.pi_dec_collage IP js
    = Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage IP) js.
  Proof.
    intros IP [|p js]; cbn.
    - symmetry. apply dm_pd_nil.
    - reflexivity.
  Qed.

  Lemma dm_pd_compose : forall (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (js0 js : list (Obj * Ty)),
    Spec.pi_inst.pi_declare (Spec.pi_inst.pi_dec_collage IP js0) js
    = Spec.pi_inst.pi_dec_collage IP (js0 ++ js).
  Proof.
    intros IP js0 js.
    rewrite (dm_pd_dec IP js0), dm_pd_app, (dm_pd_dec IP (js0 ++ js)).
    reflexivity.
  Qed.

  Lemma dm_pd_tys : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
      (l : list (Obj * Ty)),
    Spec.base_decide_free.kb_tys
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l))
    = Spec.base_decide_free.kb_tys (Spec.base_saturate_correct.col_theory Z).
  Proof.
    intros Z l.
    unfold Spec.base_saturate_correct.col_theory, Spec.base_collage.col_to_kb,
      Spec.base_collage.kb_tys_of, Spec.pi_inst.pi_declare. cbn. reflexivity.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Helpers: monotonicity at pi_declare.                             *)
  (* ---------------------------------------------------------------- *)

  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}
          {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}
          {Symd : forall x y : Sym, {x = y} + {x <> y}}
          {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}
          {Attd : forall x y : Att, {x = y} + {x <> y}}
          {Gend : forall x y : Gen, {x = y} + {x <> y}}
          {Skd  : forall x y : Sk,  {x = y} + {x <> y}}
          {Objd : forall x y : Obj, {x = y} + {x <> y}}
          {Endd : forall x y : En,  {x = y} + {x <> y}}.

  Lemma dm_pd_sort : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
      (l1 l2 : list (Obj * Ty)) (c : Spec.base_decide.dp_ctx V Ty En)
      (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) (s : Ty + En),
    incl l1 l2 ->
    Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l1)) c t
      = Some s ->
    Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l2)) c t
      = Some s.
  Proof.
    intros Z l1 l2 c t s Hi H.
    exact (ks_wv_mono Z l1 l2 c t s Hi H).
  Qed.

  Lemma dm_pd_provable : forall (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
      (l1 l2 : list (Obj * Ty)) (c : Spec.base_decide.dp_ctx V Ty En)
      (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    incl l1 l2 ->
    Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l1)) c u v ->
    Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z l2)) c u v.
  Proof.
    intros Z l1 l2 c u v Hi H.
    exact (pv_mono Z l1 l2 Hi c u v H).
  Qed.

  (* pu_th_with is the theory of pi_declare on I's collage, with the
     list dm_declared gives. *)
  Lemma dm_pu_th : forall (Cls : Type) (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (js : list (Obj * Ty)) (ts : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)),
    Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec P js ts
    = Spec.base_saturate_correct.col_theory
        (Spec.pi_inst.pi_declare (Spec.base_collage.inst_collage P)
           (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec P js ts)).
  Proof.
    intros Cls java_tys obj_test Ty_eq_dec P js ts.
    unfold Spec.pi_universal.pu_th_with, Spec.declare_monotone.dm_declared.
    rewrite dm_pd_dec. reflexivity.
  Qed.

  (* js1 ++ X is included in js2 ++ X when js1 is included in js2. *)
  Lemma dm_incl_app : forall (A : Type) (l1 l2 X : list A),
    incl l1 l2 -> incl (l1 ++ X) (l2 ++ X).
  Proof.
    intros A l1 l2 X Hi a Ha. apply in_app_iff in Ha. apply in_app_iff.
    destruct Ha as [Ha | Ha].
    - left. apply Hi. exact Ha.
    - right. exact Ha.
  Qed.

End Helpers.

(* ------------------------------------------------------------------ *)
(* The eleven propositions of Spec/declare_monotone.v.                 *)
(* ------------------------------------------------------------------ *)

Lemma declare_monotone_nil_proof : declare_monotone_nil.
Proof.
  unfold declare_monotone_nil. intros V Ty En Sym Fk Att Gen Sk Obj Z.
  apply dm_pd_nil.
Qed.

Lemma declare_monotone_app_proof : declare_monotone_app.
Proof.
  unfold declare_monotone_app. intros V Ty En Sym Fk Att Gen Sk Obj Z l1 l2.
  apply dm_pd_app.
Qed.

Lemma declare_monotone_dec_collage_proof : declare_monotone_dec_collage.
Proof.
  unfold declare_monotone_dec_collage. intros V Ty En Sym Fk Att Gen Sk Obj IP js.
  apply dm_pd_dec.
Qed.

Lemma declare_monotone_compose_proof : declare_monotone_compose.
Proof.
  unfold declare_monotone_compose. intros V Ty En Sym Fk Att Gen Sk Obj IP js0 js.
  apply dm_pd_compose.
Qed.

Lemma declare_monotone_tys_proof : declare_monotone_tys.
Proof.
  unfold declare_monotone_tys. intros V Ty En Sym Fk Att Gen Sk Obj Z l.
  apply dm_pd_tys.
Qed.

Lemma declare_monotone_sort_proof : declare_monotone_sort.
Proof.
  unfold declare_monotone_sort.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    Z l1 l2 c t s Hi H.
  exact (dm_pd_sort Z l1 l2 c t s Hi H).
Qed.

Lemma declare_monotone_provable_proof : declare_monotone_provable.
Proof.
  unfold declare_monotone_provable.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd Endd
    Z l1 l2 c u v Hi H.
  exact (dm_pd_provable Z l1 l2 c u v Hi H).
Qed.

Lemma declare_monotone_th_with_sort_proof : declare_monotone_th_with_sort.
Proof.
  unfold declare_monotone_th_with_sort.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 ts1 ts2 c t s Hi H.
  rewrite !dm_pu_th in H |- *.
  exact (dm_pd_sort (Spec.base_collage.inst_collage P) _ _ c t s Hi H).
Qed.

Lemma declare_monotone_th_with_provable_proof : declare_monotone_th_with_provable.
Proof.
  unfold declare_monotone_th_with_provable.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 ts1 ts2 c u v Hi H.
  rewrite !dm_pu_th in H |- *.
  exact (dm_pd_provable (Spec.base_collage.inst_collage P) _ _ c u v Hi H).
Qed.

Lemma declare_monotone_sort_with_proof : declare_monotone_sort_with.
Proof.
  unfold declare_monotone_sort_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 u s Hi H.
  assert (TH := declare_monotone_th_with_sort_proof).
  unfold declare_monotone_th_with_sort in TH.
  apply (TH V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 [u] [u] [] u s).
  - exact (dm_incl_app _ js1 js2 _ Hi).
  - exact H.
Qed.

Lemma declare_monotone_eq_with_proof : declare_monotone_eq_with.
Proof.
  unfold declare_monotone_eq_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 u v Hi H.
  assert (TH := declare_monotone_th_with_provable_proof).
  unfold declare_monotone_th_with_provable in TH.
  apply (TH V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd Endd P js1 js2 [u; v] [u; v] [] u v).
  - exact (dm_incl_app _ js1 js2 _ Hi).
  - exact H.
Qed.
