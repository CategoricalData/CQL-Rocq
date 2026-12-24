(* Proofs for piece pu-eq-with-trans (Spec/pu_eq_with_trans.v).
   Helper first; then one <thm>_proof per named proposition.
   The argument: both premises are provable in their own theories, and
   Proofs.declare_monotone.declare_monotone_th_with_provable moves each
   to the common theory pu_th_with P js [u; v; w] (or the theory of
   ts), since that theory declares at least as much. Then pv_trans /
   pv_symm of provable combine them. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_sound Spec.base_instance Spec.pi_universal
  Spec.declare_monotone Spec.pu_eq_with_trans Proofs.declare_monotone.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Helper: a longer judged-term list declares at least as much.        *)
(* ------------------------------------------------------------------ *)

Lemma dm_declared_incl_ts {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    (ts1 ts2 : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)) :
  incl ts1 ts2 ->
  incl (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec P js ts1)
       (Spec.declare_monotone.dm_declared java_tys obj_test Ty_eq_dec P js ts2).
Proof.
  intros Hts p Hp. unfold Spec.declare_monotone.dm_declared,
    Spec.pi_universal.pu_term_values in *.
  apply in_app_or in Hp. apply in_or_app.
  destruct Hp as [Hp|Hp]; [left; exact Hp|right].
  apply filter_In in Hp. destruct Hp as [Hp Ha]. apply filter_In.
  split; [|exact Ha].
  apply in_flat_map in Hp. destruct Hp as (t & Ht & Hpt).
  apply in_flat_map. exists t. split; [apply Hts; exact Ht|exact Hpt].
Qed.

(* ------------------------------------------------------------------ *)
(* Transitivity, in the common theory of the three terms.             *)
(* ------------------------------------------------------------------ *)

Lemma pu_eq_with_trans_proof : Spec.pu_eq_with_trans.pu_eq_with_trans.
Proof.
  unfold Spec.pu_eq_with_trans.pu_eq_with_trans, Spec.pi_universal.pu_eq_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd End P js u v w H1 H2.
  apply Spec.base_decide_sound.pv_trans with (t' := v).
  - refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test
              Vd Tyd Symd Fkd Attd Gend Skd Objd End P js js [u; v] [u; v; w]
              [] u v _ H1).
    apply dm_declared_incl_ts. intros t Ht. simpl in *. tauto.
  - refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
              _ _ _ _ _ _ _ _ _ _ java_tys obj_test
              Vd Tyd Symd Fkd Attd Gend Skd Objd End P js js [v; w] [u; v; w]
              [] v w _ H2).
    apply dm_declared_incl_ts. intros t Ht. simpl in *. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Transitivity, in any theory declaring the three terms' values.     *)
(* ------------------------------------------------------------------ *)

Lemma pu_eq_with_trans_in_proof : Spec.pu_eq_with_trans.pu_eq_with_trans_in.
Proof.
  unfold Spec.pu_eq_with_trans.pu_eq_with_trans_in.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd End P js js' ts u v w Hi H1 H2.
  refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test
            Vd Tyd Symd Fkd Attd Gend Skd Objd End P js js' [u; v; w] ts
            [] u w Hi _).
  exact (pu_eq_with_trans_proof _ _ _ _ _ _ _ _ _ _ java_tys obj_test
           Vd Tyd Symd Fkd Attd Gend Skd Objd End P js u v w H1 H2).
Qed.

(* ------------------------------------------------------------------ *)
(* Symmetry.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma pu_eq_with_symm_proof : Spec.pu_eq_with_trans.pu_eq_with_symm.
Proof.
  unfold Spec.pu_eq_with_trans.pu_eq_with_symm, Spec.pi_universal.pu_eq_with.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
    Vd Tyd Symd Fkd Attd Gend Skd Objd End P js u v H.
  apply Spec.base_decide_sound.pv_symm.
  refine (Proofs.declare_monotone.declare_monotone_th_with_provable_proof
            _ _ _ _ _ _ _ _ _ _ java_tys obj_test
            Vd Tyd Symd Fkd Attd Gend Skd Objd End P js js [u; v] [v; u]
            [] u v _ H).
  apply dm_declared_incl_ts. intros t Ht. simpl in *. tauto.
Qed.
