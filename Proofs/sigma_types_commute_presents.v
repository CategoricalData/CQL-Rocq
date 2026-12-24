(* Piece sigma-types-commute: both finished runs give correct tables. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_instance Spec.base_collage
  Spec.base_decide Spec.base_saturate Spec.base_saturate_correct
  Spec.sigma_tables Spec.sigma_types_iff.
From CqlCoq Require Proofs.base_saturate_correct Proofs.sigma_sat_presents.
Set Warnings "-register-all".

Lemma presents_of_saturate {V Ty En Sym Fk Att Gen Sk Obj : Type}
  (Vd : forall x y : V, {x = y} + {x <> y})
  (Tyd : forall x y : Ty, {x = y} + {x <> y})
  (Symd : forall x y : Sym, {x = y} + {x <> y})
  (Fkd : forall x y : Fk, {x = y} + {x <> y})
  (Attd : forall x y : Att, {x = y} + {x <> y})
  (Gend : forall x y : Gen, {x = y} + {x <> y})
  (Skd : forall x y : Sk, {x = y} + {x <> y})
  (Objd : forall x y : Obj, {x = y} + {x <> y})
  (End : forall x y : En, {x = y} + {x <> y})
  (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
  (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
  (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  col_decider_right Vd Tyd Symd Fkd Attd Gend Skd Objd End d ->
  saturate_inst End Fkd Gend d fuel I = run_ok T ->
  sat_presents Vd Tyd Symd Fkd Attd Gend Skd Objd End I T.
Proof.
  intros Hd H. pose proof H as H0.
  unfold saturate_inst, saturate in H.
  destruct (sat_en_collage (inst_sch I) (inst_collage I)) as [Z|w] eqn:EZ;
    [|discriminate].
  destruct (d fuel Z) as [q|why] eqn:Eq; [|discriminate].
  exact (Proofs.base_saturate_correct.saturate_correct_proof
           V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
           d fuel I Z q T EZ Eq (Hd fuel Z q Eq) H0).
Qed.

Lemma presents_of_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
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
  (dv : Spec.base_diverge_guard.diverge_opts)
  (d : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
  (fuel : nat) (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
  (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) :
  col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
  sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dv d fuel M I = sgt_ok o ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres o) (sgt_out_tables o).
Proof.
  intros Hd H.
  exact (Proofs.sigma_sat_presents.sigma_sat_presents_proof
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
           V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           dv d fuel M I o Hd H).
Qed.
