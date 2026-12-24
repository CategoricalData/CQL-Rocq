(* Assembly for Spec.sigma_by_chase.sigma_by_chase_iso (r9 statement): the fourteen
   steps of Proofs/sigma_by_chase_iface.v give the theorem.*)

From Stdlib Require Import List Permutation.
From CqlCoq Require Import Spec.sigma_tables Spec.sigma_by_chase
  Spec.rel_chase Proofs.sigma_by_chase_iface.

Theorem sbc_assembly :
  sbc_step_unfold ->
  sbc_step_iso_rows -> sbc_step_iso_nulls -> sbc_step_iso_vals ->
  sbc_step_sig_pres -> sbc_step_sig_rows -> sbc_step_sig_nulls ->
  sbc_step_sig_vals ->
  sbc_step_in_rows -> sbc_step_in_nulls -> sbc_step_in_vals ->
  sbc_step_done_rows -> sbc_step_done_nulls -> sbc_step_done_vals ->
  Spec.sigma_by_chase.sigma_by_chase_iso.
Proof.
  intros HU HIR HIN HIV HSP HSR HSN HSV HnR HnN HnV HdR HdN HdV.
  unfold sigma_by_chase_iso.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out.
  cbv zeta.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12.
  assert (Hh : sbc_hyps java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
                 Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                 Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec x o_s d_in d_co
                 d_po d_s fuel_s M I out)
    by exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6
               (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 H12))))))))))).
  destruct (HSP V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec o_s d_s fuel_s M I out H12) as [_ Hsch].
  pose proof (HSR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o_s d_in d_co d_po d_s fuel_s M I out Hh) as Rs.
  pose proof (HSN V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o_s d_in d_co d_po d_s fuel_s M I out Hh) as Ns.
  pose proof (HSV V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    x o_s d_in d_co d_po d_s fuel_s M I out Hh) as Vs.
  destruct (HU V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
              Obj_eq_dec x o d_in d_co d_po fuel rfuel n M I)
    as [HUi HUd].
  split.
  - intros v Hv. destruct (HUi v Hv) as [J [t [R ->]]].
    pose proof (HnR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh J t R) as Rc.
    pose proof (HnN V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh J t R) as Nc.
    pose proof (HnV V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh J t R) as Vc.
    destruct (HIR _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En2_eq_dec _ _ _ _ _ Rc Rs) as [f [F1 [F2 F3]]].
    destruct (HIN _ _ _ _ _ _ _ _ _ _ _ _ _ Sk_eq_dec Sk_eq_dec _ _ _ _ _
                Nc Ns) as [g [G1 [G2 G3]]].
    exists f, g.
    rewrite <- Hsch.
    split; [exact F1|]. split; [exact F2|]. split; [exact G1|].
    split; [exact G2|].
    exact (HIV _ _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec
             Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
             Obj_eq_dec En2_eq_dec Sk_eq_dec _ Sk_eq_dec Att2_eq_dec
             _ _ _ _ _ _ _ f g Rc Nc Ns Vc Vs F3 G3).
  - intros r v Hv. destruct (HUd r v Hv) as [J [t [R ->]]].
    pose proof (HdR V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh r J t R) as Rc.
    pose proof (HdN V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh r J t R) as Nc.
    pose proof (HdV V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
      obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out Hh r J t R) as Vc.
    destruct (HIR _ _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En2_eq_dec _ _ _ _ _ Rc Rs) as [f [F1 [F2 F3]]].
    destruct (HIN _ _ _ _ _ _ _ _ _ _ _ _ _ Sk_eq_dec
                (ch_s_eq_dec Sk_eq_dec V_eq_dec) _ _ _ _ _
                Nc Ns) as [g [G1 [G2 G3]]].
    exists f, g.
    rewrite <- Hsch.
    split; [exact F1|]. split; [exact F2|]. split; [exact G1|].
    split; [exact G2|].
    exact (HIV _ _ _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec
             Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
             Obj_eq_dec En2_eq_dec (ch_s_eq_dec Sk_eq_dec V_eq_dec) _
             Sk_eq_dec Att2_eq_dec
             _ _ _ _ _ _ _ f g Rc Nc Ns Vc Vs F3 G3).
Qed.

Print Assumptions sbc_assembly.
