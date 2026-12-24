(* Second gap reduction for piece delta-pres-shift-eqs. Imports Proofs/delta_pres_shift_eqs_reduce.v
   and replaces its gap dpse_gap_cong, which is false
   (Examples/delta_pres_shift_eqs_probe_cong.v, dpse_gap_cong_false),
   by two propositions:
     dpse_gap_cong2  dpse_gap_cong with one more hypothesis: every
                     external value of the source's collage equations
                     is in js or among the external values of the
                     target's collage equations (dpse_vals_cover).
     dpse_gap_vals   that hypothesis for Delta: source Dm, target D,
                     js = dpse_dm_values Dm, under the hypotheses (dpse_hyps).
   dpse_from_gaps2 proves the statement from the five other
   gaps of the reduce file and these two. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_sig Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_decide_sound Spec.base_saturate_correct Spec.delta_inst
  Spec.pi_repr Spec.pi_inst Spec.pi_universal Spec.pi_fk_path_comp
  Spec.prov_eq_cong_declared Spec.delta_pres_shift_eqs.
From CqlCoq Require Proofs.ytab_nf_compose_b Proofs.delta_pres_shift_eqs_row
  Proofs.delta_pres_shift_eqs_reduce.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The external values of a presentation's collage equations, both    *)
(* sides of each (the values kb_obj_entries gives a symbol), and the   *)
(* cover condition.                                                    *)
(* ------------------------------------------------------------------ *)

Definition dpse_col_values {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : list (Obj * Ty) :=
  flat_map (fun e => Spec.base_collage.term_objs (Spec.base_collage.ceq_lhs e)
                     ++ Spec.base_collage.term_objs (Spec.base_collage.ceq_rhs e))
    (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P)).

(* Every external value of P's collage equations is in js or is an
   external value of Q's collage equations. *)
Definition dpse_vals_cover {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (js : list (Obj * Ty))
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
    (Q : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj) : Prop :=
  forall p, In p (dpse_col_values P) -> In p js \/ In p (dpse_col_values Q).

(* ------------------------------------------------------------------ *)
(* Gap C2: dpse_gap_cong with the cover hypothesis added.              *)
(* ------------------------------------------------------------------ *)

Definition dpse_gap_cong2 : Prop :=
  forall V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
         Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js
         (h : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    dpse_vals_cover js (Spec.base_transform.tf_src h) (Spec.base_transform.tf_dst h) ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_cong_at
      V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h.

(* ------------------------------------------------------------------ *)
(* Gap V: for Delta, under the hypotheses, the values of Dm's   *)
(* collage equations are covered by dpse_dm_values Dm and D's.         *)
(* ------------------------------------------------------------------ *)

Definition dpse_gap_vals : Prop :=
  forall V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm,
    @Proofs.delta_pres_shift_eqs_reduce.dpse_hyps
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
      YT YTm YA YAm DO DOm ->
    dpse_vals_cover
      (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
         (Spec.delta_inst.dlo_pres DOm))
      (Spec.delta_inst.dlo_pres DOm) (Spec.delta_inst.dlo_pres DO).

(* ------------------------------------------------------------------ *)
(* The reduction.                                                      *)
(* ------------------------------------------------------------------ *)

Theorem dpse_from_gaps2 :
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_fk ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_att ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_talg ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_gens_sks ->
  Proofs.delta_pres_shift_eqs_reduce.dpse_gap_eqs ->
  dpse_gap_cong2 -> dpse_gap_vals ->
  Spec.delta_pres_shift_eqs.delta_pres_shift_eqs.
Proof.
  intros Gfk Gatt Gtalg Ggs Geqs Gcong Gvals.
  unfold Spec.delta_pres_shift_eqs.delta_pres_shift_eqs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t tm ks
         YT YTm YA YAm DO DOm
         Hwf Hts HT HA HD HTm HAm HDm Hans Hansm Hks.
  assert (Hh : Proofs.delta_pres_shift_eqs_reduce.dpse_hyps java_tys obj_test
                 V_eq_dec Ty_eq_dec Sym_eq_dec
                 En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
                 Att2_eq_dec Obj_eq_dec dY fuel M t tm ks YT YTm YA YAm DO DOm).
  { exact (conj Hwf (conj Hts (conj HT (conj HA (conj HD (conj HTm (conj HAm (conj HDm (conj Hans (conj Hansm Hks)))))))))). }
  pose proof (Gvals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ Hh) as Hcov.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ t YT HT Hans) as SP.
  pose proof (Proofs.ytab_nf_compose_b.yb_presents V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                En2_eq_dec dY fuel _ tm YTm HTm Hansm) as SPm.
  rewrite Proofs.ytab_nf_compose_b.yb_pend in Hks.
  destruct (Proofs.delta_pres_shift_eqs_row.dpse_tf_some V_eq_dec Ty_eq_dec
              Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec dY fuel M t tm ks YT YTm YAm DOm
              (Spec.delta_inst.dlo_pres DO) HT HTm SP SPm HAm HDm Hks) as [h Eh].
  exists h. split; [exact Eh|].
  intros a b s Hs Hab.
  assert (Esrc : Spec.base_transform.tf_src h = Spec.delta_inst.dlo_pres DOm
               /\ Spec.base_transform.tf_dst h = Spec.delta_inst.dlo_pres DO).
  { unfold Spec.delta_pres_shift_eqs.dpse_tf in Eh.
    destruct (Spec.pi_fk_path_comp.pfc_omap _ _); [|discriminate].
    destruct (Spec.pi_fk_path_comp.pfc_omap _ _); [|discriminate].
    injection Eh as <-. split; reflexivity. }
  destruct Esrc as [Es Ed].
  destruct (Ggs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              _ _ Hh h Eh) as [HG HS].
  pose proof (Geqs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ (Gfk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                (Gatt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                (Gtalg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
                Hh h Eh) as HE.
  assert (Hcov' : dpse_vals_cover
            (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
               (Spec.delta_inst.dlo_pres DOm))
            (Spec.base_transform.tf_src h) (Spec.base_transform.tf_dst h)).
  { rewrite Es, Ed. exact Hcov. }
  pose proof (Gcong V Ty En1 Sym Fk1 Att1 _ _ _ _ Obj Cls java_tys obj_test
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                Obj_eq_dec En1_eq_dec
                (Spec.delta_pres_shift_eqs.dpse_dm_values java_tys obj_test Ty_eq_dec
                   (Spec.delta_inst.dlo_pres DOm)) h Hcov') as C.
  unfold Proofs.delta_pres_shift_eqs_reduce.dpse_cong_at in C.
  rewrite <- Es in Hs, Hab. rewrite <- Ed.
  apply C.
  - rewrite Es, Ed.
    rewrite (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
               _ _ _ _ _ _ _ _ _ _ _ _ M YTm YAm DOm HDm).
    rewrite (Proofs.delta_pres_shift_eqs_reduce.dpse_pres_sch
               _ _ _ _ _ _ _ _ _ _ _ _ M YT YA DO HD).
    reflexivity.
  - split; [exact HG|]. split; [exact HS|exact HE].
  - exact Hs.
  - exact Hab.
Qed.

Print Assumptions dpse_from_gaps2.
