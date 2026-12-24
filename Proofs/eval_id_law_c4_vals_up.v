(* Proof of the step Proofs/eval_id_law_c4.v: c4_vals_up (the accepted
   values of lifted terms in P are those of the terms in eil_talg_pres S JA).

   The proof: (1) co-eval's presentation P has schema inst_sch IJ (the
   schema lemma Proofs.eval_coeval.coeval_tables_schema_proof, applied to
   the identity query, whose source is S); (2) so both collages have the
   typeside's sorts ts_sig (sch_ts S), hence the same sort list; (3) up
   keeps the objects of a term (term_objs (eil_up u) = term_objs u, the
   same induction as objs_ce_up in Proofs/eval_coeval_id_presents_one.v),
   so the two filtered value lists agree. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance.
From CqlCoq Require Import Spec.base_collage Spec.base_diverge_guard.
From CqlCoq Require Spec.eval_coeval_pres Spec.pi_universal Spec.eval_coeval
  Spec.base_sig Spec.base_typeside.
From CqlCoq Require Proofs.base_term Proofs.eval_coeval.
From CqlCoq Require Import Proofs.eval_id_law_c4.

(* ------------------------------------------------------------------ *)
(* Helpers.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma c4v_eil_up_sym {V Ty Sym Fk Att En Sk Obj : Type} (f : Sym)
    (args : list (talg_term V Ty Sym Sk Att Obj)) :
  @eil_up V Ty Sym Fk Att En Sk Obj (t_sym f args)
  = t_sym f (map (@eil_up V Ty Sym Fk Att En Sk Obj) args).
Proof.
  unfold eil_up. cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal.
Qed.

(* up keeps the objects of a term. *)
Lemma c4v_objs_up {V Ty Sym Fk Att En Sk Obj : Type} :
  forall u : talg_term V Ty Sym Sk Att Obj,
  term_objs (@eil_up V Ty Sym Fk Att En Sk Obj u) = term_objs u.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set
    (talg_gen Sk Att) Obj
    (fun u => term_objs (@eil_up V Ty Sym Fk Att En Sk Obj u) = term_objs u)
    _ _ _ _ _ _ _).
  - intros x. reflexivity.
  - intros f args HF. rewrite c4v_eil_up_sym. cbn [term_objs].
    induction args as [|u us IH]; [reflexivity|].
    inversion HF as [|u0 us0 Hu Hus]; subst. cbn [map flat_map].
    rewrite Hu, (IH Hus). reflexivity.
  - intros a. destruct a.
  - intros k. destruct k.
  - intros g. destruct g.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

Lemma c4v_flat_objs {V Ty Sym Fk Att En Sk Obj : Type}
    (ts : list (talg_term V Ty Sym Sk Att Obj)) :
  flat_map term_objs (map (@eil_up V Ty Sym Fk Att En Sk Obj) ts)
  = flat_map term_objs ts.
Proof.
  induction ts as [|t ts IH]; [reflexivity|].
  cbn [map flat_map]. rewrite c4v_objs_up, IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma c4_vals_up_proof : Proofs.eval_id_law_c4.c4_vals_up.
Proof.
  unfold Proofs.eval_id_law_c4.c4_vals_up.
  cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
      V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
      o d fuel order reduction require fast XJ XQ out.
  intros HwfS HwfI HJ HT HA Hcv Hd.
  intros ts.
  (* (1) the schema of co-eval's presentation is S *)
  pose proof (Proofs.eval_coeval.coeval_tables_schema_proof TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ
    (inst_sch IJ) JT JA (Spec.eval_query_id.query_id v (inst_sch IJ)) out) as Hsc.
  cbv zeta in Hsc.
  specialize (Hsc Hcv).
  assert (Hsch : inst_sch (Spec.eval_coeval.cv_out_pres out) = inst_sch IJ) by exact Hsc.
  (* (2) both collages have the typeside's sorts *)
  assert (HsP : col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out))
              = Spec.base_typeside.ts_sig (sch_ts (inst_sch IJ)))
    by (rewrite <- Hsch; reflexivity).
  assert (HsA : col_sig (inst_collage (eil_talg_pres (inst_sch IJ) JA))
              = Spec.base_typeside.ts_sig (sch_ts (inst_sch IJ)))
    by reflexivity.
  assert (Hsorts : Spec.base_sig.sig_sorts
            (col_sig (inst_collage (Spec.eval_coeval.cv_out_pres out)))
          = Spec.base_sig.sig_sorts
            (col_sig (inst_collage (eil_talg_pres (inst_sch IJ) JA)))).
  { rewrite HsP, HsA. reflexivity. }
  (* (3) up keeps the objects, so the accepted values agree *)
  unfold Spec.pi_universal.pu_term_values.
  rewrite Hsorts, c4v_flat_objs.
  reflexivity.
Qed.

Print Assumptions c4_vals_up_proof.
