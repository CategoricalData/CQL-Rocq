(* Assembly of rdec_sh_m_fkeq (piece rel-delta-eq-eval):
   rdec_sh_m_part1 -> mfk_gen_core -> mfk_sk_core -> rdec_sh_m_fkeq.
   ce_fk_eqs is unpacked (ce_all, ce_eq_if); part1 gives each side a
   value of the sort; the cores say the two values are the same. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard.
From CqlCoq Require Spec.base_schema Spec.base_mapping Spec.base_decide_sound
  Spec.base_saturate_correct Spec.rel_query Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.delta_inst Spec.rel_toquery Spec.pi_coquery
  Spec.eval_inst Spec.eval_coeval_pres Spec.eval_coeval Spec.sigma_check
  Spec.pi_universal Spec.eval_id_law Spec.rel_delta_eq_eval Spec.pi_inst
  Spec.base_inst_model_sound Spec.base_decide_free Spec.base_decide_cong
  Spec.base_transform Spec.pi_repr.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface.
From CqlCoq Require Proofs.eval_id_law_c4.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Set Warnings "-register-all".
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_m_fkeq_iface.

Lemma mfa_ce_all_in {A B E : Type} (f : A -> list B + E) :
  forall (l : list A) (out : list B) (x : B),
  Spec.eval_coeval_pres.ce_all f l = inl out -> In x out ->
  exists a l', In a l /\ f a = inl l' /\ In x l'.
Proof.
  induction l as [|a l IH]; intros out x H Hx.
  - cbn in H. injection H as <-. destruct Hx.
  - cbn in H. destruct (f a) as [bs|e] eqn:Hf; [|discriminate H].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [cs|e] eqn:Hc; [|discriminate H].
    injection H as <-. apply in_app_or in Hx as [Hx|Hx].
    + exists a, bs. split; [left; reflexivity|]. split; assumption.
    + destruct (IH cs x eq_refl Hx) as [a' [l' [H1 [H2 H3]]]].
      exists a', l'. split; [right; exact H1|]. split; assumption.
Qed.

Lemma mfa_cd_nil {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj) :
  Spec.base_decide_sound.ctx_declared th [].
Proof. intros x s0 []. Qed.

Lemma mfa_glue {Ty En R W : Type} (car : En -> R -> Prop)
    (TS : W -> option (Ty + Empty_set)) (TP : W -> W -> Prop)
    (s : Ty + En) (v v' w w' : (R + W)%type) :
  rsh_same car TS TP s v v' -> rsh_same car TS TP s w w' ->
  (forall x y, v = inl x -> w' = inl y -> x = y) ->
  (forall a b, v = inr a -> w' = inr b -> a = b) ->
  (forall a ty, TS a = Some (inl ty) -> TP a a) ->
  rsh_same car TS TP s v w'.
Proof.
  intros H1 H2 E1 E2 Hr.
  destruct s as [ty|e], v as [x|a], v' as [x'|a'], w as [z|c], w' as [y|b];
    cbn in H1, H2 |- *; try contradiction.
  - destruct H1 as [Ha [_ _]]. destruct H2 as [_ [Hb _]].
    rewrite <- (E2 a b eq_refl eq_refl) in Hb |- *.
    split; [exact Ha|]. split; [exact Ha|]. exact (Hr a ty Ha).
  - destruct H1 as [Hx _]. destruct H2 as [_ Hy].
    rewrite <- (E1 x y eq_refl eq_refl). split; [exact Hx|reflexivity].
Qed.

Theorem rdec_sh_m_fkeq_of_cores :
  rdec_sh_m_part1 -> mfk_gen_core -> mfk_sk_core -> rdec_sh_m_fkeq.
Proof.
  intros P1 GC KC.
  unfold rdec_sh_m_fkeq.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out.
  specialize (P1 TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out).
  specialize (GC TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out).
  specialize (KC TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Cls java_tys obj_test fk_var F IJ dJ fuelJ JT JA gen_name sk_name dY fuelY
    Q o d fuel order reduction require fast XJ XQ out).
  cbv zeta in P1, GC, KC |- *.
  intros HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl.
  specialize (P1 HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  specialize (GC HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  specialize (KC HwfS HwfT HTS HND Hmw Hmr HIS HIwf HJ HJT HJA Hn1 Hn2 Hn3 HdY HQ Hcoe Hd
    dl Hdl js ms Hincl).
  intros t j k t2 fes eq Ht Hj Hk Hfes Heq s rho rho' Hl Hr.
  (* the empty context is declared and every valuation agrees on it *)
  unfold Spec.eval_coeval_pres.ce_fk_eqs in Hfes.
  destruct (Spec.rel_query.q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [Tf|m] eqn:HTf;
    [|discriminate Hfes].
  lazymatch type of Hfes with
  | context [match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end] =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [gs|e] eqn:Hgs; [|discriminate Hfes]
  end.
  lazymatch type of Hfes with
  | context [match Spec.eval_coeval_pres.ce_all ?f ?l with _ => _ end] =>
      destruct (Spec.eval_coeval_pres.ce_all f l) as [ss|e] eqn:Hss; [|discriminate Hfes]
  end.
  injection Hfes as <-.
  (* each side has a value of sort s (part 1, empty context) *)
  assert (VSn : forall rh rh', rsh_vs (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
      Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage (Spec.eval_coeval.cv_out_pres out) js)))
      (fun x => t_var x)
      (rsh_same (rsh_car (Spec.rel_delta_eq_eval.rde_delta_view En1_eq_dec Fk1_eq_dec
                Att1_eq_dec dl))
                  (Spec.base_inst_model_sound.ims_talg_sort V_eq_dec Ty_eq_dec
                     Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     (Spec.base_mapping.map_dst F) JA ms)
                  (Spec.base_inst_model_sound.ims_talg_provable V_eq_dec
                     Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
                     (Spec.base_mapping.map_dst F) JA ms)) [] rh rh').
  { intros rh rh' x s0 Hx. discriminate Hx. }
  destruct (P1 [] (ieq_lhs eq) s rho rho' (mfa_cd_nil _) Hl (VSn rho rho'))
    as [v [v' [Hv [_ Hvv]]]].
  destruct (P1 [] (ieq_rhs eq) s rho rho' (mfa_cd_nil _) Hr (VSn rho rho'))
    as [w [w' [_ [Hw' Hww]]]].
  exists v, w'. split; [exact Hv|]. split; [exact Hw'|].
  apply (mfa_glue _ _ _ s v v' w w' Hvv Hww).
  3: { intros a ty Ha. eapply Spec.base_decide_sound.pv_refl; [exact (mfa_cd_nil _)|exact Ha]. }
  all: apply in_app_or in Heq as [Heq|Heq].
  - (* generator equation *)
    intros x y Ex Ey. subst v w'.
    destruct (mfa_ce_all_in _ _ _ _ Hgs Heq) as [[v0 e0] [l' [_ [Hf Hx]]]].
    cbn beta iota in Hf. cbn [fst] in Hf.
    destruct (Spec.base_transform.tf_gen_img V_eq_dec Tf v0) as [u|] eqn:Hu;
      [|discriminate Hf].
    lazymatch type of Hf with
    | (match ?X with Some _ => _ | None => _ end) = _ =>
        destruct X as [rhs|] eqn:Hrhs; [|discriminate Hf]
    end.
    destruct (sat_fk Fk2_eq_dec JT k j) as [j'|] eqn:Hj'; [|discriminate Hf].
    injection Hf as <-. unfold Spec.eval_coeval_pres.ce_eq_if in Hx.
    lazymatch type of Hx with
    | context [if ?b then _ else _] => destruct b; [destruct Hx|]
    end.
    destruct Hx as [<-|[]]. cbn [ieq_lhs ieq_rhs] in Hv, Hw'.
    exact (GC t j k t2 Tf v0 u rhs j' rho rho' x y Ht Hj Hk HTf Hu Hrhs Hj' Hv Hw').
  - (* null equation: no entity value *)
    intros x y Ex Ey. subst v w'.
    destruct (mfa_ce_all_in _ _ _ _ Hss Heq) as [[v0 e0] [l' [_ [Hf Hx]]]].
    cbn beta iota in Hf. cbn [fst] in Hf.
    destruct (Spec.base_transform.tf_sk_img V_eq_dec Tf v0) as [u|] eqn:Hu;
      [|discriminate Hf].
    destruct (sat_fk Fk2_eq_dec JT k j) as [j'|] eqn:Hj'; [|discriminate Hf].
    injection Hf as <-. unfold Spec.eval_coeval_pres.ce_eq_if in Hx.
    lazymatch type of Hx with
    | context [if ?b then _ else _] => destruct b; [destruct Hx|]
    end.
    destruct Hx as [<-|[]]. cbn [ieq_lhs ieq_rhs rsh_ev] in Hv.
    lazymatch type of Hv with
    | context [match ?X with Some _ => _ | None => _ end] => destruct X
    end; discriminate Hv.
  - (* generator equation: no type value *)
    intros a b Ea Eb. subst v w'.
    destruct (mfa_ce_all_in _ _ _ _ Hgs Heq) as [[v0 e0] [l' [_ [Hf Hx]]]].
    cbn beta iota in Hf. cbn [fst] in Hf.
    destruct (Spec.base_transform.tf_gen_img V_eq_dec Tf v0) as [u|] eqn:Hu;
      [|discriminate Hf].
    lazymatch type of Hf with
    | (match ?X with Some _ => _ | None => _ end) = _ =>
        destruct X as [rhs|] eqn:Hrhs; [|discriminate Hf]
    end.
    destruct (sat_fk Fk2_eq_dec JT k j) as [j'|] eqn:Hj'; [|discriminate Hf].
    injection Hf as <-. unfold Spec.eval_coeval_pres.ce_eq_if in Hx.
    lazymatch type of Hx with
    | context [if ?b then _ else _] => destruct b; [destruct Hx|]
    end.
    destruct Hx as [<-|[]]. cbn [ieq_lhs ieq_rhs rsh_ev] in Hv.
    lazymatch type of Hv with
    | context [match ?X with Some _ => _ | None => _ end] => destruct X
    end; discriminate Hv.
  - (* null equation *)
    intros a b Ea Eb. subst v w'.
    destruct (mfa_ce_all_in _ _ _ _ Hss Heq) as [[v0 e0] [l' [_ [Hf Hx]]]].
    cbn beta iota in Hf. cbn [fst] in Hf.
    destruct (Spec.base_transform.tf_sk_img V_eq_dec Tf v0) as [u|] eqn:Hu;
      [|discriminate Hf].
    destruct (sat_fk Fk2_eq_dec JT k j) as [j'|] eqn:Hj'; [|discriminate Hf].
    injection Hf as <-. unfold Spec.eval_coeval_pres.ce_eq_if in Hx.
    lazymatch type of Hx with
    | context [if ?b then _ else _] => destruct b; [destruct Hx|]
    end.
    destruct Hx as [<-|[]]. cbn [ieq_lhs ieq_rhs] in Hv, Hw'.
    exact (KC t j k t2 Tf v0 u j' rho rho' a b Ht Hj Hk HTf Hu Hj' Hv Hw').
Qed.

Print Assumptions rdec_sh_m_fkeq_of_cores.
