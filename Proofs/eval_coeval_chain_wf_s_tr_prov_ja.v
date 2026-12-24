(* Copy for tr_prov  of the sibling file eval_coeval_chain_wf_s_ja.v. Piece eval-coeval-chain-wf: the step cwf_ja (copy of the
   eval-comp-law step ecl_cv_ja, Proofs/eval_comp_law_coeval_s_ja.v).
   Helper lemmas are the same; the final destructuring of the hypotheses
   follows cwf_ctx (22 conjuncts, inst_wf IJ and the talg_of equation
   stated directly). *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_schema_check
  Spec.base_instance_check Spec.base_sig.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From CqlCoq Require Import Proofs.eval_coeval_chain_wf_iface.

Set Warnings "-register-all".

Section CvJa.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Lemma cv_ja_declared :
    forall (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
           ct ce (t : term V Ty Sym Fk Att Gen Sk Obj) s,
      Spec.base_term_type.has_sort obj_test D ct ce t s ->
      Spec.base_term_type.sort_declared D s.
  Proof. intros D ct ce t s H. inversion H; assumption. Qed.

  Lemma cv_ja_no_ty :
    forall (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
           ct ce (t : term V Ty Sym Fk Att Gen Sk Obj) ty,
      Spec.base_term_type.td_sig D = Spec.base_sig.Build_base_sig [] [] ->
      ~ Spec.base_term_type.has_sort obj_test D ct ce t (Spec.base_term_type.s_ty ty).
  Proof.
    intros D ct ce t ty Hs H.
    apply cv_ja_declared in H. unfold Spec.base_term_type.sort_declared in H.
    rewrite Hs in H. exact H.
  Qed.

  Lemma cv_ja_ent :
    forall (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
           ct ce (t : term V Ty Sym Fk Att Gen Sk Obj) en,
      Spec.base_term_type.has_sort obj_test D ct ce t (Spec.base_term_type.s_en en) ->
      (exists x, t = t_var x) \/ (exists k a, t = t_fk k a)
      \/ (exists g, t = t_gen g).
  Proof.
    intros D ct ce t en H. inversion H; subst;
      first [ discriminate | (left; eexists; reflexivity)
            | (right; left; eexists; eexists; reflexivity)
            | (right; right; eexists; reflexivity) ].
  Qed.

  Lemma cv_ja_htt :
    forall (D : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
           ct ce (t : term V Ty Sym Fk Att Gen Sk Obj) s,
      Spec.base_term_type.has_sort obj_test D ct ce t s ->
      forall en, s = Spec.base_term_type.s_en en -> ce = [] ->
      has_type_type t = Some false.
  Proof.
    intros D ct ce t s H. induction H; intros en0 E Hce; try discriminate E.
    - subst. destruct H as (l1 & l2 & Hl & _).
      destruct l1; discriminate.
    - simpl. apply (IHhas_sort _ eq_refl Hce).
    - reflexivity.
  Qed.


End CvJa.

Section CvJa2.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Lemma cv_ja_col_eqs :
    forall T (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj)),
      (forall e, In e es -> ceq_ctx e <> [] \/ has_type_type (ceq_lhs e) = Some false) ->
      talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok [].
  Proof.
    intros T es. induction es as [|e es IH]; intros H; simpl; [reflexivity|].
    assert (IH' := IH (fun e' Hin => H e' (or_intror Hin))).
    destruct (H e (or_introl eq_refl)) as [Hc | Hh].
    - destruct (ceq_ctx e) as [|c cs]; [exfalso; apply Hc; reflexivity|].
      exact IH'.
    - destruct (ceq_ctx e) as [|c cs]; [|exact IH'].
      rewrite Hh. exact IH'.
  Qed.

  Lemma cv_ja_sch_eqs :
    forall T (es : list (sch_eq V Ty En Sym Fk Att Obj)),
      (forall e, In e es -> sch_side_is_entity (sch_eq_lhs e) = true) ->
      talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok [].
  Proof.
    intros T es. induction es as [|e es IH]; intros H; simpl; [reflexivity|].
    rewrite (H e (or_introl eq_refl)).
    exact (IH (fun e' Hin => H e' (or_intror Hin))).
  Qed.

  Lemma cv_ja_gens :
    forall (sc : schema V Ty En Sym Fk Att Obj)
           (C : collage V Ty En Sym Fk Att Gen Sk Obj) T,
      col_sks C = [] -> sch_atts sc = [] ->
      talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T = [].
  Proof.
    intros sc C T H1 H2. unfold talg_gens. rewrite H1. simpl.
    induction (sch_ens sc) as [|en ens IH]; [reflexivity|].
    simpl. rewrite IH. unfold atts_from. rewrite H2. simpl.
    rewrite app_nil_r.
    induction (sat_en En_eq_dec T en) as [|x xs IHx]; [reflexivity|exact IHx].
  Qed.

  Lemma cv_ja_talg :
    forall java_tys (IJ : inst_pres V Ty En Sym Fk Att Gen Sk Obj) T A,
      sch_ts (inst_sch IJ) = ts_empty -> sch_atts (inst_sch IJ) = [] ->
      inst_sks IJ = [] ->
      Spec.base_instance_check.inst_wf java_tys obj_test IJ ->
      Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch IJ) ->
      talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) (inst_collage IJ) T
        = ta_ok A ->
      talg_sks A = [] /\ talg_eqs A = [].
  Proof.
    intros java_tys IJ T A Hts Hat Hsk Hwf Hswf Hta.
    destruct Hswf as (_ & _ & _ & _ & _ & Hseq).
    destruct Hwf as (_ & _ & _ & _ & Hieq).
    unfold talg_of in Hta.
    assert (Hc : talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec T (col_eqs (inst_collage IJ)) = ta_ok []).
    { apply cv_ja_col_eqs. intros e Hin.
      unfold inst_collage, sch_collage in Hin. simpl in Hin.
      apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      - apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        + apply in_map_iff in Hin. destruct Hin as (se & <- & _).
          left. simpl. discriminate.
        + apply in_map_iff in Hin. destruct Hin as (te & <- & Hin2).
          rewrite Hts in Hin2. simpl in Hin2. contradiction.
      - apply in_map_iff in Hin. destruct Hin as (ie & <- & Hin).
        right. simpl.
        destruct (Hieq ie Hin) as (s & Hl & _).
        unfold Spec.base_instance_check.ic_has_sort in Hl.
        destruct s as [ty | en].
        + exfalso. eapply cv_ja_no_ty; [|exact Hl].
          unfold Spec.base_instance_check.ic_decls. simpl.
          rewrite Hts. reflexivity.
        + exact (cv_ja_htt obj_test _ _ _ _ _ Hl en eq_refl eq_refl). }
    assert (Hs : talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs (inst_sch IJ))
        = ta_ok []).
    { apply cv_ja_sch_eqs. intros e Hin.
      destruct (Hseq e Hin) as (_ & s & Hl & _).
      unfold Spec.base_schema_check.sch_has_sort in Hl.
      destruct s as [ty | en].
      - exfalso. eapply cv_ja_no_ty; [|exact Hl].
        unfold Spec.base_schema_check.sch_decls. simpl.
        rewrite Hts. reflexivity.
      - destruct (cv_ja_ent obj_test _ _ _ _ _ Hl) as [[x Hx] | [[k [a Hk]] | [g Hg]]].
        + rewrite Hx. reflexivity.
        + rewrite Hk. reflexivity.
        + destruct g. }
    rewrite Hc, Hs in Hta. injection Hta as <-. simpl. split.
    - apply cv_ja_gens; [|exact Hat].
      unfold inst_collage, sch_collage. simpl. rewrite Hsk. reflexivity.
    - reflexivity.
  Qed.

End CvJa2.


Theorem cwf_trp_ja_proof : cwf_ja.
Proof.
  unfold cwf_ja.
  intros TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
    Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
    OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp
    entT_cmp hs_order Q1 Q2 Q d_of1 d_of2 q1fuel q2fuel fk_dv1 fk_dv2 dJ jfuel
    IJ JT JA o fuel reduction require fast d2 order2 XJ2 XQ2 o2 Pc P1 Hctx.
  unfold cwf_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (_ & _ & _ & Hq2 & _ & _ & _ & _ & _ & Hts2 & Hsch & Hinst
    & Hsk & _ & _ & Hta & _ & _ & _ & _ & _ & _).
  destruct Hq2 as (_ & _ & Hswf & _).
  destruct Hts2 as (Hts & Hat).
  rewrite <- Hsch in Hts, Hat, Hswf.
  exact (cv_ja_talg obj_test V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec
    Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys IJ JT JA
    Hts Hat Hsk Hinst Hswf Hta).
Qed.

Print Assumptions cwf_trp_ja_proof.
