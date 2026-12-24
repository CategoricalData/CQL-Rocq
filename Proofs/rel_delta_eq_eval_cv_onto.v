(* Step rdec_step_onto of Proofs/rel_delta_eq_eval_cv_iface.v.
   Proved here (generic, in P): the term induction that reduces onto to
   two facts about the generators of P (see onto_terms):
     (Hfkgen)  a foreign key of S sends a generator of P to a term provably
               equal to a generator of P;
     (Hgenrow) every generator of P is provably equal to g e r for a row r.
   rdec_step_onto itself is not proved in this file;
   Proofs/rel_delta_eq_eval_cv_sh_asm.v derives it from rdec_sh_p_fkgen
   and rdec_sh_p_genrow. *)
From Stdlib Require Import List Permutation ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema Spec.base_decide_sound Spec.base_saturate_correct.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_iface
  Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Spec.eval_id_law Proofs.base_saturate Proofs.base_term
  Proofs.eval_coeval_id_presents_two.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section OntoTerms.
  Variables V Ty Sym En Fk Att G K Obj R W : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G_eq_dec   : forall x y : G,   {x = y} + {x <> y}.
  Variable K_eq_dec   : forall x y : K,   {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable S : Spec.base_schema.schema V Ty En Sym Fk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att G K Obj.
  Variable v1 : Spec.eval_id_law.eil_view En Fk Att R W.
  Variable g : En -> R -> option G.

  Local Notation PPR := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P).
  Local Notation PET := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec P).
  Local Notation PSO := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec (col_theory (inst_collage P))).

  Hypothesis HS : inst_sch P = S.
  Hypothesis Hgu : forall gg e0 e, In (gg, e0) (inst_gens P) ->
    In (gg, e) (inst_gens P) -> e0 = e.
  Hypothesis Hfkgen : forall gg e k e2, In (gg, e) (inst_gens P) ->
    key_lookup Fk_eq_dec k (sch_fks S) = Some (e, e2) ->
    exists gg2, In (gg2, e2) (inst_gens P) /\
      PPR (t_fk k (t_gen gg)) (t_gen gg2).
  Hypothesis Hgenrow : forall gg e, In (gg, e) (inst_gens P) ->
    exists l r gg', Spec.eval_id_law.eil_rows v1 e = Some l /\ In r l /\
      g e r = Some gg' /\ PPR (t_gen gg) (t_gen gg').

  Lemma onto_gen_sort gg e : In (gg, e) (inst_gens P) -> PET e (t_gen gg).
  Proof.
    intro H. unfold pres_en_term, sort_of. apply ks_gen_iff.
    cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb].
    rewrite gen_lk.
    destruct (Proofs.eval_coeval_id_presents_two.idp_key_some G_eq_dec gg e
      (inst_gens P) H) as [e0 E].
    pose proof (Proofs.base_saturate.key_lookup_in _ _ _ _ _ _ E) as I0.
    rewrite (Hgu gg e0 e I0 H) in E.
    change (col_gens (inst_collage P)) with (inst_gens P).
    rewrite E. reflexivity.
  Qed.

  Lemma onto_fk_sort k u e1 e2 :
    key_lookup Fk_eq_dec k (sch_fks S) = Some (e1, e2) ->
    PET e1 u -> PET e2 (t_fk k u).
  Proof.
    intros Hk Hu. unfold pres_en_term, sort_of in *.
    eapply ks_fk_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb].
    rewrite fk_lk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite HS, Hk. reflexivity.
  Qed.

  Lemma onto_to_gen : forall e (t : term V Ty Sym Fk Att G K Obj), PET e t ->
    exists gg, In (gg, e) (inst_gens P) /\ PPR t (t_gen gg).
  Proof.
    intros e t; revert t e.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G K Obj
      (fun t => forall en, PET en t ->
         exists gg, In (gg, en) (inst_gens P) /\ PPR t (t_gen gg))
      _ _ _ _ _ _ _).
    - intros x en H. unfold pres_en_term, sort_of in H. cbn in H. discriminate.
    - intros f args _ en H.
      unfold pres_en_term, sort_of in H.
      apply ks_sym_iff in H as [ss [Hl _]].
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hl.
      rewrite sym_lk in Hl.
      match type of Hl with context [key_lookup ?d ?f ?l] =>
        destruct (key_lookup d f l) as [[tys ty]|]; cbn in Hl; congruence end.
    - intros a u _ en H.
      unfold pres_en_term, sort_of in H.
      apply ks_att_inv in H as [s0 [Hl _]].
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hl.
      rewrite att_lk in Hl.
      match type of Hl with context [key_lookup ?d ?f ?l] =>
        destruct (key_lookup d f l) as [[e1 ty]|]; cbn in Hl; congruence end.
    - intros k u IH en H. pose proof H as H0.
      unfold pres_en_term, sort_of in H.
      apply ks_fk_inv in H as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in Hl.
      rewrite fk_lk in Hl.
      change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)) in Hl.
      rewrite HS in Hl.
      destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[e1 e2]|] eqn:Ek;
        [|discriminate Hl].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH e1 Hu) as [gg [Hg Hpv]].
      destruct (Hfkgen gg e1 k e2 Hg Ek) as [gg2 [Hg2 Hp2]].
      exists gg2. split; [exact Hg2|].
      unfold pres_provable in *.
      assert (Sf : PSO [] (t_fk k (t_gen gg)) = Some (inr e2)).
      { exact (onto_fk_sort k _ e1 e2 Ek (onto_gen_sort gg e1 Hg)). }
      eapply pv_trans; [|exact Hp2].
      eapply pv_fk; [exact Hpv|exact H0|exact Sf].
    - intros gg en H. pose proof H as H0.
      unfold pres_en_term, sort_of in H.
      apply ks_gen_iff in H.
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in H.
      rewrite gen_lk in H.
      change (col_gens (inst_collage P)) with (inst_gens P) in H.
      destruct (key_lookup (G_eq_dec) gg (inst_gens P)) as [e|] eqn:Ek;
        [|discriminate H].
      cbn in H. injection H as ->.
      exists gg. split; [eapply Proofs.base_saturate.key_lookup_in; exact Ek|].
      unfold pres_provable.
      eapply pv_refl; [intros x s Hx; destruct Hx|exact H0].
    - intros gg en H.
      unfold pres_en_term, sort_of in H.
      apply ks_sk_iff in H.
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in H.
      rewrite sk_lk in H.
      match type of H with context [key_lookup ?d ?f ?l] =>
        destruct (key_lookup d f l) as [ty|]; cbn in H; congruence end.
    - intros o ty en H.
      unfold pres_en_term, sort_of in H.
      apply ks_obj_iff in H.
      cbn [Spec.base_decide_free.kb_syms col_theory col_to_kb] in H.
      apply obj_lk_some in H as [E _]. discriminate E.
  Qed.

  Theorem onto_terms : forall e t, PET e t ->
    exists l r gg, Spec.eval_id_law.eil_rows v1 e = Some l /\ In r l /\
      g e r = Some gg /\ PPR t (t_gen gg).
  Proof.
    intros e t H.
    destruct (onto_to_gen e t H) as [gg0 [Hg Hp]].
    destruct (Hgenrow gg0 e Hg) as [l [r [gg' [Hl [Hr [Hgr Hp']]]]]].
    exists l, r, gg'. repeat split; auto.
    unfold pres_provable in *. eapply pv_trans; [exact Hp|exact Hp'].
  Qed.
End OntoTerms.

Print Assumptions onto_terms.
