(* Piece eval-comp-law: the step ecl_cv_sks2.

   Idea. P2 = coeval_pres of Q2 on J over S = q_src Q2 = q_dst Q1, whose
   typeside is empty and which has no attributes.
   (1) inst_sks P2 = JA's nulls (none) ++ copies of the type-sorted FROM
       variables of Q2's blocks (none: ecl_query_ok).
   (2) Every equation of P2 has an entity-shaped left side (a generator or
       foreign keys of one), so has_type_type = Some false: JA has no
       equations, the WHERE copies have entity-sorted left sides (Q2 passes
       eval_query_check, so each left side has a sort, and the empty
       typeside has no type sort), the foreign-key equations have a
       generator on the left, and there are no attribute equations.
   (3) So talg_of keeps no collage equation, and no schema equation
       (all entity-sorted), and has no generators. *)
From Stdlib Require Import List PeanoNat ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law
  Spec.base_transform Spec.eval_coeval_pres.
From CqlCoq Require Spec.base_term_type Spec.base_schema_check
  Spec.base_instance_check Spec.base_sig Spec.eval_coeval Spec.eval_coeval_check
  Spec.eval_query_check Spec.sigma_tables Spec.base_talg_simplify.
From CqlCoq Require Proofs.eval_coeval Proofs.eval_coeval_chain_pres
  Proofs.eval_query_check Proofs.base_term_type Proofs.base_talg_simplify.
From CqlCoq Require Import Proofs.eval_comp_law_coeval_iface.
From Stdlib Require Import Sorting.Permutation.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Entity-shaped terms.                                                *)
(* ------------------------------------------------------------------ *)

Fixpoint cvs_ent {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  match t with
  | t_gen _ => True
  | t_fk _ a => cvs_ent a
  | _ => False
  end.

Lemma cv_sks2_copy {V Ty Sym Fk Att Gen Sk Fk' Att' Gen' Sk' Obj : Type}
    (ff : Fk -> Fk') (fa : Att -> Att') (fg : Gen -> Gen') (fs : Sk -> Sk')
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  cvs_ent t -> has_type_type (ce_term_map ff fa fg fs t) = Some false.
Proof.
  induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; simpl; intro H;
    try contradiction; [exact (IH H) | reflexivity].
Qed.

Section CvSks2Generic.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

  Lemma cv_sks2_declared :
    forall {G0 S0 : Type} (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G0 S0 Cls)
           ct ce (t : term V Ty Sym Fk Att G0 S0 Obj) s,
      Spec.base_term_type.has_sort obj_test D ct ce t s ->
      Spec.base_term_type.sort_declared D s.
  Proof. intros G0 S0 D ct ce t s H. inversion H; assumption. Qed.

  Lemma cv_sks2_no_ty :
    forall {G0 S0 : Type} (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G0 S0 Cls)
           ct ce (t : term V Ty Sym Fk Att G0 S0 Obj) ty,
      Spec.base_term_type.td_sig D = Spec.base_sig.Build_base_sig [] [] ->
      ~ Spec.base_term_type.has_sort obj_test D ct ce t (Spec.base_term_type.s_ty ty).
  Proof.
    intros G0 S0 D ct ce t ty Hs H.
    apply cv_sks2_declared in H. unfold Spec.base_term_type.sort_declared in H.
    rewrite Hs in H. exact H.
  Qed.

  Lemma cv_sks2_ent :
    forall {G0 S0 : Type} (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G0 S0 Cls)
           ct ce (t : term V Ty Sym Fk Att G0 S0 Obj) en,
      Spec.base_term_type.has_sort obj_test D ct ce t (Spec.base_term_type.s_en en) ->
      (exists x, t = t_var x) \/ (exists k a, t = t_fk k a)
      \/ (exists g, t = t_gen g).
  Proof.
    intros G0 S0 D ct ce t en H. inversion H; subst;
      first [ discriminate | (left; eexists; reflexivity)
            | (right; left; eexists; eexists; reflexivity)
            | (right; right; eexists; reflexivity) ].
  Qed.

  (* In the empty contexts, over a typeside with no sort, a sorted term
     is a generator or foreign keys of one. *)
  Lemma cv_sks2_shape :
    forall {G0 S0 : Type} (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G0 S0 Cls)
           (t : term V Ty Sym Fk Att G0 S0 Obj) s,
      Spec.base_term_type.td_sig D = Spec.base_sig.Build_base_sig [] [] ->
      Spec.base_term_type.has_sort obj_test D [] [] t s -> cvs_ent t.
  Proof.
    intros G0 S0 D t s Hs H.
    induction H as [x ty Hm Hn Hd | x en Hm Hn Hd | o ty c Hm Ho Hd
                   | f args dom cod Hm Hf Hd | a arg en ty Hm Ha IH Hd
                   | k arg en1 en2 Hm Ha IH Hd | g en Hm Hd | s ty Hm Hd].
    - exfalso. destruct Hm as (l1 & l2 & Hl & _). destruct l1; discriminate Hl.
    - exfalso. destruct Hm as (l1 & l2 & Hl & _). destruct l1; discriminate Hl.
    - exfalso. unfold Spec.base_term_type.sort_declared in Hd. rewrite Hs in Hd. exact Hd.
    - exfalso. unfold Spec.base_term_type.sort_declared in Hd. rewrite Hs in Hd. exact Hd.
    - exfalso. unfold Spec.base_term_type.sort_declared in Hd. rewrite Hs in Hd. exact Hd.
    - simpl. exact IH.
    - exact I.
    - exfalso. unfold Spec.base_term_type.sort_declared in Hd. rewrite Hs in Hd. exact Hd.
  Qed.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Lemma cv_sks2_col_eqs :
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

  Lemma cv_sks2_sch_eqs :
    forall T (es : list (sch_eq V Ty En Sym Fk Att Obj)),
      (forall e, In e es -> sch_side_is_entity (sch_eq_lhs e) = true) ->
      talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok [].
  Proof.
    intros T es. induction es as [|e es IH]; intros H; simpl; [reflexivity|].
    rewrite (H e (or_introl eq_refl)).
    exact (IH (fun e' Hin => H e' (or_intror Hin))).
  Qed.

  Lemma cv_sks2_gens :
    forall (sc : schema V Ty En Sym Fk Att Obj)
           (C : collage V Ty En Sym Fk Att Gen Sk Obj) T,
      col_sks C = [] -> sch_atts sc = [] ->
      talg_gens En_eq_dec Att_eq_dec Sk_eq_dec sc C T = [].
  Proof.
    intros sc C T H1 H2. unfold talg_gens. rewrite H1. simpl.
    induction (sch_ens sc) as [|en ens IH]; [reflexivity|].
    simpl. rewrite IH. unfold atts_from. rewrite H2. simpl.
    rewrite app_nil_r.
    induction (sat_en En_eq_dec T en) as [|n ns IH2]; [reflexivity|].
    simpl. exact IH2.
  Qed.

  Lemma cv_sks2_talg :
    forall java_tys (S : schema V Ty En Sym Fk Att Obj)
           (C : collage V Ty En Sym Fk Att Gen Sk Obj) T A,
      sch_ts S = ts_empty -> sch_atts S = [] -> col_sks C = [] ->
      Spec.base_schema_check.sch_wf java_tys obj_test S ->
      (forall e, In e (col_eqs C) ->
         ceq_ctx e <> [] \/ has_type_type (ceq_lhs e) = Some false) ->
      talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec S C T = ta_ok A ->
      talg_sks A = [] /\ talg_eqs A = [].
  Proof.
    intros java_tys S C T A Hts Hat Hsk Hswf Hce Hta.
    destruct Hswf as (_ & _ & _ & _ & _ & Hseq).
    unfold talg_of in Hta.
    rewrite (cv_sks2_col_eqs T _ Hce) in Hta.
    assert (Hs : talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec T (sch_eqs S) = ta_ok []).
    { apply cv_sks2_sch_eqs. intros e Hin.
      destruct (Hseq e Hin) as (_ & s & Hl & _).
      unfold Spec.base_schema_check.sch_has_sort in Hl.
      destruct s as [ty | en].
      - exfalso. eapply cv_sks2_no_ty; [|exact Hl].
        unfold Spec.base_schema_check.sch_decls. simpl.
        rewrite Hts. reflexivity.
      - destruct (cv_sks2_ent _ _ _ _ _ Hl) as [[x Hx] | [[k [a Hk]] | [g Hg]]].
        + rewrite Hx. reflexivity.
        + rewrite Hk. reflexivity.
        + destruct g. }
    rewrite Hs in Hta. injection Hta as <-. simpl. split.
    - apply cv_sks2_gens; assumption.
    - reflexivity.
  Qed.

End CvSks2Generic.

(* ------------------------------------------------------------------ *)
(* A finished co-eval run hands back the presentation coeval_pres made *)
(* (copy of c4he_cv_ok_pres of Proofs/eval_id_law_c4_hyps_eqs.v).      *)
(* ------------------------------------------------------------------ *)

Section CvSks2OkPres.

  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma cv_sks2_cv_ok_pres o d fuel order reduction require fast XJ XQ
      (JS : Spec.base_schema.schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att2 Obj)
      (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ JS JT JA Q
    = Spec.eval_coeval.cv_ok out ->
    Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok (Spec.eval_coeval.cv_out_pres out).
  Proof.
    unfold Spec.eval_coeval.coeval_tables.
    destruct (Spec.eval_coeval_check.coeval_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                XJ XQ JS JT JA Q) as [h t|t h|[P|e]] eqn:HCK;
      try (intro H; discriminate H).
    intro H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [Spec.eval_coeval.cv_out_pres].
    unfold Spec.eval_coeval_check.coeval_checked in HCK.
    repeat (match type of HCK with context [if ?x then _ else _] =>
              destruct x; try discriminate HCK end).
    injection HCK as HP. exact HP.
  Qed.

End CvSks2OkPres.

Arguments cv_sks2_cv_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

(* ------------------------------------------------------------------ *)
(* What coeval_pres built, when J's type algebra is empty, Q's blocks  *)
(* have no labelled null and J's schema has no attribute.              *)
(* ------------------------------------------------------------------ *)

Section CvSks2Pres.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {V_eq_dec    : forall x y : V,    {x = y} + {x <> y}}.
  Context {Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}}.

  Local Abbreviation CP := (coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec).

  Context {JS : schema V Ty En2 Sym Fk2 Att2 Obj}.
  Context {JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj}.
  Context {JA : talg V Ty Sym Sk Att2 Obj}.
  Context {Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {P : inst_pres V Ty En1 Sym Fk1 Att1 (ce_gen V En2)
                 (ce_sk V En2 Sk Att2) Obj}.

  Lemma cv_sks2_sks_nil (HP : CP JS JT JA Q = ce_ok P) (HJA : talg_sks JA = [])
      (Hb : forall t b, q_block_of En2_eq_dec Q t = Some b ->
                        qb_sks_of (qb_from b) = []) :
    inst_sks P = [].
  Proof.
    revert HP. unfold coeval_pres, ce_per_row.
    destruct (ce_all (fun t => ce_all (fun j => ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [gs|e]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [ss|e] eqn:Es; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [es|e]; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    unfold ce_talg_sks. rewrite HJA. simpl.
    destruct ss as [|s ss']; [reflexivity|]. exfalso.
    destruct (Proofs.eval_coeval_chain_pres.cep_per_row_in _ _ _ _ _ _ _ _ _
                En2_eq_dec JS JT _ (s :: ss') Es s (or_introl eq_refl))
      as [t [j [bs [Ht [Hj [Hf Hin]]]]]].
    unfold ce_row_sks, ce_block in Hf.
    destruct (q_block_of En2_eq_dec Q t) as [b|] eqn:Eb; [|discriminate].
    inversion Hf; subst bs; clear Hf.
    rewrite (Hb t b Eb) in Hin. simpl in Hin. contradiction.
  Qed.

  Lemma cv_sks2_fk_src (k : Fk2) (T : transform V Ty En1 Sym Fk1 Att1 V V V V Obj)
      (Hb : forall t b, q_block_of En2_eq_dec Q t = Some b ->
                        qb_sks_of (qb_from b) = []) :
    q_fk_transform En2_eq_dec Fk2_eq_dec Q k = inl T ->
    inst_sks (tf_src T) = [].
  Proof.
    intro H. unfold q_fk_transform in H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. unfold qb_frozen. simpl.
    eapply Hb. eassumption.
  Qed.

  Ltac cv_sks2_eqif H :=
    unfold ce_eq_if in H;
    match type of H with context [if ?c then _ else _] => destruct c end;
    [ simpl in H; contradiction
    | simpl in H; destruct H as [<- | []] ].

  Lemma cv_sks2_eqs (HP : CP JS JT JA Q = ce_ok P) (HJA : talg_eqs JA = [])
      (Hb : forall t b, q_block_of En2_eq_dec Q t = Some b ->
                        qb_sks_of (qb_from b) = [])
      (Hat : sch_atts JS = [])
      (Hwh : forall t b, q_block_of En2_eq_dec Q t = Some b ->
                forall w, In w (qb_where b) -> cvs_ent (ieq_lhs w)) :
    forall e, In e (inst_eqs P) -> has_type_type (ieq_lhs e) = Some false.
  Proof.
    intros e Hin.
    destruct (Proofs.eval_coeval_chain_pres.cep_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP e Hin)
      as [H1 | (t & j & es & Ht & Hj & Hrow & Hes)].
    - unfold ce_talg_eqs in H1. rewrite HJA in H1. simpl in H1. contradiction.
    - unfold ce_row_eqs, ce_block in Hrow.
      destruct (q_block_of En2_eq_dec Q t) as [b|] eqn:Eb; [|discriminate].
      match type of Hrow with context [ce_all ?f (fks_from ?a ?b0 ?c ?d)] =>
        destruct (ce_all f (fks_from a b0 c d)) as [fes|er] eqn:Ef; [|discriminate]
      end.
      match type of Hrow with context [ce_all ?f (atts_from ?a ?b0 ?c ?d)] =>
        destruct (ce_all f (atts_from a b0 c d)) as [aes|er] eqn:Ea; [|discriminate]
      end.
      injection Hrow as <-.
      apply in_app_or in Hes. destruct Hes as [Hw | Hes].
      + unfold ce_where_eqs in Hw. apply in_flat_map in Hw.
        destruct Hw as (w & Hw & Hew).
        cv_sks2_eqif Hew. simpl. unfold ce_copy.
        apply cv_sks2_copy. exact (Hwh t b Eb w Hw).
      + apply in_app_or in Hes. destruct Hes as [Hf | Ha].
        * destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Ef e Hf)
            as (p & fe & _ & Hp & Hin').
          unfold ce_fk_eqs in Hp.
          destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q (fst p)) as [Tf|m] eqn:ET;
            [|discriminate Hp].
          cbv zeta in Hp.
          match type of Hp with context [ce_all ?g (inst_gens (tf_src Tf))] =>
            destruct (ce_all g (inst_gens (tf_src Tf))) as [gs|er] eqn:Eg;
              [|discriminate Hp]
          end.
          match type of Hp with context [ce_all ?g (inst_sks (tf_src Tf))] =>
            destruct (ce_all g (inst_sks (tf_src Tf))) as [ss|er] eqn:Es;
              [|discriminate Hp]
          end.
          injection Hp as <-.
          apply in_app_or in Hin'. destruct Hin' as [Hg | Hs].
          -- destruct (Proofs.eval_coeval_chain_pres.cep_all_in _ _ _ Eg e Hg)
               as (p0 & bs0 & _ & Hp0 & Hin0).
             cbv beta in Hp0.
             repeat (match type of Hp0 with context [match ?x with _ => _ end] =>
                       destruct x eqn:?; try discriminate Hp0 end).
             injection Hp0 as <-.
             cv_sks2_eqif Hin0. reflexivity.
          -- rewrite (cv_sks2_fk_src _ _ Hb ET) in Es. simpl in Es.
             injection Es as <-. contradiction.
        * assert (Hnil : atts_from En2_eq_dec Att2_eq_dec JS t = []).
          { unfold atts_from. rewrite Hat. reflexivity. }
          rewrite Hnil in Ea. simpl in Ea. injection Ea as <-. contradiction.
  Qed.

End CvSks2Pres.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Theorem ecl_cv_sks2_proof : ecl_cv_sks2.
Proof.
  unfold ecl_cv_sks2. intros Hja. intros until o1. intros Hctx. cbv zeta.
  unfold ecl_cv_ja in Hja.
  pose proof (Hja TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 Q1 Q2 Q dJ jfuel IJ JT JA o fuel reduction require fast dc d2 d1 orderc order2 order1 XJc XQc XJ2 XQ2 XJ1 XQ1 oc o2 o1 Hctx) as HJA.
  destruct HJA as (HJAsks & HJAeqs).
  unfold ecl_cv_ctx in Hctx. cbv zeta in Hctx.
  destruct Hctx as (Hq12 & Hnm & Hok1 & Hok2 & Hqc & Hes1 & Hed1 & Hed2 & HIJsks
    & HIJsch & HIJok & Hdc & Hd2 & Hd1 & Hcc & Hc2 & Hc1).
  unfold ecl_query_ok in Hok2.
  destruct Hok2 as (_ & Hswf2 & _ & _ & Hchk2 & Hsks2 & _).
  unfold ecl_empty_ts in Hed1, Hed2.
  destruct Hed1 as (Hts1 & Hat1). destruct Hed2 as (_ & Hat3).
  assert (Hts2 : sch_ts (q_src Q2) = ts_empty) by (rewrite Hq12; exact Hts1).
  assert (Hat2 : sch_atts (q_src Q2) = []) by (rewrite Hq12; exact Hat1).
  assert (HatJ : sch_atts (inst_sch IJ) = []) by (rewrite HIJsch; exact Hat3).
  (* Q2's WHERE left sides are entity-shaped. *)
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof
       V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
       En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2
       (or_introl Hchk2))
    as (_ & Hsorted2 & _).
  assert (Hwh : forall t b, q_block_of En3_eq_dec Q2 t = Some b ->
            forall w, In w (qb_where b) -> cvs_ent (ieq_lhs w)).
  { intros t b Hb w Hw.
    destruct (Hsorted2 t b Hb) as (_ & _ & Hwh').
    destruct (Hwh' w Hw) as (s & Hls & _).
    unfold Spec.eval_query_check.q_frozen_type in Hls.
    apply (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) in Hls.
    eapply (cv_sks2_shape obj_test); [|exact Hls].
    unfold Spec.eval_query_check.q_frozen_decls. simpl.
    rewrite Hts2. reflexivity. }
  (* The run. *)
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec
    Sk_eq_dec Obj_eq_dec o d2 fuel order2 reduction require fast XJ2 XQ2
    (inst_sch IJ) JT JA Q2 o2) as Hok.
  cbv zeta in Hok.
  pose proof (cv_sks2_cv_ok_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hc2) as HP.
  destruct (proj1 Hok Hc2) as (P & C & T & A & R & Hout & _ & HC & _ & _ & HA & _).
  subst o2. cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_talg] in HP |- *.
  assert (HsksP : inst_sks P = []).
  { exact (cv_sks2_sks_nil HP HJAsks Hsks2). }
  assert (Heqs : forall e, In e (inst_eqs P) -> has_type_type (ieq_lhs e) = Some false).
  { exact (cv_sks2_eqs HP HJAeqs Hsks2 HatJ Hwh). }
  unfold Spec.eval_coeval.coeval_collage, Spec.base_talg_simplify.ts_inst_in_order in HC.
  destruct (Spec.base_talg_simplify.ts_reorder order2 (inst_eqs P)) as [es|] eqn:Hre;
    [|discriminate HC].
  injection HC as <-.
  pose proof (Proofs.base_talg_simplify.ts_reorder_perm_proof _ _ _ _ Hre) as Hperm.
  split; [exact HsksP|].
  assert (Hce : forall e, In e (col_eqs (Spec.sigma_tables.sigma_collage
      {| inst_sch := inst_sch P; inst_gens := inst_gens P;
         inst_sks := inst_sks P; inst_eqs := es |})) ->
      ceq_ctx e <> [] \/ has_type_type (ceq_lhs e) = Some false).
  { intros e Hin. right.
    unfold Spec.sigma_tables.sigma_collage in Hin. simpl in Hin.
    apply in_map_iff in Hin. destruct Hin as (ie & <- & Hie).
    simpl. apply Heqs.
    exact (Permutation_in ie (Permutation_sym Hperm) Hie). }
  assert (HsksP' : col_sks (Spec.sigma_tables.sigma_collage
      {| inst_sch := inst_sch P; inst_gens := inst_gens P;
         inst_sks := inst_sks P; inst_eqs := es |}) = []) by exact HsksP.
  exact (cv_sks2_talg obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
            Att2_eq_dec _ _ _ java_tys _ _ _ _ Hts2 Hat2 HsksP' Hswf2 Hce HA).
Qed.

Print Assumptions ecl_cv_sks2_proof.
