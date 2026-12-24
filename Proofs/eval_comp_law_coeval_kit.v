(* Shared co-eval lemma kit of eval-comp-law. Helper lemmas only; no statement is proved
   here. Every name starts with cv_kit_. Facts, by tag:
     K6  cv_kit_ok_pres: coeval_tables = cv_ok -> coeval_pres = ce_ok.
     K2  cv_kit_gen_sort*: generators of a presentation are terms of their
         entity (generic, and for a co-eval presentation).
     K3  cv_kit_sat_*: what sat_presents gives about rows, sat_repr,
         sat_gen, sat_nf, sat_fk.
     K1  cv_kit_fsort / cv_kit_where_fsort / cv_kit_fk_fsort: WHERE sides
         and fk images are built from t_gen and t_fk only, at an entity.
     K4  cv_kit_subst_sort: ecl_cv_subst of a K1-shaped term is typed.
     K5  cv_kit_subst_tf: a transform commutes with ecl_cv_subst. *)
From Stdlib Require Import List PeanoNat ZArith Permutation Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_coeval Spec.eval_coeval_pres Spec.eval_coeval_check
  Spec.eval_query_comp Spec.base_term_type.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Proofs.sigma_pw_trans_sort Proofs.eval_query_check.
From CqlCoq Require Proofs.eval_comp_law_coeval_iface Proofs.eval_coeval_chain_pres
  Proofs.eval_query_comp_decl Proofs.base_saturate Proofs.eval_comp_law_s_split
  Proofs.eval_comp_law_coeval_s_F_sort Proofs.eval_coeval_sat_presents.
From CqlCoq Require Spec.base_transform Spec.base_transform_check
  Spec.base_transform_shape Spec.base_sig Spec.eval_query_check Spec.base_decide_free
  Proofs.base_term_type Proofs.base_inst_model_sound_lookup.
Import Proofs.eval_comp_law_coeval_iface.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* K6. coeval_tables = cv_ok gives coeval_pres = ce_ok.                *)
(* ------------------------------------------------------------------ *)

Section CvKitOkPres.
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

  Lemma cv_kit_ok_pres o d fuel order reduction require fast XJ XQ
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
End CvKitOkPres.

Arguments cv_kit_ok_pres {TE IM OK OV NM RT OX V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec} o d fuel order
  reduction require fast XJ XQ JS JT JA Q out _.

(* ------------------------------------------------------------------ *)
(* Small list facts.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma cv_kit_kl {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  NoDup (map fst l) -> In (k, v) l -> key_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros Hn Hi; [destruct Hi|].
  inversion Hn as [|? ? Hk Hn']; subst.
  destruct (dec k k') as [E|E].
  - subst k'. destruct Hi as [Hi|Hi].
    + injection Hi as <-. reflexivity.
    + exfalso. apply Hk. apply in_map_iff. exists (k, v). split; [reflexivity|exact Hi].
  - apply IH; [exact Hn'|]. destruct Hi as [Hi|Hi]; [|exact Hi].
    injection Hi as <- <-. exfalso. apply E. reflexivity.
Qed.

Lemma cv_kit_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  In (k, v) l -> (forall v', In (k, v') l -> v' = v) ->
  Spec.base_term_type.assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intros Hi Hu; [destruct Hi|].
  destruct (dec k k') as [E|E].
  - subst k'. f_equal. apply Hu. left. reflexivity.
  - apply IH.
    + destruct Hi as [Hi|Hi]; [|exact Hi]. injection Hi as <- <-. exfalso. apply E. reflexivity.
    + intros v'' Hv. apply Hu. right. exact Hv.
Qed.

Lemma cv_kit_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  Spec.base_term_type.assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [discriminate H|].
  destruct (dec k k') as [E|E].
  - subst k'. injection H as <-. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma cv_kit_assoc_kl {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k :
  key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma cv_kit_sat_en_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en r :
  In (x, (en, r)) (sat_rows T) -> In x (sat_en En_eq_dec T en).
Proof.
  intro H. unfold sat_en, rows_of. apply in_map_iff.
  exists (x, r). split; [reflexivity|]. apply in_map_iff.
  exists (x, (en, r)). split; [reflexivity|]. apply filter_In. split; [exact H|].
  simpl. destruct (En_eq_dec en en) as [|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma cv_kit_sat_en_row {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en :
  In x (sat_en En_eq_dec T en) -> exists r, In (x, (en, r)) (sat_rows T).
Proof.
  intro H. unfold sat_en, rows_of in H. rewrite map_map in H.
  apply in_map_iff in H. destruct H as [[k [e r]] [Hx Hi]].
  apply filter_In in Hi as [Hin Hf]. simpl in Hx, Hf. subst k.
  destruct (En_eq_dec e en) as [Ee|Ne]; [|discriminate Hf].
  subst e. exists r. exact Hin.
Qed.

(* ------------------------------------------------------------------ *)
(* K2. Generators are terms of their entity.                           *)
(* ------------------------------------------------------------------ *)

Section CvKitGen.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd : forall x y : Fk, {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd : forall x y : Sk, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End : forall x y : En, {x = y} + {x <> y}.

  Local Abbreviation PET := (Spec.base_saturate_correct.pres_en_term
    Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma cv_kit_gen_sort_lk (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) g e :
    Spec.base_term_type.assoc_lookup Gend g (inst_gens P) = Some e ->
    PET P e (t_gen g).
  Proof.
    exact (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_en_gen
      Vd Tyd Symd Fkd Attd Gend Skd Objd End P g e).
  Qed.

  Lemma cv_kit_gen_sort_inv (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) g e :
    PET P e (t_gen g) ->
    Spec.base_term_type.assoc_lookup Gend g (inst_gens P) = Some e.
  Proof.
    unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of,
      Spec.base_saturate_correct.col_theory.
    cbn [Spec.base_decide_cong.kb_sort].
    rewrite Proofs.sigma_pw_trans_sort.ks_gen.
    change (col_gens (inst_collage P)) with (inst_gens P).
    destruct (Spec.base_term_type.assoc_lookup Gend g (inst_gens P)) as [e'|];
      intro H; [|discriminate H].
    injection H as ->. reflexivity.
  Qed.

  (* K2: (g, en) in inst_gens P, with generator entities unique. *)
  Lemma cv_kit_gen_sort (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) g en :
    (forall e', In (g, e') (inst_gens P) -> e' = en) ->
    In (g, en) (inst_gens P) -> PET P en (t_gen g).
  Proof.
    intros Hu Hi. apply cv_kit_gen_sort_lk. apply cv_kit_assoc; [exact Hi|exact Hu].
  Qed.

  Lemma cv_kit_gen_sort_nodup (P : inst_pres V Ty En Sym Fk Att Gen Sk Obj) g en :
    NoDup (map fst (inst_gens P)) ->
    In (g, en) (inst_gens P) -> PET P en (t_gen g).
  Proof.
    intros Hn Hi. apply cv_kit_gen_sort_lk.
    rewrite <- cv_kit_assoc_kl. apply cv_kit_kl; assumption.
  Qed.
End CvKitGen.

Arguments cv_kit_gen_sort_lk {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End P g e _.
Arguments cv_kit_gen_sort_inv {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End P g e _.
Arguments cv_kit_gen_sort {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End P g en _ _.
Arguments cv_kit_gen_sort_nodup {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End P g en _ _.

(* K2 for a co-eval presentation: P = coeval_pres... Q, Q's FROM
   variables not repeated. *)
Section CvKitCvGen.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Variable JS : schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 (Spec.eval_coeval_pres.ce_gen V En2)
                 (Spec.eval_coeval_pres.ce_sk V En2 Sk Att2) Obj.
  Hypothesis HP : Spec.eval_coeval_pres.coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2
      Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q
    = Spec.eval_coeval_pres.ce_ok P.
  Hypothesis Hnd : forall t b, q_block_of En2_eq_dec Q t = Some b ->
    NoDup (map fst (qb_from b)).

  Local Abbreviation PET := (Spec.base_saturate_correct.pres_en_term
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec)
    (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att2_eq_dec)
    Obj_eq_dec En1_eq_dec).

  Lemma cv_kit_cv_gen_uniq g e1 e2 :
    In (g, e1) (inst_gens P) -> In (g, e2) (inst_gens P) -> e1 = e2.
  Proof.
    apply (Proofs.eval_comp_law_coeval_s_F_sort.cv_F_sort_uniq En2_eq_dec Q
      (inst_gens P)); [|exact Hnd].
    intros g0 en0 H0.
    destruct (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP _ _ H0)
      as (v0 & j0 & t0 & b0 & E0 & _ & _ & Hb0 & Hg0).
    exists v0, j0, t0, b0. auto.
  Qed.

  Lemma cv_kit_cv_gen_sort g en :
    In (g, en) (inst_gens P) -> PET P en (t_gen g).
  Proof.
    intro Hi. apply cv_kit_gen_sort; [|exact Hi].
    intros e' H'. exact (cv_kit_cv_gen_uniq _ _ _ H' Hi).
  Qed.

  Lemma cv_kit_cv_gen_lk g en :
    In (g, en) (inst_gens P) ->
    Spec.base_term_type.assoc_lookup
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec) g (inst_gens P)
    = Some en.
  Proof.
    intro Hi. apply cv_kit_assoc; [exact Hi|].
    intros e' H'. exact (cv_kit_cv_gen_uniq _ _ _ H' Hi).
  Qed.

  (* The generator (v, j, t) of a FROM variable v: en of t's block, at
     a row j of JT at t, is a term of en. *)
  Lemma cv_kit_cv_gen_of_sort v j t b en :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    q_block_of En2_eq_dec Q t = Some b ->
    In (v, en) (qb_gens_of (qb_from b)) ->
    PET P en (t_gen ((v, j, t) : Spec.eval_coeval_pres.ce_gen V En2)).
  Proof.
    intros Ht Hj Hb Hv. apply cv_kit_cv_gen_sort.
    exact (Proofs.eval_coeval_chain_pres.cep_gens_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ HP v j t b en Ht Hj Hb Hv).
  Qed.

  (* Converse: a generator term of P of entity en is such a copy. *)
  Lemma cv_kit_cv_gen_inv g en :
    PET P en (t_gen g) ->
    exists v j t b, g = (v, j, t) /\ In t (sch_ens JS) /\
      In j (sat_en En2_eq_dec JT t) /\
      q_block_of En2_eq_dec Q t = Some b /\
      In (v, en) (qb_gens_of (qb_from b)).
  Proof.
    intro H. apply cv_kit_gen_sort_inv in H. apply cv_kit_assoc_in in H.
    exact (Proofs.eval_coeval_chain_pres.cep_gens_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ _ _ _ HP _ _ H).
  Qed.
End CvKitCvGen.

Arguments cv_kit_cv_gen_uniq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q P HP Hnd g e1 e2 _ _.
Arguments cv_kit_cv_gen_sort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q P HP Hnd g en _.
Arguments cv_kit_cv_gen_lk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
  Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q P HP Hnd g en _.
Arguments cv_kit_cv_gen_of_sort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q P HP Hnd v j t b en _ _ _ _.
Arguments cv_kit_cv_gen_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q P HP g en _.

(* ------------------------------------------------------------------ *)
(* K3. What sat_presents gives.                                        *)
(* ------------------------------------------------------------------ *)

Section CvKitSat.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd : forall x y : Fk, {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd : forall x y : Sk, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End : forall x y : En, {x = y} + {x <> y}.
  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Hypothesis HS : Spec.base_saturate_correct.sat_presents
    Vd Tyd Symd Fkd Attd Gend Skd Objd End I T.

  Local Abbreviation PET := (Spec.base_saturate_correct.pres_en_term
    Vd Tyd Symd Fkd Attd Gend Skd Objd End I).
  Local Abbreviation PROV := (Spec.base_saturate_correct.pres_provable
    Vd Tyd Symd Fkd Attd Gend Skd Objd End I).

  Lemma cv_kit_sat_row x en r :
    In (x, (en, r)) (sat_rows T) ->
    key_lookup Nat.eq_dec x (sat_rows T) = Some (en, r) /\
    sat_repr T x = Some r /\ In x (sat_en End T en) /\ PET en r.
  Proof.
    intro H. destruct HS as (H1 & H2 & _).
    assert (Hk : key_lookup Nat.eq_dec x (sat_rows T) = Some (en, r))
      by exact (cv_kit_kl Nat.eq_dec _ _ _ H1 H).
    split; [exact Hk|]. split; [unfold sat_repr; rewrite Hk; reflexivity|].
    split; [exact (cv_kit_sat_en_in End T x en r H)|]. exact (H2 _ _ _ H).
  Qed.

  (* K3 main: a row of en has a representative, a term of en. *)
  Lemma cv_kit_sat_repr j en :
    In j (sat_en End T en) ->
    exists r, sat_repr T j = Some r /\ PET en r /\
      In (j, (en, r)) (sat_rows T) /\
      key_lookup Nat.eq_dec j (sat_rows T) = Some (en, r).
  Proof.
    intro H. destruct (cv_kit_sat_en_row End T j en H) as [r Hr].
    destruct (cv_kit_sat_row _ _ _ Hr) as (Hk & Hs & _ & Hp).
    exists r. auto.
  Qed.

  (* Clause 6, with the row read back by key_lookup. *)
  Lemma cv_kit_sat_gen g en :
    PET en (t_gen g) ->
    exists x r, sat_gen Fkd Gend T g = Some x /\ In (x, (en, r)) (sat_rows T) /\
      key_lookup Nat.eq_dec x (sat_rows T) = Some (en, r) /\
      sat_repr T x = Some r /\ In x (sat_en End T en) /\
      PROV (t_gen g) r /\ PET en r.
  Proof.
    intro H. destruct HS as (_ & _ & _ & _ & _ & H6).
    destruct (H6 _ _ H) as (x & r & Hg & Hr & Hp).
    destruct (cv_kit_sat_row _ _ _ Hr) as (Hk & Hs & Hin & He).
    exists x, r. auto 10.
  Qed.

  (* Clause 3, with the row read back by key_lookup. *)
  Lemma cv_kit_sat_nf t en :
    PET en t ->
    exists x r, Spec.base_saturate_correct.sat_nf Fkd Gend T t = Some x /\
      In (x, (en, r)) (sat_rows T) /\
      key_lookup Nat.eq_dec x (sat_rows T) = Some (en, r) /\
      sat_repr T x = Some r /\ In x (sat_en End T en) /\
      PROV t r /\ PET en r.
  Proof.
    intro H. destruct HS as (_ & _ & H3 & _).
    destruct (H3 _ _ H) as (x & r & Hg & Hr & Hp).
    destruct (cv_kit_sat_row _ _ _ Hr) as (Hk & Hs & Hin & He).
    exists x, r. auto 10.
  Qed.

  (* Clause 5, with the row read back by key_lookup. *)
  Lemma cv_kit_sat_fk x en e2 r k :
    In (x, (en, r)) (sat_rows T) -> PET e2 (t_fk k r) ->
    exists y r', sat_fk Fkd T k x = Some y /\ In (y, (e2, r')) (sat_rows T) /\
      key_lookup Nat.eq_dec y (sat_rows T) = Some (e2, r') /\
      sat_repr T y = Some r' /\ In y (sat_en End T e2) /\
      PROV (t_fk k r) r' /\ PET e2 r'.
  Proof.
    intros Hx H. destruct HS as (_ & _ & _ & _ & H5 & _).
    destruct (H5 _ _ _ _ _ Hx H) as (y & r' & Hg & Hr & Hp).
    destruct (cv_kit_sat_row _ _ _ Hr) as (Hk & Hs & Hin & He).
    exists y, r'. auto 10.
  Qed.

  (* Clause 1 + 4: two rows with provably equal representatives. *)
  Lemma cv_kit_sat_same x y en en' r r' :
    In (x, (en, r)) (sat_rows T) -> In (y, (en', r')) (sat_rows T) ->
    PROV r r' -> x = y /\ en = en' /\ r = r'.
  Proof.
    intros Hx Hy Hp. destruct HS as (H1 & _ & _ & H4 & _).
    pose proof (H4 _ _ _ _ _ _ Hx Hy Hp) as E. subst y.
    pose proof (cv_kit_kl Nat.eq_dec _ _ _ H1 Hx) as K1.
    pose proof (cv_kit_kl Nat.eq_dec _ _ _ H1 Hy) as K2.
    rewrite K1 in K2. injection K2 as <- <-. auto.
  Qed.
End CvKitSat.

Arguments cv_kit_sat_row {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End I T HS x en r _.
Arguments cv_kit_sat_repr {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End I T HS j en _.
Arguments cv_kit_sat_gen {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End I T HS g en _.
Arguments cv_kit_sat_nf {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End I T HS t en _.
Arguments cv_kit_sat_fk {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End I T HS x en e2 r k _ _.
Arguments cv_kit_sat_same {V Ty En Sym Fk Att Gen Sk Obj} Vd Tyd Symd Fkd Attd
  Gend Skd Objd End I T HS x y en en' r r' _ _ _.

(* ------------------------------------------------------------------ *)
(* K1. Entity-sorted query terms: only t_gen and t_fk.                 *)
(* ------------------------------------------------------------------ *)

(* The entity of a term built from generators and foreign keys only,
   read from a foreign-key table fks and a generator table gens; None for
   any other term, an unknown generator or foreign key, or a foreign key
   applied at the wrong entity. Some en exactly says: the term is
   K1-shaped (t_gen / t_fk only), and well sorted at en. *)
Section CvKitFsort.
  Variables V Ty Sym Fk Att G K Obj En : Type.
  Variable Fkd : forall x y : Fk, {x = y} + {x <> y}.
  Variable End : forall x y : En, {x = y} + {x <> y}.
  Variable Gd : forall x y : G, {x = y} + {x <> y}.
  Variable fks : list (Fk * (En * En)).
  Variable gens : list (G * En).

  Fixpoint cv_kit_fsort (t : term V Ty Sym Fk Att G K Obj) : option En :=
    match t with
    | t_gen g => Spec.base_term_type.assoc_lookup Gd g gens
    | t_fk k u =>
        match cv_kit_fsort u with
        | Some e =>
            match Spec.base_term_type.assoc_lookup Fkd k fks with
            | Some (e1, e2) => if End e e1 then Some e2 else None
            | None => None
            end
        | None => None
        end
    | _ => None
    end.

  Lemma cv_kit_fsort_fk k u en :
    cv_kit_fsort (t_fk k u) = Some en ->
    exists e1, cv_kit_fsort u = Some e1 /\
      Spec.base_term_type.assoc_lookup Fkd k fks = Some (e1, en).
  Proof.
    cbn [cv_kit_fsort].
    destruct (cv_kit_fsort u) as [e|]; [|discriminate].
    destruct (Spec.base_term_type.assoc_lookup Fkd k fks) as [[e1 e2]|]; [|discriminate].
    destruct (End e e1) as [->|]; [|discriminate].
    intro H. injection H as ->. exists e1. auto.
  Qed.

  Lemma cv_kit_fsort_gen g en :
    cv_kit_fsort (t_gen g) = Some en ->
    Spec.base_term_type.assoc_lookup Gd g gens = Some en.
  Proof. exact (fun H => H). Qed.
End CvKitFsort.

Arguments cv_kit_fsort {V Ty Sym Fk Att G K Obj En} Fkd End Gd fks gens t.
Arguments cv_kit_fsort_fk {V Ty Sym Fk Att G K Obj En} Fkd End Gd fks gens k u en _.
Arguments cv_kit_fsort_gen {V Ty Sym Fk Att G K Obj En} Fkd End Gd fks gens g en _.

Lemma cv_kit_maps_nil {K X : Type} (k : K) (v : X) :
  ~ Spec.base_term_type.maps_to [] k v.
Proof.
  intros (l1 & l2 & E & _). destruct l1; discriminate E.
Qed.

(* has_sort in empty contexts at an entity: K1-shaped, sorted. *)
Lemma cv_kit_has_sort_fsort {V Ty En Sym Fk Att G K Obj Cls : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G K Cls)
    (t : term V Ty Sym Fk Att G K Obj) s :
  Spec.base_term_type.has_sort obj_test D [] [] t s ->
  forall en, s = Spec.base_term_type.s_en en ->
  cv_kit_fsort Fkd End Gd (Spec.base_term_type.td_fks D)
    (Spec.base_term_type.td_gens D) t = Some en.
Proof.
  induction 1 as [x ty Hm _ _|x en0 Hm _ _|o ty c _ _ _|f args dom cod _ _ _
                 |a arg en0 ty _ _ _ _|k arg en1 en2 Hk Ha IH _|g en0 Hg _|s0 ty _ _];
    intros en E; try discriminate E.
  - exfalso. exact (cv_kit_maps_nil _ _ Hm).
  - injection E as <-. cbn [cv_kit_fsort].
    rewrite (IH en1 eq_refl).
    rewrite (proj2 (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Fkd _ _ _) Hk).
    destruct (End en1 en1) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
  - injection E as <-. cbn [cv_kit_fsort].
    exact (proj2 (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Gd _ _ _) Hg).
Qed.

Lemma cv_kit_has_sort_declared {V Ty En Sym Fk Att G K Obj Cls : Type}
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G K Cls)
    ctxt ctxe (t : term V Ty Sym Fk Att G K Obj) s :
  Spec.base_term_type.has_sort obj_test D ctxt ctxe t s ->
  Spec.base_term_type.sort_declared D s.
Proof. destruct 1; assumption. Qed.

(* term_type in empty contexts: an entity answer gives cv_kit_fsort. *)
Lemma cv_kit_term_type_fsort {V Ty En Sym Fk Att G K Obj Cls : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (Kd : forall x y : K, {x = y} + {x <> y})
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G K Cls)
    (t : term V Ty Sym Fk Att G K Obj) en :
  Spec.base_term_type.term_type obj_test D [] [] Vd Tyd End Symd Fkd Attd Gd Kd t
    = Spec.base_term_type.type_ok (Spec.base_term_type.s_en en) ->
  cv_kit_fsort Fkd End Gd (Spec.base_term_type.td_fks D)
    (Spec.base_term_type.td_gens D) t = Some en.
Proof.
  intro H.
  apply (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
    obj_test D [] [] Vd Tyd End Symd Fkd Attd Gd Kd t _)) in H.
  exact (cv_kit_has_sort_fsort Fkd End Gd obj_test D t _ H en eq_refl).
Qed.

(* With no declared type, a term_type answer is an entity. *)
Lemma cv_kit_term_type_en {V Ty En Sym Fk Att G K Obj Cls : Type}
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Symd : forall x y : Sym, {x = y} + {x <> y})
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (Attd : forall x y : Att, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    (Kd : forall x y : K, {x = y} + {x <> y})
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (D : Spec.base_term_type.term_decls Ty En Sym Fk Att G K Cls)
    (t : term V Ty Sym Fk Att G K Obj) s :
  Spec.base_sig.sig_sorts (Spec.base_term_type.td_sig D) = [] ->
  Spec.base_term_type.term_type obj_test D [] [] Vd Tyd End Symd Fkd Attd Gd Kd t
    = Spec.base_term_type.type_ok s ->
  exists en, s = Spec.base_term_type.s_en en.
Proof.
  intros Hs H.
  apply (proj1 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
    obj_test D [] [] Vd Tyd End Symd Fkd Attd Gd Kd t _)) in H.
  apply cv_kit_has_sort_declared in H.
  destruct s as [ty|en]; [|exists en; reflexivity].
  exfalso. cbn in H. unfold Spec.base_sig.sig_has_sort in H. rewrite Hs in H. exact H.
Qed.

Section CvKitQuery.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable d_of : En2 -> Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 V V Obj).
  Variable qfuel : nat.
  Variable fk_dv : Fk2 -> bool.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Hypothesis Hchk : Spec.eval_query_check.eval_query_check java_tys java_tys obj_test
       V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv false Q
     = Spec.eval_query_check.eqc_ok.

  Local Abbreviation FS b := (cv_kit_fsort Fk1_eq_dec En1_eq_dec V_eq_dec
    (sch_fks (q_src Q)) (qb_gens_of (qb_from b))).

  (* K1, WHERE: both sides of a WHERE equation of a block are K1-shaped,
     at one entity of the frozen block (empty source typeside). *)
  Lemma cv_kit_where_fsort e b w :
    sch_ts (q_src Q) = ts_empty ->
    q_block_of En2_eq_dec Q e = Some b -> In w (qb_where b) ->
    exists en, FS b (ieq_lhs w) = Some en /\ FS b (ieq_rhs w) = Some en.
  Proof.
    intros Hts Hb Hw.
    destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1
      En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel
      fk_dv false Q (or_introl Hchk)) as (_ & Hsorted & _).
    destruct (proj2 (proj2 (Hsorted e b Hb)) w Hw) as (s & Hl & Hr).
    unfold Spec.eval_query_check.q_frozen_type in Hl, Hr.
    assert (Hen : exists en, s = Spec.base_term_type.s_en en).
    { eapply cv_kit_term_type_en. 2: exact Hl.
      unfold Spec.eval_query_check.q_frozen_decls.
      cbn [Spec.base_term_type.td_sig]. rewrite Hts. reflexivity. }
    destruct Hen as [en ->].
    exists en. split.
    - exact (cv_kit_term_type_fsort _ _ _ _ _ _ _ _ obj_test _ _ en Hl).
    - exact (cv_kit_term_type_fsort _ _ _ _ _ _ _ _ obj_test _ _ en Hr).
  Qed.

  (* K1, foreign keys: for a target fk k: e1 -> e2, the clause of k
     sends each FROM variable x: en of e2's block to a K1-shaped term
     of e1's block at en. *)
  Lemma cv_kit_fk_fsort k e1 e2 b1 b2 :
    Spec.base_term_type.assoc_lookup Fk2_eq_dec k (sch_fks (q_dst Q)) = Some (e1, e2) ->
    q_block_of En2_eq_dec Q e1 = Some b1 ->
    q_block_of En2_eq_dec Q e2 = Some b2 ->
    exists c, q_fk_of Fk2_eq_dec Q k = Some c /\
      forall x en, In (x, en) (qb_gens_of (qb_from b2)) ->
        exists s, Spec.base_term_type.assoc_lookup V_eq_dec x (qk_gens c) = Some s /\
          FS b1 s = Some en.
  Proof.
    intros Hkl Hb1 Hb2.
    destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1
      En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel
      fk_dv false Q (or_introl Hchk)) as (Htot & _ & Hfk).
    assert (Hhk : Spec.base_term_type.has_key (q_fks Q) k).
    { apply (proj1 (proj2 (proj2 (proj2 (proj2 Htot))))).
      exists (e1, e2). exact (cv_kit_assoc_in _ _ _ _ Hkl). }
    destruct (Hfk k Hhk e1 e2 Hkl) as (T & Et & Hgens & _).
    unfold q_fk_transform in Et. rewrite Hkl, Hb2, Hb1 in Et.
    destruct (q_fk_of Fk2_eq_dec Q k) as [c|]; [|discriminate Et].
    injection Et as <-. exists c. split; [reflexivity|].
    intros x en Hx.
    destruct (Hgens x en Hx) as (u & Hu & Hty).
    exists u. split; [exact Hu|].
    unfold Spec.eval_query_check.q_tf_dst_type, Spec.base_transform_check.tfc_dst_type,
      Spec.base_transform_shape.tsh_type in Hty.
    exact (cv_kit_term_type_fsort _ _ _ _ _ _ _ _ obj_test _ _ en Hty).
  Qed.
End CvKitQuery.

Arguments cv_kit_where_fsort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} java_tys
  obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv Q Hchk e b w _ _ _.
Arguments cv_kit_fk_fsort {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls} java_tys
  obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel fk_dv Q Hchk k e1 e2 b1 b2 _ _ _.

(* ------------------------------------------------------------------ *)
(* K4. The sort of ecl_cv_subst a s.                                   *)
(* ------------------------------------------------------------------ *)

Lemma cv_kit_subst_gen {V Ty Sym Fk Att G K Obj : Type}
    (a : V -> term V Ty Sym Fk Att G K Obj) v :
  ecl_cv_subst a (t_gen v) = a v.
Proof. reflexivity. Qed.

Lemma cv_kit_subst_fk {V Ty Sym Fk Att G K Obj : Type}
    (a : V -> term V Ty Sym Fk Att G K Obj) k u :
  ecl_cv_subst a (t_fk k u) = t_fk k (ecl_cv_subst a u).
Proof. reflexivity. Qed.

Section CvKitSubstSort.
  Variables V Ty En Sym Fk Att G K Obj : Type.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd : forall x y : Fk, {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gd : forall x y : G, {x = y} + {x <> y}.
  Variable Kd : forall x y : K, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End : forall x y : En, {x = y} + {x <> y}.

  Local Abbreviation PET := (Spec.base_saturate_correct.pres_en_term
    Vd Tyd Symd Fkd Attd Gd Kd Objd End).

  (* A foreign key of P's schema applied to a term of its source. *)
  Lemma cv_kit_fk_sort (P : inst_pres V Ty En Sym Fk Att G K Obj) k u e1 e2 :
    Spec.base_term_type.assoc_lookup Fkd k (sch_fks (inst_sch P)) = Some (e1, e2) ->
    PET P e1 u -> PET P e2 (t_fk k u).
  Proof.
    intros Hk Hu.
    unfold Spec.base_saturate_correct.pres_en_term, Spec.base_decide_sound.sort_of in *.
    eapply Proofs.base_inst_model_sound_lookup.ks_fk_intro; [|exact Hu].
    cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory col_to_kb].
    rewrite Proofs.base_inst_model_sound_lookup.fk_lk.
    change (col_fks (inst_collage P)) with (sch_fks (inst_sch P)).
    rewrite cv_kit_assoc_kl, Hk. reflexivity.
  Qed.

  (* K4. *)
  Lemma cv_kit_subst_sort (P : inst_pres V Ty En Sym Fk Att G K Obj)
      (a : V -> term V Ty Sym Fk Att G K Obj) (gens : list (V * En))
      (s : term V Ty Sym Fk Att V V Obj) en :
    cv_kit_fsort Fkd End Vd (sch_fks (inst_sch P)) gens s = Some en ->
    (forall x e', Spec.base_term_type.assoc_lookup Vd x gens = Some e' ->
       PET P e' (a x)) ->
    PET P en (ecl_cv_subst a s).
  Proof.
    intros Hs Ha. revert en Hs.
    induction s as [x|f args|b u IH|k u IH|v|z|o ty]; intros en Hs;
      try discriminate Hs.
    - apply cv_kit_fsort_fk in Hs. destruct Hs as (e1 & Hu & Hk).
      rewrite cv_kit_subst_fk. exact (cv_kit_fk_sort P k _ e1 en Hk (IH e1 Hu)).
    - exact (Ha v en Hs).
  Qed.
End CvKitSubstSort.

Arguments cv_kit_fk_sort {V Ty En Sym Fk Att G K Obj} Vd Tyd Symd Fkd Attd Gd Kd
  Objd End P k u e1 e2 _ _.
Arguments cv_kit_subst_sort {V Ty En Sym Fk Att G K Obj} Vd Tyd Symd Fkd Attd Gd Kd
  Objd End P a gens s en _ _.

(* ------------------------------------------------------------------ *)
(* K5. A transform commutes with ecl_cv_subst on K1-shaped terms.      *)
(* ------------------------------------------------------------------ *)

Lemma cv_kit_subst_tf {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Vd : forall x y : V, {x = y} + {x <> y})
    (Gen1d : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    (fks : list (Fk * (En * En))) (gens : list (V * En))
    (a : V -> term V Ty Sym Fk Att Gen1 Sk1 Obj)
    (a' : V -> term V Ty Sym Fk Att Gen2 Sk2 Obj)
    (s : term V Ty Sym Fk Att V V Obj) en :
  cv_kit_fsort Fkd End Vd fks gens s = Some en ->
  (forall x e', Spec.base_term_type.assoc_lookup Vd x gens = Some e' ->
     Spec.base_transform.tf_apply Gen1d Sk1d T (a x) = inl (a' x)) ->
  Spec.base_transform.tf_apply Gen1d Sk1d T (ecl_cv_subst a s)
    = inl (ecl_cv_subst a' s).
Proof.
  intros Hs Ha. revert en Hs.
  induction s as [x|f args|b u IH|k u IH|v|z|o ty]; intros en Hs;
    try discriminate Hs.
  - apply cv_kit_fsort_fk in Hs. destruct Hs as (e1 & Hu & _).
    rewrite !cv_kit_subst_fk. cbn [Spec.base_transform.tf_apply].
    rewrite (IH e1 Hu). reflexivity.
  - exact (Ha v en Hs).
Qed.

(* ------------------------------------------------------------------ *)
(* K5 (cont.). Shape predicate, commuting maps with ecl_cv_subst.      *)
(* ------------------------------------------------------------------ *)

(* t is built from t_fk and t_gen only, every generator satisfying Pv. *)
Fixpoint cv_kit_shape {V Ty Sym Fk Att G K Obj : Type} (Pv : G -> Prop)
    (t : term V Ty Sym Fk Att G K Obj) : Prop :=
  match t with
  | t_gen g => Pv g
  | t_fk _ u => cv_kit_shape Pv u
  | _ => False
  end.

Lemma cv_kit_shape_mono {V Ty Sym Fk Att G K Obj : Type} (P P' : G -> Prop)
    (t : term V Ty Sym Fk Att G K Obj) :
  (forall x, P x -> P' x) -> cv_kit_shape P t -> cv_kit_shape P' t.
Proof.
  intro H. induction t as [x|f args|b u IH|k u IH|v|z|o ty]; cbn; auto.
Qed.

Lemma cv_kit_shape_and {V Ty Sym Fk Att G K Obj : Type} (P P' : G -> Prop)
    (t : term V Ty Sym Fk Att G K Obj) :
  cv_kit_shape P t -> cv_kit_shape P' t -> cv_kit_shape (fun x => P x /\ P' x) t.
Proof.
  induction t as [x|f args|b u IH|k u IH|v|z|o ty]; cbn; auto.
Qed.

Lemma cv_kit_fsort_shape {V Ty Sym Fk Att G K Obj En : Type}
    (Fkd : forall x y : Fk, {x = y} + {x <> y})
    (End : forall x y : En, {x = y} + {x <> y})
    (Gd : forall x y : G, {x = y} + {x <> y})
    fks gens (t : term V Ty Sym Fk Att G K Obj) en :
  cv_kit_fsort Fkd End Gd fks gens t = Some en ->
  cv_kit_shape (fun g => exists e, Spec.base_term_type.assoc_lookup Gd g gens = Some e) t.
Proof.
  revert en. induction t as [x|f args|b u IH|k u IH|v|z|o ty]; intros en H;
    try discriminate H.
  - apply cv_kit_fsort_fk in H. destruct H as (e1 & Hu & _). exact (IH e1 Hu).
  - cbn. exists en. exact H.
Qed.

Lemma cv_kit_subst_ext {V Ty Sym Fk Att G K Obj : Type}
    (a b : V -> term V Ty Sym Fk Att G K Obj) (s : term V Ty Sym Fk Att V V Obj) :
  cv_kit_shape (fun x => a x = b x) s -> ecl_cv_subst a s = ecl_cv_subst b s.
Proof.
  induction s as [x|f args|c u IH|k u IH|v|z|o ty]; cbn [cv_kit_shape]; try contradiction.
  - intro H. rewrite !cv_kit_subst_fk, (IH H). reflexivity.
  - intro H. exact H.
Qed.

(* ce_term_map (so ce_copy) commutes with ecl_cv_subst. *)
Lemma cv_kit_map_subst {V Ty Sym Fk Att G K G' K' Obj : Type}
    (fg : G -> G') (fs : K -> K') (Pv : V -> Prop)
    (a : V -> term V Ty Sym Fk Att G K Obj) (s : term V Ty Sym Fk Att V V Obj) :
  cv_kit_shape Pv s ->
  Spec.eval_coeval_pres.ce_term_map (fun k => k) (fun b => b) fg fs (ecl_cv_subst a s)
  = ecl_cv_subst
      (fun x => Spec.eval_coeval_pres.ce_term_map (fun k => k) (fun b => b) fg fs (a x)) s.
Proof.
  induction s as [x|f args|c u IH|k u IH|v|z|o ty]; cbn [cv_kit_shape]; try contradiction.
  - intro H. rewrite !cv_kit_subst_fk. cbn [Spec.eval_coeval_pres.ce_term_map].
    rewrite (IH H). reflexivity.
  - intros _. reflexivity.
Qed.

(* A map F from terms to terms-or-error that goes into foreign keys. *)
Section CvKitF.
  Variables V Ty Sym Fk Att G1 K1 G2 K2 Obj E : Type.
  Variable F : term V Ty Sym Fk Att G1 K1 Obj -> term V Ty Sym Fk Att G2 K2 Obj + E.
  Hypothesis HF : forall k u, F (t_fk k u) =
    match F u with inl u' => inl (t_fk k u') | inr e => inr e end.

  Definition cv_kit_dflt (a : V -> term V Ty Sym Fk Att G1 K1 Obj) (x : V)
      : term V Ty Sym Fk Att G2 K2 Obj :=
    match F (a x) with inl t => t | inr _ => t_var x end.

  Lemma cv_kit_F_subst (a : V -> term V Ty Sym Fk Att G1 K1 Obj)
      (a' : V -> term V Ty Sym Fk Att G2 K2 Obj) (s : term V Ty Sym Fk Att V V Obj) :
    cv_kit_shape (fun x => F (a x) = inl (a' x)) s ->
    F (ecl_cv_subst a s) = inl (ecl_cv_subst a' s).
  Proof.
    induction s as [x|f args|c u IH|k u IH|v|z|o ty]; cbn [cv_kit_shape]; try contradiction.
    - intro H. rewrite !cv_kit_subst_fk, HF, (IH H). reflexivity.
    - intro H. exact H.
  Qed.

  Lemma cv_kit_F_subst_inv (Pv : V -> Prop) (a : V -> term V Ty Sym Fk Att G1 K1 Obj)
      (s : term V Ty Sym Fk Att V V Obj) z :
    cv_kit_shape Pv s -> F (ecl_cv_subst a s) = inl z ->
    cv_kit_shape (fun x => Pv x /\ F (a x) = inl (cv_kit_dflt a x)) s /\
    z = ecl_cv_subst (cv_kit_dflt a) s.
  Proof.
    revert z.
    induction s as [x|f args|c u IH|k u IH|v|z0|o ty]; intro z; cbn [cv_kit_shape]; try contradiction.
    - intros H Hz. rewrite cv_kit_subst_fk, HF in Hz.
      destruct (F (ecl_cv_subst a u)) as [u'|e] eqn:Eu; [|discriminate Hz].
      injection Hz as <-. destruct (IH u' H eq_refl) as [IH1 IH2].
      split; [exact IH1|]. rewrite cv_kit_subst_fk, IH2. reflexivity.
    - intros H Hz. rewrite cv_kit_subst_gen in Hz. rewrite cv_kit_subst_gen.
      unfold cv_kit_dflt. cbv beta. rewrite Hz.
      split; [split; [exact H|reflexivity]|reflexivity].
  Qed.
End CvKitF.

Arguments cv_kit_dflt {V Ty Sym Fk Att G1 K1 G2 K2 Obj E} F a x.
Arguments cv_kit_F_subst {V Ty Sym Fk Att G1 K1 G2 K2 Obj E} F HF a a' s _.
Arguments cv_kit_F_subst_inv {V Ty Sym Fk Att G1 K1 G2 K2 Obj E} F HF Pv a s z _ _.

(* The three maps of query composition go into foreign keys. *)
Lemma cv_kit_tf_fk {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1d : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) k u :
  Spec.base_transform.tf_apply Gen1d Sk1d T (t_fk k u) =
  match Spec.base_transform.tf_apply Gen1d Sk1d T u with
  | inl u' => inl (t_fk k u') | inr e => inr e end.
Proof. reflexivity. Qed.

Lemma cv_kit_tf_gen {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1d : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) g u :
  Spec.base_term_type.assoc_lookup Gen1d g (Spec.base_transform.tf_gens T) = Some u ->
  Spec.base_transform.tf_apply Gen1d Sk1d T (t_gen g) = inl u.
Proof.
  intro H. cbn. unfold Spec.base_transform.tf_gen_img. rewrite H. reflexivity.
Qed.

Lemma cv_kit_tf_gen_inv {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1d : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1d : forall x y : Sk1, {x = y} + {x <> y})
    (T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) g u :
  Spec.base_transform.tf_apply Gen1d Sk1d T (t_gen g) = inl u ->
  Spec.base_term_type.assoc_lookup Gen1d g (Spec.base_transform.tf_gens T) = Some u.
Proof.
  cbn. unfold Spec.base_transform.tf_gen_img.
  destruct (Spec.base_term_type.assoc_lookup Gen1d g (Spec.base_transform.tf_gens T));
    intro H; [injection H as ->; reflexivity|discriminate H].
Qed.

Section CvKitQc.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.

  Lemma cv_kit_apply_fk ts k u :
    Spec.eval_query_comp.qc_apply V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
      Obj Cls V_eq_dec ts (t_fk k u) =
    match Spec.eval_query_comp.qc_apply V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3
      Att3 Obj Cls V_eq_dec ts u with
    | inl u' => inl (t_fk k u') | inr e => inr e end.
  Proof.
    revert u. induction ts as [|[k' T] ts IH]; intro u; [reflexivity|].
    cbn [Spec.eval_query_comp.qc_apply]. rewrite cv_kit_tf_fk.
    destruct (Spec.base_transform.tf_apply V_eq_dec V_eq_dec T u) as [u'|m];
      [exact (IH u')|reflexivity].
  Qed.

  Lemma cv_kit_rename_fk b f k u :
    Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj
      Cls b f (t_fk k u) =
    match Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
      Obj Cls b f u with
    | inl u' => inl (t_fk k u') | inr e => inr e end.
  Proof. reflexivity. Qed.
End CvKitQc.

Arguments cv_kit_apply_fk {V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  V_eq_dec ts k u.
Arguments cv_kit_rename_fk {V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls}
  b f k u.

Print Assumptions cv_kit_ok_pres.
Print Assumptions cv_kit_gen_sort.
Print Assumptions cv_kit_gen_sort_inv.
Print Assumptions cv_kit_cv_gen_sort.
Print Assumptions cv_kit_cv_gen_inv.
Print Assumptions cv_kit_sat_repr.
Print Assumptions cv_kit_sat_gen.
Print Assumptions cv_kit_sat_nf.
Print Assumptions cv_kit_sat_fk.
Print Assumptions cv_kit_sat_same.
Print Assumptions cv_kit_has_sort_fsort.
Print Assumptions cv_kit_term_type_fsort.
Print Assumptions cv_kit_where_fsort.
Print Assumptions cv_kit_fk_fsort.
Print Assumptions cv_kit_fk_sort.
Print Assumptions cv_kit_subst_sort.
Print Assumptions cv_kit_subst_tf.
Print Assumptions cv_kit_map_subst.
Print Assumptions cv_kit_F_subst.
Print Assumptions cv_kit_F_subst_inv.
Print Assumptions cv_kit_apply_fk.
