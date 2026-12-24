(* Co-eval nulls: moved out of eval_id_law.v (same names, same proofs) so
   eval_id_law_c4_onto.v can import them without an import cycle. *)
From Stdlib Require Import List PeanoNat Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance.
From CqlCoq Require Import Proofs.eval_query_id Proofs.talg_nf_sorts.

Section CoevalPres.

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

  (* A finished co-eval run hands back the presentation coeval_pres made. *)
  Lemma cv_ok_pres o d fuel order reduction require fast XJ XQ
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

End CoevalPres.

(* ce_all whose every element answers [] (or fails) answers []. *)
Lemma ce_all_nil {A B E : Type} (f : A -> list B + E) (l : list A) :
  (forall a bs, In a l -> f a = inl bs -> bs = []) ->
  forall ss, Spec.eval_coeval_pres.ce_all f l = inl ss -> ss = [].
Proof.
  induction l as [|a l IH]; intros Hf ss H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct (f a) as [bs|e] eqn:Fa; [|discriminate H].
    destruct (Spec.eval_coeval_pres.ce_all f l) as [cs|e] eqn:Fl; [|discriminate H].
    injection H as <-.
    rewrite (Hf a bs (or_introl eq_refl) Fa).
    rewrite (IH (fun a' bs' Hin => Hf a' bs' (or_intror Hin)) cs eq_refl).
    reflexivity.
Qed.

Section CoevalId.

  Variables TE IM OK OV NM RT OX : Type.
  Variables V Ty Sym En Fk Att Gen Sk Obj : Type.
  Variable TE_eq_dec : forall x y : TE, {x = y} + {x <> y}.
  Variable IM_eq_dec : forall x y : IM, {x = y} + {x <> y}.
  Variable OK_eq_dec : forall x y : OK, {x = y} + {x <> y}.
  Variable OV_eq_dec : forall x y : OV, {x = y} + {x <> y}.
  Variable NM_eq_dec : forall x y : NM, {x = y} + {x <> y}.
  Variable RT_eq_dec : forall x y : RT, {x = y} + {x <> y}.
  Variable OX_eq_dec : forall x y : OX, {x = y} + {x <> y}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* The labelled nulls of co-eval of the identity query are J's
     type-algebra generators, tagged inr, and nothing else: the identity
     query's blocks have no type-sorted FROM variable. *)
  Lemma coeval_id_sks o d fuel order reduction require fast XJ XQ
      (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att Obj) (v : V) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ S JT JA
      (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    inst_sks (Spec.eval_coeval.cv_out_pres out)
    = map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En Sk Att, snd p))
          (talg_sks JA).
  Proof.
    intro H. apply cv_ok_pres in H.
    unfold Spec.eval_coeval_pres.coeval_pres in H.
    repeat (match type of H with context [match ?x with _ => _ end] =>
              destruct x eqn:?; try discriminate H end).
    injection H as <-. cbn [inst_sks].
    match goal with
    | Hx : Spec.eval_coeval_pres.ce_per_row _ _ _ _ _ _ _ _ _ _ _ _ _ _
             (Spec.eval_coeval_pres.ce_row_sks _ _ _ _ _ _ _ _ _ _ _ _ _) = inl ?l
      |- _ => rename Hx into Hs; rename l into ss
    end.
    unfold Spec.eval_coeval_pres.ce_per_row in Hs.
    assert (ss = []) as ->.
    { revert ss Hs. apply ce_all_nil. intros t bs _.
      apply ce_all_nil. intros j cs _.
      unfold Spec.eval_coeval_pres.ce_row_sks, Spec.eval_coeval_pres.ce_block.
      destruct (in_dec En_eq_dec t (Spec.base_schema.sch_ens S)) as [Hin|Hnin].
      - rewrite (proj1 (Proofs.eval_query_id.query_id_block_of_proof
                          V Ty En Sym Fk Att Obj En_eq_dec v S t) Hin).
        cbn. intro Hc. injection Hc as <-. reflexivity.
      - rewrite (proj2 (Proofs.eval_query_id.query_id_block_of_proof
                          V Ty En Sym Fk Att Obj En_eq_dec v S t) Hnin).
        intro Hc. discriminate Hc. }
    rewrite app_nil_r. reflexivity.
  Qed.

  (* The first two conjuncts of coeval_id_iso. *)
  Lemma coeval_id_nulls o d fuel order reduction require fast XJ XQ
      (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
      (JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (JA : talg V Ty Sym Sk Att Obj) (v : V) out :
    Spec.eval_coeval.coeval_tables TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
      NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
      Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec o d fuel order reduction require fast XJ XQ S JT JA
      (Spec.eval_query_id.query_id v S)
    = Spec.eval_coeval.cv_ok out ->
    (forall y ty,
       In (y, ty) (talg_sks JA)
       <-> In (inr y, ty) (inst_sks (Spec.eval_coeval.cv_out_pres out)))
    /\ (forall k ty, In (k, ty) (inst_sks (Spec.eval_coeval.cv_out_pres out)) ->
          exists y, k = inr y).
  Proof.
    intro H. rewrite (coeval_id_sks _ _ _ _ _ _ _ _ _ S JT JA v out H).
    split.
    - intros y ty. rewrite in_map_iff. split.
      + intro Hin. exists (y, ty). split; [reflexivity|exact Hin].
      + intros [[y' ty'] [Heq Hin]]. cbn in Heq. injection Heq as -> ->. exact Hin.
    - intros k ty Hin. apply in_map_iff in Hin.
      destruct Hin as [[y ty'] [Heq _]]. cbn in Heq. injection Heq as <- _.
      exists y. reflexivity.
  Qed.

End CoevalId.
