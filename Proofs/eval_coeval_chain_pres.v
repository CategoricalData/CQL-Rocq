(* Helpers for eval-coeval-chain, layer (b) of the plan:
   what the presentation built by coeval_pres holds. Generic in all the
   types, so it serves Pc (composite side), P1 (chained side) and the
   middle presentation P2 = cv_out_pres o2 alike. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_schema Spec.base_instance
  Spec.base_transform Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_coeval_pres.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* ce_all.                                                             *)
(* ------------------------------------------------------------------ *)

Lemma cep_all_ok {A B E : Type} (f : A -> list B + E) (l : list A) (r : list B) :
  ce_all f l = inl r ->
  forall a, In a l -> exists bs, f a = inl bs /\ (forall b, In b bs -> In b r).
Proof.
  revert r; induction l as [|a0 l IH]; simpl; intros r H a Ha; [destruct Ha|].
  destruct (f a0) as [bs|e] eqn:Ef; [|discriminate].
  destruct (ce_all f l) as [cs|e] eqn:El; [|discriminate].
  inversion H; subst r.
  destruct Ha as [<-|Ha].
  - exists bs. split; [exact Ef|]. intros b Hb. apply in_or_app. left; exact Hb.
  - destruct (IH cs eq_refl a Ha) as [bs' [Hf Hin]].
    exists bs'. split; [exact Hf|]. intros b Hb. apply in_or_app. right; auto.
Qed.

Lemma cep_all_in {A B E : Type} (f : A -> list B + E) (l : list A) (r : list B) :
  ce_all f l = inl r ->
  forall b, In b r -> exists a bs, In a l /\ f a = inl bs /\ In b bs.
Proof.
  revert r; induction l as [|a0 l IH]; simpl; intros r H b Hb.
  - inversion H; subst; destruct Hb.
  - destruct (f a0) as [bs|e] eqn:Ef; [|discriminate].
    destruct (ce_all f l) as [cs|e] eqn:El; [|discriminate].
    inversion H; subst r.
    apply in_app_or in Hb. destruct Hb as [Hb|Hb].
    + exists a0, bs. auto.
    + destruct (IH cs eq_refl b Hb) as [a [bs' [H1 [H2 H3]]]].
      exists a, bs'. auto.
Qed.

(* ------------------------------------------------------------------ *)
(* ce_per_row.                                                         *)
(* ------------------------------------------------------------------ *)

Section PerRow.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.

  Lemma cep_per_row_in {B E : Type} (JS : schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (f : En2 -> nat -> list B + E) (r : list B) :
    ce_all (fun t => ce_all (fun j => f t j) (sat_en En2_eq_dec JT t))
      (sch_ens JS) = inl r ->
    forall b, In b r ->
      exists t j bs, In t (sch_ens JS) /\ In j (sat_en En2_eq_dec JT t) /\
        f t j = inl bs /\ In b bs.
  Proof.
    intros H b Hb.
    destruct (cep_all_in _ _ _ H b Hb) as [t [bs1 [Ht [Hf1 Hb1]]]].
    destruct (cep_all_in _ _ _ Hf1 b Hb1) as [j [bs [Hj [Hf Hb2]]]].
    exists t, j, bs. auto.
  Qed.

  Lemma cep_per_row_ok {B E : Type} (JS : schema V Ty En2 Sym Fk2 Att2 Obj)
      (JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (f : En2 -> nat -> list B + E) (r : list B) :
    ce_all (fun t => ce_all (fun j => f t j) (sat_en En2_eq_dec JT t))
      (sch_ens JS) = inl r ->
    forall t j, In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
      exists bs, f t j = inl bs /\ (forall b, In b bs -> In b r).
  Proof.
    intros H t j Ht Hj.
    destruct (cep_all_ok _ _ _ H t Ht) as [bs1 [Hf1 Hin1]].
    destruct (cep_all_ok _ _ _ Hf1 j Hj) as [bs [Hf Hin]].
    exists bs. split; [exact Hf|]. auto.
  Qed.
End PerRow.

(* ------------------------------------------------------------------ *)
(* coeval_pres, part by part.                                          *)
(* ------------------------------------------------------------------ *)

Section CoevalPres.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation CP := (coeval_pres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec).

  Variable JS : schema V Ty En2 Sym Fk2 Att2 Obj.
  Variable JT : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable JA : talg V Ty Sym Sk Att2 Obj.
  Variable Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable P : inst_pres V Ty En1 Sym Fk1 Att1 (ce_gen V En2)
                 (ce_sk V En2 Sk Att2) Obj.
  Variable HP : CP JS JT JA Q = ce_ok P.

  Lemma cep_sch : inst_sch P = q_src Q.
  Proof.
    revert HP. unfold coeval_pres.
    destruct (ce_per_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [gs|e]; [|discriminate].
    destruct (ce_per_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [ss|e]; [|discriminate].
    destruct (ce_per_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [es|e]; [|discriminate].
    intro H; inversion H; reflexivity.
  Qed.

  (* Every generator of P is a copy (v, j, t) of an entity-sorted FROM
     variable v: en of the block of t, at a row j of J at t. *)
  Lemma cep_gens_in (g : ce_gen V En2) (en : En1) :
    In (g, en) (inst_gens P) ->
    exists v j t b, g = (v, j, t) /\ In t (sch_ens JS) /\
      In j (sat_en En2_eq_dec JT t) /\
      q_block_of En2_eq_dec Q t = Some b /\
      In (v, en) (qb_gens_of (qb_from b)).
  Proof.
    revert HP. unfold coeval_pres, ce_per_row.
    destruct (ce_all (fun t => ce_all (fun j => ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [gs|e] eqn:Eg; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [ss|e]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [es|e]; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    intro Hin.
    destruct (cep_per_row_in _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ gs Eg _ Hin)
      as [t [j [bs [Ht [Hj [Hf Hb]]]]]].
    unfold ce_row_gens, ce_block in Hf.
    destruct (q_block_of En2_eq_dec Q t) as [b|] eqn:Eb; [|discriminate].
    inversion Hf; subst bs; clear Hf.
    apply in_map_iff in Hb. destruct Hb as [[v en'] [He Hv]]. simpl in He.
    inversion He; subst.
    exists v, j, t, b. auto.
  Qed.

  (* Conversely, every such copy is a generator of P. *)
  Lemma cep_gens_of (v : V) (j : nat) (t : En2) (b : q_block V Ty En1 Sym Fk1 Att1 Obj)
      (en : En1) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    q_block_of En2_eq_dec Q t = Some b ->
    In (v, en) (qb_gens_of (qb_from b)) ->
    In (((v, j, t) : ce_gen V En2), en) (inst_gens P).
  Proof.
    intros Ht Hj Hb Hv.
    revert HP. unfold coeval_pres, ce_per_row.
    destruct (ce_all (fun t => ce_all (fun j => ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [gs|e] eqn:Eg; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [ss|e]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [es|e]; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    destruct (cep_per_row_ok _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ gs Eg t j Ht Hj)
      as [bs [Hf Hin]].
    apply Hin.
    unfold ce_row_gens, ce_block in Hf. rewrite Hb in Hf. inversion Hf; subst bs.
    apply in_map_iff. exists (v, en). auto.
  Qed.

  (* Every equation of P is one of J's type-algebra equations, or one of
     the equations of a row j of J at an entity t. *)
  Lemma cep_eqs_in (e : inst_eq V Ty Sym Fk1 Att1 (ce_gen V En2) (ce_sk V En2 Sk Att2) Obj) :
    In e (inst_eqs P) ->
    In e (ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk Obj V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec
            Obj_eq_dec JA) \/
    exists t j es, In t (sch_ens JS) /\ In j (sat_en En2_eq_dec JT t) /\
      ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j = inl es /\ In e es.
  Proof.
    revert HP. unfold coeval_pres, ce_per_row.
    destruct (ce_all (fun t => ce_all (fun j => ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [gs|er]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [ss|er]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [es|er] eqn:Ee; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [left; exact Hin|].
    right.
    destruct (cep_per_row_in _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ es Ee _ Hin)
      as [t [j [bs [Ht [Hj [Hf Hb]]]]]].
    exists t, j, bs. auto.
  Qed.

  (* Conversely, the equations of every row are equations of P. *)
  Lemma cep_eqs_of (t : En2) (j : nat) :
    In t (sch_ens JS) -> In j (sat_en En2_eq_dec JT t) ->
    exists es,
      ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
        Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j = inl es /\
      (forall e, In e es -> In e (inst_eqs P)).
  Proof.
    intros Ht Hj.
    revert HP. unfold coeval_pres, ce_per_row.
    destruct (ce_all (fun t => ce_all (fun j => ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [gs|er]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [ss|er]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [es|er] eqn:Ee; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    destruct (cep_per_row_ok _ _ _ _ _ _ _ _ _ En2_eq_dec JS JT _ es Ee t j Ht Hj)
      as [bs [Hf Hin]].
    exists bs. split; [exact Hf|]. intros e He. apply in_or_app. right. auto.
  Qed.

  Lemma cep_eqs_talg (e : inst_eq V Ty Sym Fk1 Att1 (ce_gen V En2) (ce_sk V En2 Sk Att2) Obj) :
    In e (ce_talg_eqs V Ty Sym Fk1 Att1 En2 Att2 Sk Obj V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Att2_eq_dec Sk_eq_dec
            Obj_eq_dec JA) -> In e (inst_eqs P).
  Proof.
    revert HP. unfold coeval_pres, ce_per_row.
    destruct (ce_all (fun t => ce_all (fun j => ce_row_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [gs|er]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_sks V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Sk Obj En2_eq_dec Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [ss|er]; [|discriminate].
    destruct (ce_all (fun t => ce_all (fun j => ce_row_eqs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec JS JT JA Q t j) (sat_en En2_eq_dec JT t)) (sch_ens JS)) as [es|er]; [|discriminate].
    intro H; inversion H; subst P; clear H; simpl.
    intro He. apply in_or_app. left. exact He.
  Qed.
End CoevalPres.
