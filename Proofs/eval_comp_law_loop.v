(* Helper file for piece eval-comp-law.
   The rows eval_inst makes for one block, read off a finished run,
   with no assumption on the decider.

   loop_char: when ev_loop finishes over an entity-sorted plan, a row is
   in its result exactly when it is a starting tuple extended, variable
   by variable, by rows of I at the variable's entity, each partial row
   passing the WHERE check at its stage (`passes`).

   Nothing here is assumed: no Axiom, no Admitted. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

(* A finished bind: both steps finished. *)
Lemma ecl_bind_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (m : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  E.ev_bind m f = E.ev_ok b -> exists a, m = E.ev_ok a /\ f a = E.ev_ok b.
Proof.
  destruct m as [a|w]; cbn [E.ev_bind]; intro H.
  - exists a. split; [reflexivity | exact H].
  - discriminate H.
Qed.

(* A finished ev_map: each output came from an input... *)
Lemma ecl_map_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  forall bs, E.ev_map f l = E.ev_ok bs ->
  forall b, In b bs -> exists a, In a l /\ f a = E.ev_ok b.
Proof.
  induction l as [|a l IH]; intros bs H b Hb.
  - cbn in H. injection H as <-. contradiction.
  - cbn [E.ev_map] in H.
    destruct (f a) as [b0|w] eqn:Efa; [|discriminate H].
    destruct (E.ev_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    destruct Hb as [<-|Hb].
    + exists a. split; [left; reflexivity | exact Efa].
    + destruct (IH bs' eq_refl b Hb) as [a0 [Ha0 Hf]].
      exists a0. split; [right; exact Ha0 | exact Hf].
Qed.

(*... and each input was run, its output kept. *)
Lemma ecl_map_all {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  forall bs, E.ev_map f l = E.ev_ok bs ->
  forall a, In a l -> exists b, f a = E.ev_ok b /\ In b bs.
Proof.
  induction l as [|a0 l IH]; intros bs H a Ha.
  - contradiction.
  - cbn [E.ev_map] in H.
    destruct (f a0) as [b0|w] eqn:Efa; [|discriminate H].
    destruct (E.ev_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    destruct Ha as [<-|Ha].
    + exists b0. split; [exact Efa | left; reflexivity].
    + destruct (IH bs' eq_refl a Ha) as [b [Hb Hin]].
      exists b. split; [exact Hb | right; exact Hin].
Qed.

(* ev_map is pointwise: the i-th output is f of the i-th input. *)
Lemma ecl_map_forall2 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  forall bs, E.ev_map f l = E.ev_ok bs ->
  Forall2 (fun a b => f a = E.ev_ok b) l bs.
Proof.
  induction l as [|a0 l IH]; intros bs H.
  - cbn in H. injection H as <-. constructor.
  - cbn [E.ev_map] in H.
    destruct (f a0) as [b0|w] eqn:Efa; [|discriminate H].
    destruct (E.ev_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-. constructor; [exact Efa | exact (IH bs' eq_refl)].
Qed.

Section Loop.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context (V_eq_dec  : forall x y : V,   {x = y} + {x <> y})
          (En1_eq_dec : forall x y : En1, {x = y} + {x <> y}).
  Context (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (q : question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (b : q_block V Ty En1 Sym Fk1 Att1 Obj).

  Local Abbreviation row := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).

  Definition ecl_where (r : row) (done : list V) :=
    E.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T q r done
      (qb_where b).

  (* The partial row t with the cell (v, inl x) put in front. *)
  Definition ecl_push (t : row) (v : V) (x : nat) : row :=
    mk_eval_row (er_en t) ((v, inl x) :: er_cells t).

  (* t extended along the variables vs by the rows xs, in order. *)
  Fixpoint ecl_ext (t : row) (vs : list V) (xs : list nat) : row :=
    match vs, xs with
    | v :: vs', x :: xs' => ecl_ext (ecl_push t v x) vs' xs'
    | _, _ => t
    end.

  (* The rows xs fit the plan (one per variable, each a row of I at the
     variable's entity), and each partial row passes the WHERE check at
     its stage. *)
  Fixpoint ecl_passes (t : row) (plan : list (V * En1)) (xs : list nat)
      (done : list V) : Prop :=
    match plan, xs with
    | [], [] => True
    | (v, en) :: plan', x :: xs' =>
        In x (sat_en En1_eq_dec T en)
        /\ ecl_where (ecl_push t v x) (v :: done) = E.ev_ok true
        /\ ecl_passes (ecl_push t v x) plan' xs' (v :: done)
    | _, _ => False
    end.

  Definition ecl_ent_plan (plan : list (V * En1)) : list (V * (En1 + Ty)) :=
    map (fun p => (fst p, @inl En1 Ty (snd p))) plan.

  Lemma extend_char (done : list V) (v : V) (en : En1) (tuples ts : list row) :
    E.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (v :: done) v en tuples = E.ev_ok ts ->
    forall r, In r ts <->
      exists t x, In t tuples /\ In x (sat_en En1_eq_dec T en)
                  /\ ecl_where (ecl_push t v x) (v :: done) = E.ev_ok true
                  /\ r = ecl_push t v x.
  Proof.
    intros H r. unfold E.ev_extend in H.
    apply ecl_bind_inv in H as [ls [Hls H]]. cbn beta in H. injection H as <-.
    split.
    - intro Hr. apply in_concat in Hr as [l [Hl Hrl]].
      destruct (ecl_map_in _ _ _ Hls l Hl) as [tuple [Htup Hf]]. cbn beta in Hf.
      apply ecl_bind_inv in Hf as [ls2 [Hls2 Hf]]. cbn beta in Hf.
      injection Hf as <-.
      apply in_concat in Hrl as [l2 [Hl2 Hrl2]].
      destruct (ecl_map_in _ _ _ Hls2 l2 Hl2) as [x [Hx Hf2]]. cbn beta in Hf2.
      apply ecl_bind_inv in Hf2 as [keep [Hw Hf2]]. cbn beta in Hf2.
      destruct keep; injection Hf2 as <-; [|contradiction].
      destruct Hrl2 as [<-|[]].
      exists tuple, x. repeat split; [exact Htup | exact Hx | exact Hw].
    - intros (t & x & Ht & Hx & Hw & ->).
      destruct (ecl_map_all _ _ _ Hls t Ht) as [l [Hf Hl]]. cbn beta in Hf.
      apply ecl_bind_inv in Hf as [ls2 [Hls2 Hf]]. cbn beta in Hf.
      injection Hf as <-.
      apply in_concat. eexists. split; [exact Hl|].
      destruct (ecl_map_all _ _ _ Hls2 x Hx) as [l2 [Hf2 Hl2]]. cbn beta in Hf2.
      unfold ecl_where, ecl_push in Hw. rewrite Hw in Hf2. cbn in Hf2.
      injection Hf2 as <-.
      apply in_concat. exists [ecl_push t v x]. split; [exact Hl2 | left; reflexivity].
  Qed.

  Lemma loop_char :
    forall (plan : list (V * En1)) (done : list V) (tuples rows : list row),
    E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
      T q b (ecl_ent_plan plan) done tuples = E.ev_ok rows ->
    forall r, In r rows <->
      exists t xs, In t tuples /\ ecl_passes t plan xs done
                   /\ r = ecl_ext t (map fst plan) xs.
  Proof.
    induction plan as [|[v en] plan IH]; intros done tuples rows H r.
    - cbn in H. injection H as <-. split.
      + intro Hr. exists r, []. repeat split; [exact Hr].
      + intros (t & xs & Ht & Hp & ->). destruct xs; [exact Ht | contradiction].
    - cbn [ecl_ent_plan map E.ev_loop fst snd] in H.
      apply ecl_bind_inv in H as [ts [Hts H]]. cbn beta in H.
      rewrite (IH _ _ _ H r). split.
      + intros (t' & xs & Ht' & Hp & ->).
        apply (extend_char _ _ _ _ _ Hts t') in Ht'
          as (t & x & Ht & Hx & Hw & ->).
        exists t, (x :: xs). cbn. repeat split; assumption.
      + intros (t & xs & Ht & Hp & ->).
        destruct xs as [|x xs]; [contradiction|].
        destruct Hp as (Hx & Hw & Hp).
        exists (ecl_push t v x), xs. split; [|split; [exact Hp|reflexivity]].
        apply (extend_char _ _ _ _ _ Hts). exists t, x. repeat split; assumption.
  Qed.

End Loop.
