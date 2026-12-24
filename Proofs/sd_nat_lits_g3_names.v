(* sd-natural, proof of Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_names
   (the "names" step of the G3L split).  Translation along a mapping keeps
   "every generator and labelled null of the term is declared" (tm_names_in),
   provided every generator of the source is declared in the target.
   Mirror: the case walk of Proofs/map_trans_respects_core.v, here on the
   names predicate only.  Helpers first, then the proof.  No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_translate Spec.base_transform_id_comp.
From CqlCoq Require Import Proofs.sd_nat_lits_g3_iface.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Generic list facts.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma sdnlg_fa_iff {A : Type} (P : A -> Prop) (l : list A) :
  fold_right and True (map P l) <-> Forall P l.
Proof.
  induction l as [|x l IH]; simpl.
  - split; [intros _; constructor | intros _; exact I].
  - split.
    + intros [H1 H2]. constructor; [exact H1 | apply IH; exact H2].
    + intros H. inversion H as [|y l' Hx Hl]; subst.
      split; [exact Hx | apply IH; exact Hl].
Qed.

Lemma sdnlg_forall_cond {A : Type} (Q R : A -> Prop) (l : list A) :
  Forall (fun t => Q t -> R t) l -> Forall Q l -> Forall R l.
Proof.
  intros H1. induction H1 as [|x l Hx Hl IH]; intros H2.
  - constructor.
  - inversion H2 as [|y l' Hq Hq']; subst.
    constructor; [apply Hx; exact Hq | apply IH; exact Hq'].
Qed.

(* ------------------------------------------------------------------ *)
(* Induction on terms (the argument list of t_sym is nested).          *)
(* ------------------------------------------------------------------ *)

Fixpoint sdnlg_term_ind {V Ty Sym Fk Att Gen Sk Obj : Type}
  (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop)
  (Hvar : forall x, P (t_var x))
  (Hsym : forall f args, Forall P args -> P (t_sym f args))
  (Hatt : forall a arg, P arg -> P (t_att a arg))
  (Hfk : forall k arg, P arg -> P (t_fk k arg))
  (Hgen : forall g, P (t_gen g))
  (Hsk : forall s, P (t_sk s))
  (Hobj : forall o ty, P (t_obj o ty))
  (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : P t :=
  match t as t0 return P t0 with
  | t_var x => Hvar x
  | t_sym f args =>
      Hsym f args
        ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) {struct l} : Forall P l :=
            match l as l0 return Forall P l0 with
            | [] => Forall_nil P
            | x :: r => Forall_cons x
                          (sdnlg_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj x)
                          (go r)
            end) args)
  | t_att a arg => Hatt a arg (sdnlg_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj arg)
  | t_fk k arg => Hfk k arg (sdnlg_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj arg)
  | t_gen g => Hgen g
  | t_sk s => Hsk s
  | t_obj o ty => Hobj o ty
  end.

(* ------------------------------------------------------------------ *)
(* Simplification of tm_names_in.                                      *)
(* ------------------------------------------------------------------ *)

Section Names.
  Context {V Ty Sym Fk Att Gen Sk Obj En : Type}.

  Lemma sdnlg_nm_sym (gs : list (Gen * En)) (ss : list (Sk * Ty)) f
      (args : list (term V Ty Sym Fk Att Gen Sk Obj)) :
    Spec.base_transform_id_comp.tm_names_in gs ss (t_sym f args)
    <-> Forall (Spec.base_transform_id_comp.tm_names_in gs ss) args.
  Proof.
    change (fold_right and True (map (Spec.base_transform_id_comp.tm_names_in gs ss) args)
            <-> Forall (Spec.base_transform_id_comp.tm_names_in gs ss) args).
    apply sdnlg_fa_iff.
  Qed.

  Lemma sdnlg_nm_att (gs : list (Gen * En)) (ss : list (Sk * Ty)) a
      (arg : term V Ty Sym Fk Att Gen Sk Obj) :
    Spec.base_transform_id_comp.tm_names_in gs ss (t_att a arg)
    <-> Spec.base_transform_id_comp.tm_names_in gs ss arg.
  Proof. split; intros H; exact H. Qed.

  Lemma sdnlg_nm_fk (gs : list (Gen * En)) (ss : list (Sk * Ty)) k
      (arg : term V Ty Sym Fk Att Gen Sk Obj) :
    Spec.base_transform_id_comp.tm_names_in gs ss (t_fk k arg)
    <-> Spec.base_transform_id_comp.tm_names_in gs ss arg.
  Proof. split; intros H; exact H. Qed.

  (* A schema term has no generators and no labelled nulls, so its
     names are fine in any declared lists. *)
  Lemma sdnlg_lift_names (gs : list (Gen * En)) (ss : list (Sk * Ty))
      (t : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
    Spec.base_transform_id_comp.tm_names_in gs ss
      (sch_term_lift t : term V Ty Sym Fk Att Gen Sk Obj).
  Proof.
    revert t. refine (sdnlg_term_ind
      (fun t => Spec.base_transform_id_comp.tm_names_in gs ss
                  (sch_term_lift t : term V Ty Sym Fk Att Gen Sk Obj))
      _ _ _ _ _ _ _).
    - intros x. exact I.
    - intros f args IH. cbn [sch_term_lift].
      rewrite sdnlg_nm_sym. rewrite Forall_map. exact IH.
    - intros a arg IH. cbn [sch_term_lift].
      rewrite sdnlg_nm_att. exact IH.
    - intros k arg IH. cbn [sch_term_lift].
      rewrite sdnlg_nm_fk. exact IH.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty. exact I.
  Qed.

  (* Substitution of a single variable keeps the names, given the names
     of the replacement and of the term. *)
  Lemma sdnlg_subst_names
      (Vd : forall x y : V, {x = y} + {x <> y})
      (gs : list (Gen * En)) (ss : list (Sk * Ty)) (x : V)
      (r : term V Ty Sym Fk Att Gen Sk Obj) :
    Spec.base_transform_id_comp.tm_names_in gs ss r ->
    forall t : term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_transform_id_comp.tm_names_in gs ss t ->
      Spec.base_transform_id_comp.tm_names_in gs ss (term_subst1 Vd x r t).
  Proof.
    intros Hr. refine (sdnlg_term_ind
      (fun t => Spec.base_transform_id_comp.tm_names_in gs ss t ->
                Spec.base_transform_id_comp.tm_names_in gs ss (term_subst1 Vd x r t))
      _ _ _ _ _ _ _).
    - intros y _. cbn [term_subst1].
      destruct (Vd x y); [exact Hr | exact I].
    - intros f args IH H. cbn [term_subst1].
      rewrite sdnlg_nm_sym in H. rewrite sdnlg_nm_sym. rewrite Forall_map.
      exact (sdnlg_forall_cond
               (Spec.base_transform_id_comp.tm_names_in gs ss)
               (fun t => Spec.base_transform_id_comp.tm_names_in gs ss (term_subst1 Vd x r t))
               args IH H).
    - intros a arg IH H. cbn [term_subst1].
      rewrite sdnlg_nm_att in H. rewrite sdnlg_nm_att. exact (IH H).
    - intros k arg IH H. cbn [term_subst1].
      rewrite sdnlg_nm_fk in H. rewrite sdnlg_nm_fk. exact (IH H).
    - intros g H. cbn [term_subst1]. exact H.
    - intros s H. cbn [term_subst1]. exact H.
    - intros o ty _. exact I.
  Qed.

  (* Applying a path of foreign keys keeps the names. *)
  Lemma sdnlg_path_names (gs : list (Gen * En)) (ss : list (Sk * Ty))
      (path : list Fk) :
    forall r : term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_transform_id_comp.tm_names_in gs ss r ->
      Spec.base_transform_id_comp.tm_names_in gs ss
        (fold_left (fun r k => t_fk k r) path r).
  Proof.
    induction path as [|k p IH]; intros r H.
    - exact H.
    - cbn [fold_left]. apply IH. rewrite sdnlg_nm_fk. exact H.
  Qed.

End Names.

(* ------------------------------------------------------------------ *)
(* The translation of an argument list: the t_sym case of              *)
(* base_translate.v's map_trans_term, copied verbatim as a fixpoint    *)
(* applied to a list variable (so the terms match by conversion).      *)
(* Every element of a successfully translated list has its names.      *)
(* ------------------------------------------------------------------ *)

Lemma sdnlg_inl_names {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (gs : list (Gen * En1)) (gs' : list (Gen * En2)) (ss : list (Sk * Ty)) :
  forall (args : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    Forall (fun x => Spec.base_transform_id_comp.tm_names_in gs ss x ->
        forall u, map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x = tr_ok u ->
                  Spec.base_transform_id_comp.tm_names_in gs' ss u) args ->
    Forall (Spec.base_transform_id_comp.tm_names_in gs ss) args ->
    forall rs,
    (fix trans_args (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
         {struct l} : sum (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) (trans_error Fk1 Att1) :=
       match l with
       | [] => inl []
       | x :: l' =>
           match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x with
           | tr_err e => inr e
           | tr_ok r =>
               match trans_args l' with
               | inr e => inr e
               | inl rs => inl (r :: rs)
               end
           end
       end) args = inl rs ->
    Forall (Spec.base_transform_id_comp.tm_names_in gs' ss) rs.
Proof.
  intros args. induction args as [|x l IHl]; intros IH Hs rs H.
  - simpl in H. injection H as <-. constructor.
  - simpl in H.
    destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x) as [r|e] eqn:Ex;
      [|discriminate H].
    match type of H with
    | context [match ?X with inl _ => _ | inr _ => _ end] =>
        destruct X as [rs'|e'] eqn:El
    end.
    + simpl in H. injection H as <-.
      constructor.
      * exact (Forall_inv IH (Forall_inv Hs) r Ex).
      * exact (IHl (Forall_inv_tail IH) (Forall_inv_tail Hs) rs' eq_refl).
    + simpl in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* The step.                                                           *)
(* ------------------------------------------------------------------ *)

Lemma sdnlg_main
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (gs : list (Gen * En1)) (gs' : list (Gen * En2)) (ss : list (Sk * Ty)) :
  (forall g, has_key gs g -> has_key gs' g) ->
  forall v : term V Ty Sym Fk1 Att1 Gen Sk Obj,
    Spec.base_transform_id_comp.tm_names_in gs ss v ->
    forall u : term V Ty Sym Fk2 Att2 Gen Sk Obj,
      map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u ->
      Spec.base_transform_id_comp.tm_names_in gs' ss u.
Proof.
  intros Hgs v. revert v. refine (sdnlg_term_ind
    (fun v => Spec.base_transform_id_comp.tm_names_in gs ss v ->
      forall u : term V Ty Sym Fk2 Att2 Gen Sk Obj,
        map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = tr_ok u ->
        Spec.base_transform_id_comp.tm_names_in gs' ss u)
    _ _ _ _ _ _ _).
  - (* variable *)
    intros x _ u H. cbn [map_trans_term] in H. injection H as <-. exact I.
  - (* symbol *)
    intros f args IH Hs u H.
    rewrite sdnlg_nm_sym in Hs.
    cbn [map_trans_term] in H.
    match type of H with
    | context [match ?X with inl _ => _ | inr _ => _ end] =>
        destruct X as [rs|e] eqn:El
    end.
    + simpl in H. injection H as <-. rewrite sdnlg_nm_sym.
      exact (sdnlg_inl_names V_eq_dec Fk1_eq_dec Att1_eq_dec M gs gs' ss
               args IH Hs rs El).
    + simpl in H. discriminate H.
  - (* attribute *)
    intros a arg IH Ha u H. rewrite sdnlg_nm_att in Ha.
    cbn [map_trans_term] in H.
    destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [r|e] eqn:Er;
      [|discriminate H].
    destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:Ei; [|discriminate H].
    injection H as <-.
    exact (sdnlg_subst_names V_eq_dec gs' ss (ai_var img) r
             (IH Ha r eq_refl) (sch_term_lift (ai_term img))
             (sdnlg_lift_names gs' ss (ai_term img))).
  - (* foreign key *)
    intros k arg IH Ha u H. rewrite sdnlg_nm_fk in Ha.
    cbn [map_trans_term] in H.
    destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M arg) as [r|e] eqn:Er;
      [|discriminate H].
    destruct (map_fk_img Fk1_eq_dec M k) as [[pk path]|] eqn:Ei; [|discriminate H].
    injection H as <-.
    unfold apply_path.
    apply sdnlg_path_names.
    exact (IH Ha r eq_refl).
  - (* generator *)
    intros g Hg u H. cbn [map_trans_term] in H. injection H as <-.
    exact (Hgs g Hg).
  - (* labelled null *)
    intros s Hs u H. cbn [map_trans_term] in H. injection H as <-.
    exact Hs.
  - (* external value *)
    intros o ty _ u H. cbn [map_trans_term] in H. injection H as <-. exact I.
Qed.

(* ------------------------------------------------------------------ *)
(* The target of the step, as stated in the Proofs.sd_nat_lits_g3_iface.   *)
(* ------------------------------------------------------------------ *)

Lemma sdnl_g3_step_names_proof : Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_names.
Proof.
  unfold Proofs.sd_nat_lits_g3_iface.sdnl_g3_step_names.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Fk1_eq_dec Att1_eq_dec
    M gs gs' ss v u Hgs Hv Htr.
  exact (sdnlg_main V_eq_dec Fk1_eq_dec Att1_eq_dec M gs gs' ss Hgs v Hv u Htr).
Qed.

Print Assumptions sdnl_g3_step_names_proof.
