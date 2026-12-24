(* Proofs for piece eval-types. Statements: Spec/eval_types.v.
   Proved here: eval_types_talg_proof, eval_types_nulls_proof, eval_types_values_proof.
   (3) values: the return term has the frozen sort ty (et_returns_typed, term_type_correct);
   trans1x then intoY keeps that sort (sort_of_value): typeside symbols and external values
   as they are, an attribute becomes the generator x.a, whose type is a's type by
   Proofs.talg_gens_exact (the converse of talg_of_att_gens); a block has no type-sorted
   FROM variable, so no labelled null appears in a return term.
   Plan. (1) talg: a finished eval_inst is mk_eval_out... A, so evo_talg is A.
   (2) nulls: every attribute value of a finished run is an eval_att result;
   eval_att is trans1x then intoY; intoY makes nulls only via talg_sk_value and
   talg_att_value, which return generators that are in talg_sks A. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_talg Spec.base_saturate
  Spec.rel_query Spec.eval_inst Spec.eval_query_check Spec.eval_types
  Proofs.base_talg Proofs.base_term Proofs.base_term_type
  Proofs.talg_gens_exact.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* Running a bind: a finished bind means both steps finished. *)
Lemma ev_bind_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (m : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (b : B) :
  E.ev_bind m f = E.ev_ok b -> exists a, m = E.ev_ok a /\ f a = E.ev_ok b.
Proof.
  destruct m as [a|w]; cbn [E.ev_bind]; intro H.
  - exists a. split; [reflexivity | exact H].
  - discriminate H.
Qed.

(* An element of the result of ev_map came from an element of the input. *)
Lemma ev_map_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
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

(* ------------------------------------------------------------------ *)
(* Inverting has_sort in the empty contexts.                           *)
(* ------------------------------------------------------------------ *)

Lemma ev_maps_nil {K X : Type} (k : K) (v : X) : maps_to [] k v -> False.
Proof. intros (l1 & l2 & E & _). destruct l1; discriminate E. Qed.

Section Inv.
Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
  (obj_test : Cls -> Obj -> obj_verdict)
  (D : term_decls Ty En Sym Fk Att Gen Sk Cls).

Lemma inv_var (x : V) (s : sort Ty En) :
  has_sort obj_test D [] [] (@t_var V Ty Sym Fk Att Gen Sk Obj x) s -> False.
Proof.
  intro H. inversion H; subst;
  match goal with Hm : maps_to [] _ _ |- _ => exact (ev_maps_nil _ _ Hm) end.
Qed.

Lemma inv_sym (f : Sym) (args : list (term V Ty Sym Fk Att Gen Sk Obj)) (s : sort Ty En) :
  has_sort obj_test D [] [] (t_sym f args) s ->
  exists dom cod, s = s_ty cod /\ maps_to (sig_syms (td_sig D)) f (dom, cod) /\
    Forall2 (fun u d => has_sort obj_test D [] [] u (s_ty d)) args dom /\
    sort_declared D (s_ty cod).
Proof.
  intro H. inversion H; subst.
  eexists; eexists; repeat split; first [reflexivity | eassumption].
Qed.

Lemma inv_att (a : Att) (arg : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En) :
  has_sort obj_test D [] [] (t_att a arg) s ->
  exists en ty, s = s_ty ty /\ maps_to (td_atts D) a (en, ty) /\
    sort_declared D (s_ty ty).
Proof.
  intro H. inversion H; subst.
  eexists; eexists; repeat split; first [reflexivity | eassumption].
Qed.

Lemma inv_obj (o : Obj) (ty : Ty) (s : sort Ty En) :
  has_sort obj_test D [] [] (@t_obj V Ty Sym Fk Att Gen Sk Obj o ty) s ->
  exists c, s = s_ty ty /\ maps_to (td_java_tys D) ty c /\ obj_test c o = obj_ok /\
    sort_declared D (s_ty ty).
Proof.
  intro H. inversion H; subst.
  eexists; repeat split; first [reflexivity | eassumption].
Qed.

Lemma inv_sk (x : Sk) (s : sort Ty En) :
  has_sort obj_test D [] [] (@t_sk V Ty Sym Fk Att Gen Sk Obj x) s ->
  exists ty, s = s_ty ty /\ maps_to (td_sks D) x ty.
Proof.
  intro H. inversion H; subst.
  eexists; repeat split; first [reflexivity | eassumption].
Qed.

Lemma inv_fk (k : Fk) (arg : term V Ty Sym Fk Att Gen Sk Obj) (ty : Ty) :
  has_sort obj_test D [] [] (t_fk k arg) (s_ty ty) -> False.
Proof. intro H. inversion H. Qed.

Lemma inv_gen (g : Gen) (ty : Ty) :
  has_sort obj_test D [] [] (@t_gen V Ty Sym Fk Att Gen Sk Obj g) (s_ty ty) -> False.
Proof. intro H. inversion H. Qed.

End Inv.

(* ------------------------------------------------------------------ *)
(* The nulls of a value made by intoY.                                 *)
(* ------------------------------------------------------------------ *)

Lemma et_nulls_sym_cons {V Ty Sym Sk Att Obj : Type} (f : Sym)
    (u : talg_term V Ty Sym Sk Att Obj) (us : list (talg_term V Ty Sym Sk Att Obj)) :
  Spec.eval_types.et_nulls (t_sym f (u :: us))
  = Spec.eval_types.et_nulls u ++ Spec.eval_types.et_nulls (t_sym f us).
Proof. reflexivity. Qed.

Lemma et_nulls_sym_in {V Ty Sym Sk Att Obj : Type} (f : Sym)
    (ys : list (talg_term V Ty Sym Sk Att Obj)) (g : talg_gen Sk Att) :
  In g (Spec.eval_types.et_nulls (t_sym f ys)) ->
  exists u, In u ys /\ In g (Spec.eval_types.et_nulls u).
Proof.
  induction ys as [|u us IH]; intro H.
  - cbn in H. contradiction.
  - rewrite et_nulls_sym_cons in H. apply in_app_or in H as [H|H].
    + exists u. split; [left; reflexivity | exact H].
    + destruct (IH H) as [w [Hw Hg]]. exists w. split; [right; exact Hw | exact Hg].
Qed.

Section Nulls.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}).
Context (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (TA : talg V Ty Sym Sk Att1 Obj).

(* Every labelled null of y is a generator of TA. *)
Definition nulls_ok (y : talg_term V Ty Sym Sk Att1 Obj) : Prop :=
  forall g, In g (Spec.eval_types.et_nulls y) ->
            exists ty, In (g, ty) (talg_sks TA).

Definition ev_intoY_t (t : term V Ty Sym Fk1 Att1 Gen Sk Obj)
    : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        (talg_term V Ty Sym Sk Att1 Obj) :=
  E.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T TA t.

Fixpoint ev_intoY_list (ts : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
    : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        (list (talg_term V Ty Sym Sk Att1 Obj)) :=
  match ts with
  | [] => E.ev_ok []
  | u :: us =>
      E.ev_bind (ev_intoY_t u) (fun u' =>
        E.ev_bind (ev_intoY_list us) (fun us' => E.ev_ok (u' :: us')))
  end.

Lemma ev_intoY_sym_eq (f : Sym) (args : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :
  ev_intoY_t (t_sym f args)
  = E.ev_bind (ev_intoY_list args) (fun args' => E.ev_ok (t_sym f args')).
Proof. reflexivity. Qed.

Lemma ev_intoY_list_ok (ts : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :
  Forall (fun t => forall y, ev_intoY_t t = E.ev_ok y -> nulls_ok y) ts ->
  forall ys, ev_intoY_list ts = E.ev_ok ys ->
  forall y, In y ys -> nulls_ok y.
Proof.
  induction ts as [|u us IH]; intros HF ys H y Hy.
  - cbn in H. injection H as <-. contradiction.
  - inversion HF as [|? ? Hu Hus]; subst.
    cbn [ev_intoY_list] in H.
    apply ev_bind_inv in H as [u' [Hu' H]]. cbn beta in H.
    apply ev_bind_inv in H as [us' [Hus' H]]. cbn beta in H.
    injection H as <-.
    destruct Hy as [<-|Hy].
    + exact (Hu _ Hu').
    + exact (IH Hus us' Hus' y Hy).
Qed.

Lemma ev_intoY_nulls (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
  forall y, ev_intoY_t t = E.ev_ok y -> nulls_ok y.
Proof.
  refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
            (fun t => forall y, ev_intoY_t t = E.ev_ok y -> nulls_ok y)
            _ _ _ _ _ _ _ t).
  - (* variable *)
    intros x y H g Hg. unfold ev_intoY_t in H. cbn [E.ev_intoY] in H.
    injection H as <-. cbn in Hg. contradiction.
  - (* function symbol *)
    intros f args HF y H.
    rewrite ev_intoY_sym_eq in H.
    apply ev_bind_inv in H as [ys [Hys H]]. cbn beta in H.
    injection H as <-.
    intros g Hg.
    destruct (et_nulls_sym_in f ys g Hg) as [u [Hu Hgu]].
    exact (ev_intoY_list_ok args HF ys Hys u Hu g Hgu).
  - (* attribute *)
    intros a arg _ y H g Hg.
    unfold ev_intoY_t in H. cbn [E.ev_intoY] in H.
    unfold E.ev_bind, E.ev_of_option in H.
    destruct (talg_nf Fk1_eq_dec Gen_eq_dec T arg) as [x|] eqn:Hn; cbn in H; [|discriminate H].
    destruct (talg_att_value Att1_eq_dec Sk_eq_dec TA x a) as [z|] eqn:Ha; cbn in H; [|discriminate H].
    injection H as <-.
    destruct (proj1 (talg_att_value_spec_proof V Ty Sym Sk Att1 Obj
                 Att1_eq_dec Sk_eq_dec TA x a z) Ha) as [Hz [ty Hty]].
    subst z. cbn [Spec.eval_types.et_nulls] in Hg.
    destruct Hg as [<-|[]]. exists ty. exact Hty.
  - (* foreign key *)
    intros k arg _ y H. unfold ev_intoY_t in H. cbn [E.ev_intoY] in H. discriminate H.
  - (* generator *)
    intros g y H. unfold ev_intoY_t in H. cbn [E.ev_intoY] in H. discriminate H.
  - (* labelled null *)
    intros s y H g Hg.
    unfold ev_intoY_t in H. cbn [E.ev_intoY] in H.
    unfold E.ev_of_option in H.
    destruct (talg_sk_value Att1_eq_dec Sk_eq_dec TA s) as [z|] eqn:Hs; cbn in H; [|discriminate H].
    injection H as <-.
    unfold talg_sk_value in Hs.
    destruct (talg_gen_mem Att1_eq_dec Sk_eq_dec (inl s) (talg_sks TA)) eqn:Hm;
      [|discriminate Hs].
    injection Hs as <-.
    apply talg_gen_mem_iff in Hm as [ty Hty].
    cbn [Spec.eval_types.et_nulls] in Hg.
    destruct Hg as [<-|[]]. exists ty. exact Hty.
  - (* object *)
    intros o ty y H g Hg.
    unfold ev_intoY_t in H. cbn [E.ev_intoY] in H.
    injection H as <-. cbn in Hg. contradiction.
Qed.

(* The value of an attribute of a finished run. *)
Lemma eval_att_nulls (Q : rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (a : Att2) (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (v : talg_term V Ty Sym Sk Att1 Obj) :
  E.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Q T TA a r = E.ev_ok v ->
  nulls_ok v.
Proof.
  intro H. unfold E.eval_att in H.
  apply ev_bind_inv in H as [ret [_ H]]. cbn beta in H.
  apply ev_bind_inv in H as [_x [_ H]]. cbn beta in H.
  apply ev_bind_inv in H as [l [_ Hi]]. cbn beta in Hi.
  exact (ev_intoY_nulls l v Hi).
Qed.

(* ------------------------------------------------------------------ *)
(* The sort of a value made by trans1x then intoY.                     *)
(* ------------------------------------------------------------------ *)

Section Sorts.
Context {Cls : Type} (obj_test : Cls -> Obj -> obj_verdict)
  (Df : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
  (Dv : term_decls Ty En1 Sym Empty_set Empty_set Empty_set (talg_gen Sk Att1) Cls).

Definition ev_trans1x_t (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (t : term V Ty Sym Fk1 Att1 V V Obj)
    : E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        (term V Ty Sym Fk1 Att1 Gen Sk Obj) :=
  E.ev_trans1x V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r t.

Definition ev_trans1x_list (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    : list (term V Ty Sym Fk1 Att1 V V Obj) ->
      E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        (list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
  fix go (ts : list (term V Ty Sym Fk1 Att1 V V Obj)) :
      E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
        (list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
    match ts with
    | [] => E.ev_ok []
    | u :: us =>
        E.ev_bind (ev_trans1x_t r u) (fun u' =>
          E.ev_bind (go us) (fun us' => E.ev_ok (u' :: us')))
    end.

Lemma ev_trans1x_sym_eq (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (f : Sym) (args : list (term V Ty Sym Fk1 Att1 V V Obj)) :
  ev_trans1x_t r (t_sym f args)
  = E.ev_bind (ev_trans1x_list r args) (fun args' => E.ev_ok (t_sym f args')).
Proof. reflexivity. Qed.

Definition sort_pres (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (t : term V Ty Sym Fk1 Att1 V V Obj) : Prop :=
  forall ty0, has_sort obj_test Df [] [] t (s_ty ty0) ->
  forall u, ev_trans1x_t r t = E.ev_ok u ->
  forall y, ev_intoY_t u = E.ev_ok y ->
  has_sort obj_test Dv [] [] y (s_ty ty0).

Lemma sort_list (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (args : list (term V Ty Sym Fk1 Att1 V V Obj)) (dom : list Ty) :
  Forall (sort_pres r) args ->
  Forall2 (fun u d => has_sort obj_test Df [] [] u (s_ty d)) args dom ->
  forall us, ev_trans1x_list r args = E.ev_ok us ->
  forall ys, ev_intoY_list us = E.ev_ok ys ->
  Forall2 (fun y d => has_sort obj_test Dv [] [] y (s_ty d)) ys dom.
Proof.
  intros HF HF2. revert HF.
  induction HF2 as [|a d args dom Ha HF2 IH]; intros HF us Hus ys Hys.
  - cbn in Hus. injection Hus as <-. cbn in Hys. injection Hys as <-. constructor.
  - inversion HF as [|? ? Hpa HFr]; subst.
    cbn [ev_trans1x_list] in Hus.
    apply ev_bind_inv in Hus as [u' [Hu' Hus]]. cbn beta in Hus.
    apply ev_bind_inv in Hus as [us' [Hus' Hus]]. cbn beta in Hus.
    injection Hus as <-.
    cbn [ev_intoY_list] in Hys.
    apply ev_bind_inv in Hys as [y' [Hy' Hys]]. cbn beta in Hys.
    apply ev_bind_inv in Hys as [ys' [Hys' Hys]]. cbn beta in Hys.
    injection Hys as <-.
    constructor.
    + exact (Hpa d Ha u' Hu' y' Hy').
    + exact (IH HFr us' Hus' ys' Hys').
Qed.

Lemma sort_of_value
    (Hsig : td_sig Dv = td_sig Df)
    (Hjava : td_java_tys Dv = td_java_tys Df)
    (Hsks : td_sks Df = [])
    (Hatt : forall a en ty x, maps_to (td_atts Df) a (en, ty) ->
       talg_gen_mem Att1_eq_dec Sk_eq_dec (inr (x, a)) (talg_sks TA) = true ->
       maps_to (td_sks Dv) (inr (x, a)) ty)
    (r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (t : term V Ty Sym Fk1 Att1 V V Obj) :
  sort_pres r t.
Proof.
  assert (Hdecl : forall ty, sort_declared Df (s_ty ty) -> sort_declared Dv (s_ty ty)).
  { intros ty H. unfold sort_declared in *. rewrite Hsig. exact H. }
  refine (term_induction_proof V Ty Sym Fk1 Att1 V V Obj (sort_pres r)
            _ _ _ _ _ _ _ t).
  - (* variable *)
    intros x ty0 Hs. destruct (inv_var obj_test Df x _ Hs).
  - (* function symbol *)
    intros f args HF ty0 Hs u Hu y Hy.
    destruct (inv_sym obj_test Df f args _ Hs) as (dom & cod & Hs0 & Hmap & HF2 & Hd).
    injection Hs0 as <-.
    rewrite ev_trans1x_sym_eq in Hu.
    apply ev_bind_inv in Hu as [us [Hus Hu]]. cbn beta in Hu. injection Hu as <-.
    rewrite ev_intoY_sym_eq in Hy.
    apply ev_bind_inv in Hy as [ys [Hys Hy]]. cbn beta in Hy. injection Hy as <-.
    eapply hs_sym.
    + rewrite Hsig. exact Hmap.
    + exact (sort_list r args dom HF HF2 us Hus ys Hys).
    + apply Hdecl. exact Hd.
  - (* attribute *)
    intros a arg _ ty0 Hs u Hu y Hy.
    destruct (inv_att obj_test Df a arg _ Hs) as (en & ty & Hs0 & Hm & Hd).
    injection Hs0 as <-.
    unfold ev_trans1x_t in Hu. cbn [E.ev_trans1x] in Hu.
    apply ev_bind_inv in Hu as [u' [_ Hu]]. cbn beta in Hu. injection Hu as <-.
    unfold ev_intoY_t in Hy. cbn [E.ev_intoY] in Hy.
    unfold E.ev_bind, E.ev_of_option in Hy.
    destruct (talg_nf Fk1_eq_dec Gen_eq_dec T u') as [x|] eqn:Hn; cbn in Hy;
      [|discriminate Hy].
    destruct (talg_att_value Att1_eq_dec Sk_eq_dec TA x a) as [z|] eqn:Ha; cbn in Hy;
      [|discriminate Hy].
    injection Hy as <-.
    destruct (proj1 (talg_att_value_spec_proof V Ty Sym Sk Att1 Obj
                 Att1_eq_dec Sk_eq_dec TA x a z) Ha) as [Hz [ty1 Hty1]].
    subst z.
    assert (Hmem : talg_gen_mem Att1_eq_dec Sk_eq_dec (inr (x, a)) (talg_sks TA) = true).
    { apply talg_gen_mem_iff. exists ty1. exact Hty1. }
    eapply hs_sk.
    + exact (Hatt a en ty0 x Hm Hmem).
    + apply Hdecl. exact Hd.
  - (* foreign key *)
    intros k arg _ ty0 Hs. destruct (inv_fk obj_test Df k arg ty0 Hs).
  - (* generator *)
    intros g ty0 Hs. destruct (inv_gen obj_test Df g ty0 Hs).
  - (* labelled null *)
    intros s ty0 Hs.
    destruct (inv_sk obj_test Df s _ Hs) as (ty & _ & Hm).
    rewrite Hsks in Hm. destruct (ev_maps_nil _ _ Hm).
  - (* object *)
    intros o ty ty0 Hs u Hu y Hy.
    destruct (inv_obj obj_test Df o ty _ Hs) as (c & Hs0 & Hm & Ho & Hd).
    injection Hs0 as <-.
    unfold ev_trans1x_t in Hu. cbn [E.ev_trans1x] in Hu. injection Hu as <-.
    unfold ev_intoY_t in Hy. cbn [E.ev_intoY] in Hy. injection Hy as <-.
    eapply hs_obj.
    + rewrite Hjava. exact Hm.
    + exact Ho.
    + apply Hdecl. exact Hd.
Qed.

End Sorts.

End Nulls.


(* ------------------------------------------------------------------ *)
(* Rows of a finished run.                                             *)
(* ------------------------------------------------------------------ *)

(* The results of ev_map, paired with the inputs, are results of f. *)
Lemma ev_map_combine {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> E.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  forall bs, E.ev_map f l = E.ev_ok bs ->
  forall x b, In (x, b) (combine l bs) -> f x = E.ev_ok b.
Proof.
  induction l as [|a l IH]; intros bs H x b Hc.
  - cbn in Hc. contradiction.
  - cbn [E.ev_map] in H.
    destruct (f a) as [b0|w] eqn:Efa; [|discriminate H].
    destruct (E.ev_map f l) as [bs'|w'] eqn:Erest; [|discriminate H].
    injection H as <-.
    cbn in Hc. destruct Hc as [Hc|Hc].
    + injection Hc as <- <-. exact Efa.
    + exact (IH bs' eq_refl x b Hc).
Qed.

Section Rows.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y}).
Context (T : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
  (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

Lemma ev_extend_en (b : q_block V Ty En1 Sym Fk1 Att1 Obj) (done : list V) (v : V)
    (en : En1) (tuples rs : list (E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)) :
  E.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    T q b done v en tuples = E.ev_ok rs ->
  forall r, In r rs -> exists t, In t tuples /\ E.er_en r = E.er_en t.
Proof.
  intros H r Hr. unfold E.ev_extend in H.
  apply ev_bind_inv in H as [ls [Hls H]]. cbn beta in H. injection H as <-.
  apply in_concat in Hr as [l [Hl Hrl]].
  destruct (ev_map_in _ _ _ Hls l Hl) as [tuple [Htup Hf]]. cbn beta in Hf.
  apply ev_bind_inv in Hf as [ls2 [Hls2 Hf]]. cbn beta in Hf. injection Hf as <-.
  apply in_concat in Hrl as [l2 [Hl2 Hrl2]].
  destruct (ev_map_in _ _ _ Hls2 l2 Hl2) as [x [_ Hf2]]. cbn beta in Hf2.
  apply ev_bind_inv in Hf2 as [keep [_ Hf2]]. cbn beta in Hf2.
  destruct keep; injection Hf2 as <-; [|contradiction].
  destruct Hrl2 as [<-|[]]. exists tuple. split; [exact Htup | reflexivity].
Qed.

Lemma ev_loop_en (b : q_block V Ty En1 Sym Fk1 Att1 Obj) (e : En2) :
  forall (plan : list (V * (En1 + Ty))) (done : list V)
         (tuples rs : list (E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)),
  E.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    T q b plan done tuples = E.ev_ok rs ->
  (forall t, In t tuples -> E.er_en t = e) ->
  forall r, In r rs -> E.er_en r = e.
Proof.
  induction plan as [|[v s] plan IH]; intros done tuples rs H Ht r Hr.
  - cbn in H. injection H as <-. exact (Ht r Hr).
  - destruct s as [en|ty].
    + cbn [E.ev_loop] in H. apply ev_bind_inv in H as [ts [Hts H]]. cbn beta in H.
      refine (IH _ _ _ H _ r Hr).
      intros t Ht'.
      destruct (ev_extend_en _ _ _ _ _ _ Hts t Ht') as [t0 [Ht0 Eq]].
      rewrite Eq. exact (Ht t0 Ht0).
    + cbn in H. discriminate H.
Qed.

(* Every row of a finished run belongs to a target entity with a block that has
   no type-sorted FROM variable. *)
Lemma ev_ens_rows (Q : rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
    (ens : list (En2 * (list V * list (E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)))) :
  E.ev_ens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec
    En2_eq_dec Q T q = E.ev_ok ens ->
  forall r, In r (concat (map (fun p => snd (snd p)) ens)) ->
  exists b, q_block_of En2_eq_dec Q (E.er_en r) = Some b /\
            E.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b = None.
Proof.
  intros H r Hr. apply in_concat in Hr as [l [Hl Hrl]].
  apply in_map_iff in Hl as [p [<- Hp]].
  unfold E.ev_ens in H.
  destruct (ev_map_in _ _ _ H p Hp) as [e [_ Hf]]. cbn beta in Hf.
  apply ev_bind_inv in Hf as [b [Hb Hf]]. cbn beta in Hf.
  apply ev_bind_inv in Hf as [pr [Hpr Hf]]. cbn beta in Hf.
  injection Hf as <-.
  unfold E.ev_of_option in Hb.
  destruct (q_block_of En2_eq_dec Q e) as [b0|] eqn:Eb; [|discriminate Hb].
  injection Hb as Hb'. subst b0.
  unfold E.ev_block in Hpr.
  destruct (E.ev_first_type_var V Ty Sym En1 Fk1 Att1 Obj b) as [[x ty]|] eqn:Hft;
    [discriminate Hpr|].
  apply ev_bind_inv in Hpr as [rs [Hloop Hpr]]. cbn beta in Hpr.
  injection Hpr as <-.
  cbn in Hrl.
  assert (Hen : E.er_en r = e).
  { refine (ev_loop_en b e _ _ _ _ Hloop _ r Hrl).
    intros t [<-|[]]. reflexivity. }
  exists b. rewrite Hen. split; [exact Eb | exact Hft].
Qed.

End Rows.

(* ------------------------------------------------------------------ *)
(* The three propositions.                                             *)
(* ------------------------------------------------------------------ *)

Lemma eval_types_talg_proof : eval_types_talg.
Proof.
  unfold eval_types_talg.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o H.
  unfold Spec.eval_inst.eval_inst in H.
  apply ev_bind_inv in H as [ens [_ H]]. cbn beta zeta in H.
  apply ev_bind_inv in H as [fks [_ H]]. cbn beta zeta in H.
  apply ev_bind_inv in H as [atts [_ H]]. cbn beta zeta in H.
  injection H as <-.
  reflexivity.
Qed.

Lemma eval_types_nulls_proof : eval_types_nulls.
Proof.
  unfold eval_types_nulls.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q o r al a v g H Hr Ha Hg.
  unfold Spec.eval_inst.eval_inst in H.
  apply ev_bind_inv in H as [ens [_ H]]. cbn beta zeta in H.
  apply ev_bind_inv in H as [fks [_ H]]. cbn beta zeta in H.
  apply ev_bind_inv in H as [atts [Hatts H]]. cbn beta zeta in H.
  injection H as <-.
  cbn [Spec.eval_inst.evo_atts] in Hr.
  apply in_combine_r in Hr.
  destruct (ev_map_in _ _ _ Hatts al Hr) as [r0 [_ Hf0]].
  cbn beta in Hf0.
  destruct (ev_map_in _ _ _ Hf0 (a, v) Ha) as [a0 [_ Hf1]].
  cbn beta in Hf1.
  apply ev_bind_inv in Hf1 as [v0 [Hv0 Hf2]]. cbn beta in Hf2.
  injection Hf2 as _ Hv'.
  rewrite Hv' in Hv0.
  exact (eval_att_nulls V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
           Sk_eq_dec T A _ _ _ _ Hv0 g Hg).
Qed.

(* The first entry of a key. *)
Lemma ev_kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  Spec.base_saturate.key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; [reflexivity|].
  destruct (dec k k0); [reflexivity|exact IH].
Qed.

Lemma eval_types_values_proof : eval_types_values.
Proof.
  unfold eval_types_values.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls src_java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q I T A q o r al a v
    HS Htalg Hret H Hr Ha.
  unfold Spec.eval_inst.eval_inst in H.
  apply ev_bind_inv in H as [ens [Hens H]]. cbn beta zeta in H.
  apply ev_bind_inv in H as [fks [_ H]]. cbn beta zeta in H.
  apply ev_bind_inv in H as [atts [Hatts H]]. cbn beta zeta in H.
  injection H as <-.
  cbn [Spec.eval_inst.evo_atts] in Hr.
  pose proof (in_combine_l _ _ _ _ Hr) as Hrin.
  pose proof (ev_map_combine _ _ _ Hatts r al Hr) as Hf0. cbn beta in Hf0.
  destruct (ev_map_in _ _ _ Hf0 (a, v) Ha) as [a0 [Ha0 Hf1]].
  cbn beta in Hf1.
  apply ev_bind_inv in Hf1 as [v0 [Hv0 Hf2]]. cbn beta in Hf2.
  injection Hf2 as Ea Ev. subst a0 v0.
  (* the attribute is one of the target schema at the row's entity *)
  unfold Spec.eval_inst.ev_atts_from in Ha0.
  apply in_map_iff in Ha0 as [[a' [e' ty']] [Hp Hin]]. cbn in Hp. subst a'.
  apply filter_In in Hin as [Hin Hf]. cbn in Hf.
  destruct (En2_eq_dec e' (Spec.eval_inst.er_en r)) as [Ee|_]; [|discriminate Hf].
  subst e'.
  (* the block of the row's entity has no type-sorted FROM variable *)
  destruct (ev_ens_rows V_eq_dec En1_eq_dec En2_eq_dec T q Q ens Hens r Hrin)
    as [b [Hb Hft]].
  (* the return term *)
  unfold Spec.eval_inst.eval_att in Hv0.
  apply ev_bind_inv in Hv0 as [ret [Hqa Hv0]]. cbn beta in Hv0.
  unfold Spec.eval_inst.ev_of_option in Hqa.
  destruct (q_att_of Att2_eq_dec Q a) as [ret0|] eqn:Eq; [|discriminate Hqa].
  injection Hqa as Hqa'. subst ret0.
  apply ev_bind_inv in Hv0 as [_x [_ Hv0]]. cbn beta in Hv0.
  apply ev_bind_inv in Hv0 as [l [Htr Hi]]. cbn beta in Hi.
  (* the sort of the return term *)
  pose proof (Hret a (Spec.eval_inst.er_en r) ty' ret b Hin Eq Hb) as Htype.
  unfold Spec.eval_query_check.q_frozen_type in Htype.
  pose proof (proj1 (term_type_correct_proof V Ty En1 Sym Fk1 Att1 V V Obj Cls
                obj_test _ [] [] V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec V_eq_dec V_eq_dec _ _) Htype) as Hhs.
  exists ty'. split; [exact Hin|].
  refine (sort_of_value (V := V) (Ty := Ty) (Sym := Sym) (En1 := En1)
            (Fk1 := Fk1) (Att1 := Att1) (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
            (Gen := Gen) (Sk := Sk) (Obj := Obj)
            V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A obj_test
            (Spec.eval_query_check.q_frozen_decls V Ty En1 Sym Fk1 Att1 Obj Cls
               src_java_tys (rel_query.q_src Q) b)
            (Spec.eval_types.et_value_decls src_java_tys (rel_query.q_src Q) A)
            _ _ _ _ r ret ty' Hhs l Htr v Hi).
  - reflexivity.
  - reflexivity.
  - unfold Spec.eval_query_check.q_frozen_decls. cbn [td_sks].
    unfold Spec.eval_inst.ev_first_type_var in Hft.
    destruct (rel_query.qb_sks_of (rel_query.qb_from b)); [reflexivity|discriminate Hft].
  - intros a1 en ty x Hm Hmem.
    cbn [td_atts Spec.eval_query_check.q_frozen_decls] in Hm.
    rewrite <- HS in Hm.
    apply talg_gen_mem_iff in Hmem as [ty2 Hty2].
    destruct (talg_of_gens_exact_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ T A Htalg) as [_ Hg].
    destruct (Hg (inr (x, a1)) (in_map fst _ _ Hty2)) as [ty1 [Hlk Hdecl]].
    cbn in Hdecl.
    destruct Hdecl as (en1 & _ & _ & _ & Hkl).
    pose proof (ev_kl_al Att1_eq_dec (sch_atts (inst_sch I)) a1) as Hkl'.
    pose proof (proj2 (assoc_lookup_correct_proof _ _ Att1_eq_dec _ _ _) Hm) as Hal.
    rewrite Hal in Hkl'. rewrite Hkl in Hkl'.
    injection Hkl' as _ <-.
    cbn [td_sks Spec.eval_types.et_value_decls].
    exact (proj1 (assoc_lookup_correct_proof _ _
             (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec) _ _ _) Hlk).
Qed.

