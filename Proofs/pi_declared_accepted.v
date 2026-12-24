(* Proofs for piece pi-declared-accepted. Statements: Spec/pi_declared_accepted.v.
   Proved here: pi_java_all_accepted and pi_declared_accepted.
   Part A: run-monad plumbing (bind and map inversion, list membership).
   Part B: the external values listed by pi_java_all (Section PDA).
   Part C: the two main propositions. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Spec.base_term_type Spec.base_decide Spec.base_collage
  Spec.base_sig Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_typeside.
From CqlCoq Require Import Spec.pi_declared_accepted.

Set Warnings "-register-all,-notation-for-abbreviation".

Arguments Spec.pi_inst.pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.
Arguments Spec.pi_inst.pi_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} f l.

(* ------------------------------------------------------------------ *)
(* Part A. Run-monad plumbing.                                         *)
(* ------------------------------------------------------------------ *)

(* Inverting a bind that ends in pi_ok. *)
Lemma pda_bind_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (r : Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
  (f : A -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (b : B) :
  Spec.pi_inst.pi_bind r f = Spec.pi_inst.pi_ok b ->
  exists a, r = Spec.pi_inst.pi_ok a /\ f a = Spec.pi_inst.pi_ok b.
Proof.
  unfold Spec.pi_inst.pi_bind. destruct r as [a|w].
  - intro H. exists a. split; [reflexivity | exact H].
  - intro H. discriminate H.
Qed.

(* A map that ends in pi_ok: each input goes to the matching output. *)
Lemma pda_map_forall {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B : Type}
  (f : A -> Spec.pi_inst.pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B)
  (l : list A) (bs : list B) :
  Spec.pi_inst.pi_map f l = Spec.pi_inst.pi_ok bs ->
  Forall2 (fun a b => f a = Spec.pi_inst.pi_ok b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; cbn; intros bs H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|w] eqn:Ef; [|discriminate H].
    destruct (Spec.pi_inst.pi_map f l) as [bs'|w'] eqn:Em; [|discriminate H].
    injection H as <-. constructor; [exact Ef|].
    exact (IH _ eq_refl).
Qed.

Lemma pda_in_forall2 {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B) (y : B) :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intro H. induction H as [|x y' xs ys Hxy H IH]; intro Hy; [destruct Hy|].
  destruct Hy as [<-|Hy].
  - exists x. split; [left; reflexivity|exact Hxy].
  - destruct (IH Hy) as [x' [Hx' Hr]]. exists x'. split; [right; exact Hx'|exact Hr].
Qed.

(* Membership by mem_dec. *)
Lemma pda_mem_in {X : Type} (dec : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  In x l -> Spec.base_term_type.mem_dec dec x l = true.
Proof.
  induction l as [|a l IH]; simpl; intro H; [destruct H|].
  destruct (dec x a) as [E|N].
  - reflexivity.
  - destruct H as [E|H]; [exfalso; apply N; symmetry; exact E|].
    exact (IH H).
Qed.

Lemma pda_key_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
  (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

(* ------------------------------------------------------------------ *)
(* Part B. The external values listed by pi_java_all.                  *)
(* ------------------------------------------------------------------ *)

Section PDA.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.

  (* Every value of a class test list passes the class test. *)
  Lemma pda_test_ok (ty : Ty) (c : Cls) (os r : list Obj) :
    Spec.pi_inst.pi_test_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      obj_test ty c os = Spec.pi_inst.pi_ok r ->
    forall o, In o r -> obj_test c o = Spec.base_term_type.obj_ok.
  Proof.
    revert r. induction os as [|o os IH]; cbn; intros r H x Hx.
    - injection H as <-. destruct Hx.
    - destruct (obj_test c o) eqn:Eo; cbn in H; try discriminate H.
      apply pda_bind_ok in H. destruct H as [rest [Hr H]].
      cbv beta in H. injection H as <-.
      destruct Hx as [<-|Hx]; [exact Eo|exact (IH _ Hr x Hx)].
  Qed.

  (* The values of one type from pi_java_values. *)
  Lemma pda_values (ty : Ty) (os : list Obj) :
    Spec.pi_inst.pi_java_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum Ty_eq_dec ty = Spec.pi_inst.pi_ok os ->
    forall o, In o os ->
      exists c, Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys = Some c /\
                obj_test c o = Spec.base_term_type.obj_ok.
  Proof.
    unfold Spec.pi_inst.pi_java_values. intros H o Ho.
    destruct (Spec.base_saturate.key_lookup Ty_eq_dec ty java_tys) as [c|] eqn:Ek.
    - destruct (cls_enum c) as [os'|] eqn:Ec.
      + exists c. split; [rewrite <- pda_key_assoc; exact Ek|].
        exact (pda_test_ok ty c os' os H o Ho).
      + discriminate H.
    - injection H as <-. destruct Ho.
  Qed.

  (* Every pair of the listing pi_java_all tys is a value of a type of
     tys, and the value passes the class test of that type. *)
  Lemma pda_js (tys : list Ty) (js : list (Obj * Ty)) :
    Spec.pi_inst.pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      java_tys obj_test cls_enum Ty_eq_dec tys = Spec.pi_inst.pi_ok js ->
    forall o ty, In (o, ty) js ->
      In ty tys /\
      exists c, Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys = Some c /\
                obj_test c o = Spec.base_term_type.obj_ok.
  Proof.
    unfold Spec.pi_inst.pi_java_all. intro H. apply pda_bind_ok in H.
    destruct H as [ls [Hls H]]. cbv beta in H. injection H as <-.
    intros o ty Hin. apply in_concat in Hin. destruct Hin as [l [Hl Hin]].
    destruct (pda_in_forall2 _ _ _ _ (pda_map_forall _ _ _ Hls) Hl) as [ty0 [Hty0 Hf]].
    cbv beta in Hf. apply pda_bind_ok in Hf. destruct Hf as [os [Hos E]].
    cbv beta in E. injection E as <-.
    apply in_map_iff in Hin. destruct Hin as [o' [Eq Ho']].
    injection Eq as E1 E2. subst o' ty0.
    split; [exact Hty0|].
    exact (pda_values ty os Hos o Ho').
  Qed.

  (* Acceptance of a listed value at the sorts of a presentation. *)
  Lemma pda_accept (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : Obj) (ty : Ty) :
    In ty (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP))) ->
    (exists c, Spec.base_term_type.assoc_lookup Ty_eq_dec ty java_tys = Some c /\
               obj_test c o = Spec.base_term_type.obj_ok) ->
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (Spec.base_collage.inst_collage IP)))
      (o, ty) = true.
  Proof.
    intros Hty [c [Hc Hobj]].
    unfold Spec.pi_universal.pu_obj_accepted. cbn [fst snd].
    rewrite (pda_mem_in Ty_eq_dec ty _ Hty), Hc, Hobj. reflexivity.
  Qed.

End PDA.

(* ------------------------------------------------------------------ *)
(* Part C. The propositions.                                           *)
(* ------------------------------------------------------------------ *)

Lemma pi_java_all_accepted_proof : pi_java_all_accepted.
Proof.
  unfold pi_java_all_accepted.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    Ty_eq_dec IP js Hrun p Hp.
  destruct p as [o ty].
  destruct (pda_js _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrun o ty Hp) as [Hty [c [Hc Hobj]]].
  apply pda_accept; [exact Hty|exists c; split; assumption].
Qed.

Lemma pi_declared_accepted_proof : pi_declared_accepted.
Proof.
  unfold pi_declared_accepted.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP ans Hrun p Hp.
  destruct p as [o ty].
  unfold Spec.pi_inst.pi_inst in Hrun.
  revert Hrun.
  match goal with
  | |- context [match ?x with
                 | Spec.base_saturate.run_ok _ => _
                 | Spec.base_saturate.run_stop _ => _
                 end] => destruct x as [IT|w]
  end.
  - intro Hrun. cbn in Hrun.
    unfold Spec.pi_inst.pi_of_tables in Hrun.
    apply pda_bind_ok in Hrun. destruct Hrun as [pres [_ Hrun]]. cbv beta zeta in Hrun.
    apply pda_bind_ok in Hrun. destruct Hrun as [js [Hjs Hrun]]. cbv beta zeta in Hrun.
    apply pda_bind_ok in Hrun. destruct Hrun as [ovs [_ Hrun]]. cbv beta zeta in Hrun.
    apply pda_bind_ok in Hrun. destruct Hrun as [parts [_ Hrun]]. cbv beta zeta in Hrun.
    apply pda_bind_ok in Hrun. destruct Hrun as [fks [_ Hrun]]. cbv beta zeta in Hrun.
    apply pda_bind_ok in Hrun. destruct Hrun as [atts [_ Hrun]]. cbv beta zeta in Hrun.
    injection Hrun as <-.
    cbn [Spec.pi_inst.po_declared] in Hp |- *.
    revert Hjs.
    match goal with |- context [if ?b then _ else _] => destruct b eqn:Ef end.
    + intro Hjs. cbn in Hjs.
      destruct (pda_js _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hjs o ty Hp) as [Hty [c [Hc Hobj]]].
      apply pda_accept; [exact Hty|exists c; split; assumption].
    + intro Hjs. cbn in Hjs. injection Hjs as <-. destruct Hp.
  - intro Hrun. cbn in Hrun. discriminate Hrun.
Qed.
