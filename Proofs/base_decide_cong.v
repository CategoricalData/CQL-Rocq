(* Proofs for piece base-decide-cong. Statements: Spec/base_decide_cong.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. Helper lemmas are above the proofs. *)

From Stdlib Require Import List PeanoNat Bool String Lia.
From Stdlib Require Import Arith.PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Import Spec.base_decide.
From CqlCoq Require Import Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong.
From CqlCoq Require Import Proofs.base_term.

(* A built congruence decider is the question of some partition. *)
Lemma cong_built_inv :
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Vd   : forall x y : V,   {x = y} + {x <> y})
         (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
         (Symd : forall x y : Sym, {x = y} + {x <> y})
         (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
         (Attd : forall x y : Att, {x = y} + {x <> y})
         (Gend : forall x y : Gen, {x = y} + {x <> y})
         (Skd  : forall x y : Sk,  {x = y} + {x <> y})
         (Objd : forall x y : Obj, {x = y} + {x <> y})
         (End  : forall x y : En,  {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj),
    cong_decider Vd Tyd Symd Fkd Attd Gend Skd Objd End fuel th = built_ok q ->
    exists regs p,
      q = cong_question Vd Tyd Symd Fkd Attd Gend Skd Objd End th regs p.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q H.
  unfold cong_decider in H.
  cbn in H.
  destruct (cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th) eqn:E1;
    rewrite ?E1 in H; cbn in H; try discriminate H.
  destruct (cong_ground th) eqn:E2; rewrite ?E2 in H; cbn in H;
    try discriminate H.
  destruct (cong_closure Vd Tyd Symd Fkd Attd Gend Skd Objd End th)
    as [[regs p]|] eqn:E3; rewrite ?E3 in H; cbn in H; try discriminate H.
  injection H as <-.
  exists regs, p. reflexivity.
Qed.

(* Building refuses a theory with an equation that has variables, with
   CQL's message. *)
Lemma cong_refuses_universal_proof : cong_refuses_universal.
Proof.
  unfold cong_refuses_universal.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th Hok Hg.
  unfold cong_decider.
  cbn.
  rewrite Hok. cbn. rewrite Hg. cbn. reflexivity.
Qed.

(* Once built, a question with a non-empty context is refused. *)
Lemma cong_question_nonground_proof : cong_question_nonground.
Proof.
  unfold cong_question_nonground.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q c lhs rhs Hd Hc.
  destruct (cong_built_inv _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [regs [p ->]].
  destruct c as [|x c'].
  - exact (match Hc eq_refl with end).
  - unfold cong_question. cbn. reflexivity.
Qed.

(* Once built, a ground question whose two terms are not well-sorted terms
   of one sort is refused with our message. *)
Lemma cong_question_ill_sorted_proof : cong_question_ill_sorted.
Proof.
  unfold cong_question_ill_sorted.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q lhs rhs Hd Hn.
  destruct (cong_built_inv _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [regs [p ->]].
  unfold cong_question. cbn.
  destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms th) [] lhs)
    as [s1|] eqn:E1;
  destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms th) [] rhs)
    as [s2|] eqn:E2; try reflexivity.
  destruct (srt_eqb Tyd End s1 s2) eqn:E3; [| reflexivity].
  exfalso. apply Hn.
  assert (Hs : s1 = s2).
  { destruct s1 as [a|a]; destruct s2 as [b|b]; cbn in E3; try discriminate E3.
    - destruct (Tyd a b) as [e|ne]; [subst; reflexivity | discriminate E3].
    - destruct (End a b) as [e|ne]; [subst; reflexivity | discriminate E3]. }
  exists s1. split.
  - reflexivity.
  - rewrite Hs. reflexivity.
Qed.

(* The answer does not depend on the step limit. *)
Lemma cong_ignores_fuel_proof : cong_ignores_fuel.
Proof.
  unfold cong_ignores_fuel.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel fuel' th c lhs rhs.
  unfold decide, ask, cong_decider.
  reflexivity.
Qed.



(* ------------------------------------------------------------------ *)
(* Helpers for the open theorems.                                      *)
(* ------------------------------------------------------------------ *)

Fixpoint cnf_ind {Ty Sym Fk Att Gen Sk Obj : Type}
    (P : cong_nf Ty Sym Fk Att Gen Sk Obj -> Prop)
    (Hc : forall k, P (cnf_class k))
    (Ha : forall h args, Forall P args -> P (cnf_app h args))
    (x : cong_nf Ty Sym Fk Att Gen Sk Obj) {struct x} : P x :=
  match x with
  | cnf_class k => Hc k
  | cnf_app h args =>
      Ha h args
        ((fix F (l : list (cong_nf Ty Sym Fk Att Gen Sk Obj)) : Forall P l :=
            match l with
            | [] => Forall_nil P
            | y :: l' => Forall_cons y (cnf_ind P Hc Ha y) (F l')
            end) args)
  end.

Section Helpers.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation heqb :=
    (head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation nfeqb :=
    (cong_nf_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation nfof :=
    (cong_nf_of V Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma srt_eqb_sym : forall s1 s2 : Ty + En,
    srt_eqb Tyd End s1 s2 = srt_eqb Tyd End s2 s1.
  Proof.
    intros [a|a] [b|b]; cbn; try reflexivity.
    - destruct (Tyd a b) as [e|ne]; destruct (Tyd b a) as [e'|ne'];
        try reflexivity; subst; contradiction.
    - destruct (End a b) as [e|ne]; destruct (End b a) as [e'|ne'];
        try reflexivity; subst; contradiction.
  Qed.

  Lemma srt_eqb_refl : forall s : Ty + En, srt_eqb Tyd End s s = true.
  Proof.
    intros [a|a]; cbn.
    - destruct (Tyd a a) as [e|ne]; [reflexivity | contradiction].
    - destruct (End a a) as [e|ne]; [reflexivity | contradiction].
  Qed.

  Lemma heqb_refl : forall h, heqb h h = true.
  Proof.
    intros h; destruct h; cbn;
      repeat match goal with
             | |- context [if ?d ?a ?a then _ else _] =>
                 destruct (d a a) as [|ne]; [|exfalso; apply ne; reflexivity]
             end; reflexivity.
  Qed.

  Lemma heqb_sym : forall h g, heqb h g = heqb g h.
  Proof.
    intros h g; destruct h; destruct g; cbn; try reflexivity;
      repeat match goal with
             | |- context [if ?d ?a ?b then _ else _] =>
                 destruct (d a b); destruct (d b a); subst;
                 try reflexivity; try contradiction
             end.
  Qed.

  Lemma nfeqb_refl : forall x, nfeqb x x = true.
  Proof.
    apply cnf_ind.
    - intros k; cbn. apply Nat.eqb_refl.
    - intros h args HF; cbn [cong_nf_eqb]. rewrite heqb_refl. cbn.
      induction HF as [|a l Ha HF IH]; [reflexivity|].
      cbn. rewrite Ha. exact IH.
  Qed.

  Lemma nfeqb_sym : forall x y, nfeqb x y = nfeqb y x.
  Proof.
    apply (cnf_ind (fun x => forall y, nfeqb x y = nfeqb y x)).
    - intros k [l|h ys]; cbn; [apply Nat.eqb_sym | reflexivity].
    - intros h args HF [l|g ys]; cbn [cong_nf_eqb]; [reflexivity|].
      rewrite (heqb_sym h g).
      destruct (heqb g h); [|reflexivity]. cbn.
      revert ys. induction HF as [|a l Ha HF IH]; intros ys.
      + destruct ys; reflexivity.
      + destruct ys as [|y ys]; [reflexivity|].
        cbn. rewrite (Ha y). rewrite (IH ys). reflexivity.
  Qed.

  Lemma nf_of_some : forall (tbl : list (head Ty Sym Fk Att Gen Sk Obj * list nat * nat))
      (syms : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))),
    forall t : tm, forall s,
      ksort syms [] t = Some s -> exists x, nfof tbl t = Some x.
  Proof.
    intros tbl syms.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              (fun t => forall s, ksort syms [] t = Some s ->
                                   exists x, nfof tbl t = Some x)
              _ _ _ _ _ _ _).
    - intros x s H. cbn in H. discriminate.
    - intros f args HF s H.
      cbn [kb_sort] in H.
      destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd (h_sym Ty Sym Fk Att Gen Sk Obj f) syms)
        as [[ss r]|] eqn:E1; [|discriminate].
      match type of H with
      | (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate]
      end.
      cbn [cong_nf_of].
      match goal with
      | |- exists x, (match ?e with _ => _ end) = Some x =>
          destruct e as [l|] eqn:Eg
      end.
      + eexists. reflexivity.
      + exfalso. clear H E1.
        revert ss Eb Eg.
        induction HF as [|u l Hu HF IH]; intros ss Eb Eg.
        * cbn in Eg. discriminate.
        * destruct ss as [|s0 ss']; [cbn in Eb; discriminate|].
          cbn in Eb.
          destruct (ksort syms [] u) as [s'|] eqn:Ku; [|discriminate].
          apply andb_prop in Eb as [_ Eb2].
          destruct (Hu _ eq_refl) as [x Hx].
          cbn in Eg. rewrite Hx in Eg.
          pose proof (IH ss' Eb2) as IH'. clear IH.
          match type of Eg with
          | (match ?e with _ => _ end) = None => destruct e eqn:E'
          end.
          -- discriminate.
          -- exact (IH' eq_refl).
    - intros a u IH s H. cbn [kb_sort] in H.
      destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd (h_att Ty Sym Fk Att Gen Sk Obj a) syms)
        as [[ss r]|]; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (ksort syms [] u) as [s'|] eqn:Ku; [|discriminate].
      destruct (IH _ eq_refl) as [x Hx].
      cbn [cong_nf_of]. rewrite Hx. eexists; reflexivity.
    - intros a u IH s H. cbn [kb_sort] in H.
      destruct (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd (h_fk Ty Sym Fk Att Gen Sk Obj a) syms)
        as [[ss r]|]; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (ksort syms [] u) as [s'|] eqn:Ku; [|discriminate].
      destruct (IH _ eq_refl) as [x Hx].
      cbn [cong_nf_of]. rewrite Hx. eexists; reflexivity.
    - intros g s H. cbn. eexists; reflexivity.
    - intros g s H. cbn. eexists; reflexivity.
    - intros o ty s H. cbn. eexists; reflexivity.
  Qed.
End Helpers.

(* A built decider: the theory was accepted and the closure finished. *)
Lemma cong_built_inv2 :
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Vd   : forall x y : V,   {x = y} + {x <> y})
         (Tyd  : forall x y : Ty,  {x = y} + {x <> y})
         (Symd : forall x y : Sym, {x = y} + {x <> y})
         (Fkd  : forall x y : Fk,  {x = y} + {x <> y})
         (Attd : forall x y : Att, {x = y} + {x <> y})
         (Gend : forall x y : Gen, {x = y} + {x <> y})
         (Skd  : forall x y : Sk,  {x = y} + {x <> y})
         (Objd : forall x y : Obj, {x = y} + {x <> y})
         (End  : forall x y : En,  {x = y} + {x <> y})
         (fuel : nat) (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj),
    cong_decider Vd Tyd Symd Fkd Attd Gend Skd Objd End fuel th = built_ok q ->
    cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th = true /\
    cong_ground th = true /\
    exists regs p,
      cong_closure Vd Tyd Symd Fkd Attd Gend Skd Objd End th = Some (regs, p) /\
      q = cong_question Vd Tyd Symd Fkd Attd Gend Skd Objd End th regs p.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q H.
  unfold cong_decider in H.
  cbn in H.
  destruct (cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th) eqn:E1;
    rewrite ?E1 in H; cbn in H; try discriminate H.
  destruct (cong_ground th) eqn:E2; rewrite ?E2 in H; cbn in H;
    try discriminate H.
  destruct (cong_closure Vd Tyd Symd Fkd Attd Gend Skd Objd End th)
    as [[regs p]|] eqn:E3; rewrite ?E3 in H; cbn in H; try discriminate H.
  injection H as <-.
  repeat split. exists regs, p. split; reflexivity.
Qed.

Lemma cong_symmetric_proof : cong_symmetric.
Proof.
  unfold cong_symmetric.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q c lhs rhs Hd.
  destruct (cong_built_inv _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [regs [p ->]].
  unfold cong_question.
  destruct c as [|x c]; [|reflexivity].
  cbn.
  destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms th) [] lhs)
    as [s1|] eqn:E1;
  destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms th) [] rhs)
    as [s2|] eqn:E2; try reflexivity.
  rewrite (srt_eqb_sym _ _ Tyd End s2 s1).
  destruct (srt_eqb Tyd End s1 s2); [|reflexivity].
  destruct (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
              Objd lhs regs) as [i|] eqn:Ei;
  destruct (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
              Objd rhs regs) as [j|] eqn:Ej; cbn;
    try (rewrite (Nat.eqb_sym (cls p j) (cls p i)); reflexivity).
  all: destruct (cong_nf_of V Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend
                   Skd Objd (cong_table V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd
                     Fkd Attd Gend Skd Objd regs p) lhs) as [x|];
       destruct (cong_nf_of V Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend
                   Skd Objd (cong_table V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd
                     Fkd Attd Gend Skd Objd regs p) rhs) as [y|];
       try reflexivity;
       rewrite (nfeqb_sym _ _ _ _ _ _ _ Tyd Symd Fkd Attd Gend Skd Objd y x);
       reflexivity.
Qed.

Lemma cong_refl_proof : cong_refl.
Proof.
  unfold cong_refl.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q t s Hd Hs.
  destruct (cong_built_inv _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [regs [p ->]].
  unfold cong_question. cbn.
  rewrite Hs, (srt_eqb_refl _ _ Tyd End s).
  destruct (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
              Objd t regs) as [i|] eqn:Ei.
  - cbn. rewrite Nat.eqb_refl. reflexivity.
  - destruct (nf_of_some _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd
                End (cong_table V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd
                       Gend Skd Objd regs p) (kb_syms th) t s Hs) as [x Hx].
    cbn. rewrite Hx. rewrite nfeqb_refl. reflexivity.
Qed.

Lemma cong_built_decides_proof : cong_built_decides.
Proof.
  unfold cong_built_decides.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q lhs rhs s Hd H1 H2.
  destruct (cong_built_inv _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [regs [p ->]].
  unfold cong_question. cbn.
  rewrite H1, H2, (srt_eqb_refl _ _ Tyd End s).
  destruct (nf_of_some _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd
              End (cong_table V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd
                     Gend Skd Objd regs p) (kb_syms th) lhs s H1) as [x Hx].
  destruct (nf_of_some _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd
              End (cong_table V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd
                     Gend Skd Objd regs p) (kb_syms th) rhs s H2) as [y Hy].
  rewrite Hx, Hy.
  destruct (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
              Objd lhs regs) as [i|];
  destruct (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd
              Objd rhs regs) as [j|]; cbn;
  first [ destruct (Nat.eqb (cls p i) (cls p j)); reflexivity
        | destruct (cong_nf_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend
                      Skd Objd x y); reflexivity ].
Qed.

(* ------------------------------------------------------------------ *)
(* The partition and its closure.                                      *)
(* ------------------------------------------------------------------ *)

Lemma length_union : forall p a b, List.length (union p a b) = List.length p.
Proof. intros. unfold union. apply length_map. Qed.

Lemma cls_union : forall p a b i, i < List.length p ->
  cls (union p a b) i = (if Nat.eqb (cls p i) b then a else cls p i).
Proof.
  intros p a b i Hi. unfold cls, union.
  rewrite (nth_indep (map (fun k => if Nat.eqb k b then a else k) p) i
             ((fun k => if Nat.eqb k b then a else k) i)).
  - exact (map_nth (fun k => if Nat.eqb k b then a else k) p i i).
  - rewrite length_map. exact Hi.
Qed.

Lemma cls_union_pres : forall p a b i j, i < List.length p -> j < List.length p ->
  cls p i = cls p j -> cls (union p a b) i = cls (union p a b) j.
Proof.
  intros p a b i j Hi Hj H. rewrite (cls_union p a b i Hi), (cls_union p a b j Hj).
  rewrite H. reflexivity.
Qed.

Lemma first_some_spec : forall (A B : Type) (f : A -> option B) l y,
  first_some f l = Some y -> exists x, In x l /\ f x = Some y.
Proof.
  intros A B f. induction l as [|x l IH]; intros y H; cbn in H; [discriminate|].
  destruct (f x) as [z|] eqn:Ex.
  - injection H as <-. exists x. split; [left; reflexivity | exact Ex].
  - destruct (IH y H) as [x' [Hin Hf]]. exists x'. split; [right; exact Hin | exact Hf].
Qed.

Section Closure.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ioff :=
    (index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ifrom :=
    (index_from V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation tmeqb :=
    (tm_eqb V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation nodupt :=
    (nodup_terms V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation closeN :=
    (close Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation findp :=
    (find_pair Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation joineq :=
    (join_equations V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma tmeqb_refl : forall t : tm, tmeqb t t = true.
  Proof.
    intros t. unfold tm_eqb.
    apply (proj2 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd
                    Fkd Attd Gend Skd Objd t t)). reflexivity.
  Qed.

  Lemma ifrom_some : forall (l : list tm) s t u, In u l -> tmeqb t u = true ->
    exists i, ifrom t l s = Some i.
  Proof.
    induction l as [|a l IH]; intros s t u Hin Heq; [contradiction|].
    cbn. destruct (tmeqb t a) eqn:Ea.
    - exists s. reflexivity.
    - destruct Hin as [<-|Hin].
      + rewrite Heq in Ea. discriminate.
      + exact (IH (S s) t u Hin Heq).
  Qed.

  Lemma ifrom_bound : forall (l : list tm) s t i, ifrom t l s = Some i ->
    i < s + List.length l.
  Proof.
    induction l as [|a l IH]; intros s t i H; cbn in H; [discriminate|].
    destruct (tmeqb t a).
    - injection H as <-. cbn. lia.
    - apply IH in H. cbn. lia.
  Qed.

  Lemma ioff_bound : forall (l : list tm) t i, ioff t l = Some i ->
    i < List.length l.
  Proof.
    intros l t i H. unfold index_of in H. apply ifrom_bound in H. lia.
  Qed.

  Lemma ioff_some : forall (l : list tm) t u, In u l -> tmeqb t u = true ->
    exists i, ioff t l = Some i.
  Proof. intros. unfold index_of. eapply ifrom_some; eauto. Qed.

  Lemma nodupt_in : forall (L : list tm) u, In u L ->
    exists v, In v (nodupt L) /\ tmeqb u v = true.
  Proof.
    induction L as [|t L IH]; intros u Hin; [contradiction|].
    cbn. destruct (existsb (tmeqb t) L) eqn:Ex.
    - apply existsb_exists in Ex as [t' [Ht' Hb]].
      assert (Heq : t = t').
      { unfold tm_eqb in Hb.
        exact (proj1 (term_eqb_correct_proof V Ty Sym Fk Att Gen Sk Obj Vd Tyd
                 Symd Fkd Attd Gend Skd Objd t t') Hb). }
      subst t'.
      destruct Hin as [<-|Hin].
      + exact (IH t Ht').
      + exact (IH u Hin).
    - destruct Hin as [<-|Hin].
      + exists t. split; [left; reflexivity | apply tmeqb_refl].
      + destruct (IH u Hin) as [v [Hv Hb]]. exists v.
        split; [right; exact Hv | exact Hb].
  Qed.

  (* One step of join_equations, and the whole fold. *)
  Lemma join_pres : forall regs eqs (p : list nat),
    List.length (joineq regs eqs p) = List.length p /\
    (forall i j, i < List.length p -> j < List.length p ->
       cls p i = cls p j -> cls (joineq regs eqs p) i = cls (joineq regs eqs p) j).
  Proof.
    intros regs eqs. induction eqs as [|e eqs IH]; intros p.
    - split; [reflexivity | intros; assumption].
    - destruct e as [[c l] r].
      assert (Hs : forall p', joineq regs ((c, l, r) :: eqs) p'
        = joineq regs eqs
            (match ioff l regs, ioff r regs with
             | Some i, Some j => union p' (cls p' i) (cls p' j)
             | _, _ => p'
             end)) by reflexivity.
      rewrite Hs.
      set (p1 := match ioff l regs, ioff r regs with
                 | Some i, Some j => union p (cls p i) (cls p j)
                 | _, _ => p end).
      assert (Hl : List.length p1 = List.length p).
      { subst p1. destruct (ioff l regs); destruct (ioff r regs); try reflexivity.
        apply length_union. }
      assert (Hc : forall i j, i < List.length p -> j < List.length p ->
                cls p i = cls p j -> cls p1 i = cls p1 j).
      { intros i j Hi Hj Hij. subst p1.
        destruct (ioff l regs); destruct (ioff r regs); try exact Hij.
        apply cls_union_pres; assumption. }
      destruct (IH p1) as [IH1 IH2]. split.
      + rewrite IH1. exact Hl.
      + intros i j Hi Hj Hij. apply IH2; [rewrite Hl; exact Hi | rewrite Hl; exact Hj |].
        apply Hc; assumption.
  Qed.

  Lemma join_joins : forall regs eqs (p : list nat) c l r i j,
    In (c, l, r) eqs -> ioff l regs = Some i -> ioff r regs = Some j ->
    i < List.length p -> j < List.length p ->
    cls (joineq regs eqs p) i = cls (joineq regs eqs p) j.
  Proof.
    intros regs eqs. induction eqs as [|e eqs IH]; intros p c l r i j Hin Hi Hj Bi Bj;
      [contradiction|].
    destruct e as [[c0 l0] r0].
    assert (Hs : forall p', joineq regs ((c0, l0, r0) :: eqs) p'
        = joineq regs eqs
            (match ioff l0 regs, ioff r0 regs with
             | Some i, Some j => union p' (cls p' i) (cls p' j)
             | _, _ => p'
             end)) by reflexivity.
    rewrite Hs.
    set (p1 := match ioff l0 regs, ioff r0 regs with
               | Some i, Some j => union p (cls p i) (cls p j)
               | _, _ => p end).
    assert (Hl : List.length p1 = List.length p).
    { subst p1. destruct (ioff l0 regs); destruct (ioff r0 regs); try reflexivity.
      apply length_union. }
    destruct Hin as [Hin|Hin].
    - injection Hin as <- <- <-.
      assert (Hp1 : cls p1 i = cls p1 j).
      { subst p1. rewrite Hi, Hj.
        rewrite (cls_union p (cls p i) (cls p j) i Bi),
                (cls_union p (cls p i) (cls p j) j Bj).
        rewrite (Nat.eqb_refl (cls p j)).
        destruct (Nat.eqb (cls p i) (cls p j)); reflexivity. }
      apply (proj2 (join_pres regs eqs p1)); [rewrite Hl; assumption | rewrite Hl; assumption | exact Hp1].
    - apply (IH p1 c l r i j Hin Hi Hj); rewrite Hl; assumption.
  Qed.

  Lemma close_pres : forall count ins (p p' : list nat),
    closeN ins count p = Some p' ->
    List.length p' = List.length p /\
    (forall i j, i < List.length p -> j < List.length p ->
       cls p i = cls p j -> cls p' i = cls p' j).
  Proof.
    induction count as [|count IH]; intros ins p p' H.
    - cbn in H. destruct (findp p ins) as [[a b]|]; [discriminate|].
      injection H as <-. split; [reflexivity | intros; assumption].
    - cbn in H. destruct (findp p ins) as [[a b]|].
      + destruct (IH _ _ _ H) as [H1 H2]. rewrite length_union in H1.
        split; [exact H1|].
        intros i j Hi Hj Hij. apply H2;
          [rewrite length_union; exact Hi | rewrite length_union; exact Hj |].
        apply cls_union_pres; assumption.
      + injection H as <-. split; [reflexivity | intros; assumption].
  Qed.
End Closure.

Lemma in_subterms_self :
  forall (V Ty Sym Fk Att Gen Sk Obj : Type)
         (t : term V Ty Sym Fk Att Gen Sk Obj), In t (subterms V Ty Sym Fk Att Gen Sk Obj t).
Proof. intros. destruct t; cbn; left; reflexivity. Qed.

(* Once built, the two sides of every equation are "equal". *)
Lemma cong_equations_equal_proof : cong_equations_equal.
Proof.
  unfold cong_equations_equal.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th q c l r Hd Hin.
  destruct (cong_built_inv2 _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd
              Objd End fuel th q Hd) as [HT [HG [regs [p [Hc ->]]]]].
  unfold cong_closure in Hc. cbv zeta in Hc.
  match type of Hc with
  | (match ?e with _ => _ end) = _ => destruct e as [p0|] eqn:Ecl; [|discriminate]
  end.
  injection Hc as Hr Hp. subst p0.
  (* the equation is well-sorted and ground *)
  unfold cong_theory_ok in HT. apply andb_prop in HT as [_ HE].
  rewrite forallb_forall in HE. specialize (HE _ Hin).
  unfold cong_ground in HG. rewrite forallb_forall in HG.
  specialize (HG _ Hin). cbn in HG.
  destruct c as [|x c']; [|discriminate HG]. clear HG.
  unfold eq_ok in HE. cbn in HE.
  destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms th) [] l)
    as [s1|] eqn:Hl1; [|discriminate].
  destruct (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End (kb_syms th) [] r)
    as [s2|] eqn:Hl2; [|discriminate].
  (* both sides are registered *)
  subst regs.
  pose proof (nodupt_in V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend
                Skd Objd) as NI.
  assert (Hreg : forall t, (In t (subterms V Ty Sym Fk Att Gen Sk Obj l) \/
                            In t (subterms V Ty Sym Fk Att Gen Sk Obj r)) ->
            exists i, index_of V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd
                        Gend Skd Objd t
                        (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)
                      = Some i).
  { intros t Ht. unfold cong_terms.
    match goal with
    | |- context [nodup_terms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?L] => set (LL := L)
    end.
    assert (HLL : In t LL).
    { subst LL. apply in_or_app. left. apply in_flat_map.
      exists ([], l, r). split; [exact Hin|]. cbn. apply in_or_app. exact Ht. }
    destruct (NI LL t HLL) as [v [Hv Hb]].
    exact (ioff_some _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ t v Hv Hb). }
  destruct (Hreg l (or_introl (in_subterms_self _ _ _ _ _ _ _ _ l)))
    as [i Hi].
  destruct (Hreg r (or_intror (in_subterms_self _ _ _ _ _ _ _ _ r)))
    as [j Hj].
  pose proof (ioff_bound _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _ Hi) as Bi.
  pose proof (ioff_bound _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _ Hj) as Bj.
  pose proof (join_joins _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd
                (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)
                (kb_eqs th) (seq 0 (List.length (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th))) [] l r i j Hin Hi Hj) as HJ.
  rewrite length_seq in HJ.
  specialize (HJ Bi Bj).
  destruct (close_pres _ _ _ _ _ _ _ Tyd Symd Fkd Attd Gend Skd Objd _ _ _ _ Ecl)
    as [Hlen Hpres].
  assert (Hlj : List.length (join_equations V Ty En Sym Fk Att Gen Sk Obj Vd Tyd
                  Symd Fkd Attd Gend Skd Objd
                  (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)
                  (kb_eqs th) (seq 0 (List.length (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)))) = (List.length (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th))).
  { rewrite (proj1 (join_pres _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _)).
    apply length_seq. }
  specialize (Hpres i j).
  rewrite Hlj in Hpres. specialize (Hpres Bi Bj HJ).
  unfold cong_question. cbn.
  rewrite Hl1, Hl2, HE, Hi, Hj. cbn.
  rewrite Hpres, Nat.eqb_refl. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The closure loop never runs past its bound.                         *)
(* ------------------------------------------------------------------ *)

Lemma nodup_union_lt : forall p a b, a <> b -> In a p -> In b p ->
  List.length (nodup Nat.eq_dec (union p a b)) < List.length (nodup Nat.eq_dec p).
Proof.
  intros p a b Hab Ha Hb.
  assert (Hincl : incl (nodup Nat.eq_dec (union p a b))
                       (remove Nat.eq_dec b (nodup Nat.eq_dec p))).
  { intros x Hx. apply nodup_In in Hx. unfold union in Hx.
    apply in_map_iff in Hx as [y [Hy Hyin]].
    destruct (Nat.eqb y b) eqn:E.
    - apply Nat.eqb_eq in E. subst y. subst x.
      apply in_in_remove; [exact Hab | apply nodup_In; exact Ha].
    - apply Nat.eqb_neq in E. subst x.
      apply in_in_remove; [exact E | apply nodup_In; exact Hyin]. }
  pose proof (NoDup_incl_length (NoDup_nodup Nat.eq_dec _) Hincl) as H1.
  pose proof (remove_length_lt Nat.eq_dec (nodup Nat.eq_dec p) b
                (proj2 (nodup_In Nat.eq_dec p b) Hb)) as H2.
  lia.
Qed.

Lemma nodup_length_le : forall l : list nat,
  List.length (nodup Nat.eq_dec l) <= List.length l.
Proof.
  intros l. apply NoDup_incl_length; [apply NoDup_nodup|].
  intros x Hx. apply nodup_In in Hx. exact Hx.
Qed.

Section ClosureTotal.
  Variables Ty Sym Fk Att Gen Sk Obj : Type.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation closeN :=
    (close Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation findp :=
    (find_pair Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma find_pair_spec : forall p ins a b, findp p ins = Some (a, b) ->
    exists i ni j nj, In (i, ni) ins /\ In (j, nj) ins /\
      a = cls p i /\ b = cls p j /\ a <> b.
  Proof.
    intros p ins a b H. unfold find_pair in H.
    apply first_some_spec in H as [[i ni] [Hi H1]]. cbn in H1.
    apply first_some_spec in H1 as [[j nj] [Hj H2]]. cbn in H2.
    match type of H2 with
    | (if ?c then _ else _) = _ => destruct c eqn:Ec; [|discriminate]
    end.
    injection H2 as <- <-.
    apply andb_prop in Ec as [Ec _].
    apply negb_true_iff, Nat.eqb_neq in Ec.
    exists i, ni, j, nj. repeat split; assumption.
  Qed.

  Lemma close_total : forall count ins (p : list nat),
    (forall i ni, In (i, ni) ins -> i < List.length p) ->
    List.length (nodup Nat.eq_dec p) <= S count ->
    exists p', closeN ins count p = Some p'.
  Proof.
    induction count as [|count IH]; intros ins p Hb Hl.
    - cbn. destruct (findp p ins) as [[a b]|] eqn:Ef; [|eexists; reflexivity].
      exfalso.
      destruct (find_pair_spec _ _ _ _ Ef) as [i [ni [j [nj [Hi [Hj [-> [-> Hne]]]]]]]].
      pose proof (nth_In p i (Hb _ _ Hi)) as Ha.
      pose proof (nth_In p j (Hb _ _ Hj)) as Hb'.
      unfold cls in Hne.
      apply nodup_In with (x := nth i p i) (decA := Nat.eq_dec) in Ha.
      apply nodup_In with (x := nth j p j) (decA := Nat.eq_dec) in Hb'.
      unfold cls in *.
      destruct (nodup Nat.eq_dec p) as [|x [|y r]]; cbn in *; try lia;
        try contradiction.
    - cbn. destruct (findp p ins) as [[a b]|] eqn:Ef; [|eexists; reflexivity].
      destruct (find_pair_spec _ _ _ _ Ef) as [i [ni [j [nj [Hi [Hj [-> [-> Hne]]]]]]]].
      pose proof (nth_In p i (Hb _ _ Hi)) as Ha.
      pose proof (nth_In p j (Hb _ _ Hj)) as Hb'.
      pose proof (nodup_union_lt p (cls p i) (cls p j) Hne Ha Hb') as Hlt.
      apply IH.
      + intros i' ni' Hi'. rewrite length_union. exact (Hb _ _ Hi').
      + lia.
  Qed.
End ClosureTotal.

Lemma cong_refuses_iff_proof : cong_refuses_iff.
Proof.
  unfold cong_refuses_iff.
  intros V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
    fuel th.
  split.
  - intros [why H].
    destruct (cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th) eqn:E1;
      [|left; reflexivity].
    destruct (cong_ground th) eqn:E2; [|right; reflexivity].
    exfalso.
    unfold cong_decider in H. cbn in H. rewrite E1, E2 in H. cbn in H.
    unfold cong_closure in H. cbv zeta in H.
    destruct (close_total Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd
                Objd (List.length (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th))
                (combine (seq 0 (List.length (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)))
                   (map (node V Ty Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd
                           Gend Skd Objd (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)) (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th)))
                (join_equations V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd
                   Attd Gend Skd Objd (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th) (kb_eqs th) (seq 0 (List.length (cong_terms Vd Tyd Symd Fkd Attd Gend Skd Objd End th))))) as [p' Hp'].
    + intros i ni Hin. apply in_combine_l in Hin.
      apply in_seq in Hin.
      rewrite (proj1 (join_pres _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _)).
      rewrite length_seq. lia.
    + eapply Nat.le_trans; [apply nodup_length_le|].
      rewrite (proj1 (join_pres _ _ _ _ _ _ _ _ _ Vd Tyd Symd Fkd Attd Gend Skd Objd _ _ _)).
      rewrite length_seq. lia.
    + rewrite Hp' in H. discriminate H.
  - intros [E|E].
    + exists (dr_cannot cong_ill_sorted_theory_msg).
      unfold cong_decider. cbn. rewrite E. reflexivity.
    + destruct (cong_theory_ok Vd Tyd Symd Fkd Attd Gend Skd Objd End th) eqn:E1.
      * exists (dr_cannot cong_universal_msg).
        exact (cong_refuses_universal_proof V Ty En Sym Fk Att Gen Sk Obj Vd Tyd
                 Symd Fkd Attd Gend Skd Objd End fuel th E1 E).
      * exists (dr_cannot cong_ill_sorted_theory_msg).
        unfold cong_decider. cbn. rewrite E1. reflexivity.
Qed.

