(* Proofs for piece base-term-type. Statements: Spec/base_term_type.v
  . For each proposition <thm> of the spec, a closed term
   <thm>_proof: <thm>. Every proof is complete and closed under the global
   context.

   Plan of the two main proofs. Both are "function = relation" statements.
   - soundness: whatever term_type answers is allowed by the rules
     (term_type_sound), by induction on the term;
   - completeness: whatever the rules allow is what term_type answers
     (term_type_complete), by induction on the term and inversion of the
     rule.
   The loop over the arguments of a typeside symbol is named check_args
   here; term_type on a symbol term unfolds to it by computation
   (tt_sym_eq). *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type.
From CqlCoq Require Import Proofs.base_term.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Lists of (key, value).                                              *)
(* ------------------------------------------------------------------ *)

Section AssocFacts.

  Variables K X : Type.

  Lemma maps_to_in (l : list (K * X)) k v : maps_to l k v -> In (k, v) l.
  Proof.
    intros (l1 & l2 & E & _). subst l. apply in_elt.
  Qed.

  Lemma maps_to_no_key (l : list (K * X)) k v :
    maps_to l k v -> no_key l k -> False.
  Proof.
    intros H Hn. exact (Hn v (maps_to_in l k v H)).
  Qed.

  Lemma maps_to_has_key (l : list (K * X)) k v : maps_to l k v -> has_key l k.
  Proof.
    intro H. exists v. apply maps_to_in. exact H.
  Qed.

  (* The first entry of a key is one entry: no equality test needed. *)
  Lemma maps_to_fun (l : list (K * X)) k v1 v2 :
    maps_to l k v1 -> maps_to l k v2 -> v1 = v2.
  Proof.
    intros (l1 & l2 & E1 & H1) (l1' & l2' & E2 & H2). subst l.
    revert H1 l1' E2 H2.
    induction l1 as [|p l1 IH]; intros H1 [|p' l1'] E H2; simpl in E.
    - congruence.
    - exfalso. apply (H2 v1). left. congruence.
    - exfalso. apply (H1 v2). left. congruence.
    - injection E as _ E.
      apply (IH (fun w Hw => H1 w (or_intror Hw)) l1' E
                (fun w Hw => H2 w (or_intror Hw))).
  Qed.

  Variable dec : forall x y : K, {x = y} + {x <> y}.

  Lemma lk_some (l : list (K * X)) k v :
    assoc_lookup dec k l = Some v -> maps_to l k v.
  Proof.
    induction l as [|[k' v'] l IH]; simpl; intro H.
    - discriminate H.
    - destruct (dec k k') as [e|n].
      + injection H as H. subst k' v'. exists [], l. split.
        * reflexivity.
        * intros w Hw. exact Hw.
      + destruct (IH H) as (l1 & l2 & E & Hn). subst l.
        exists ((k', v') :: l1), l2. split.
        * reflexivity.
        * intros w [Hw|Hw].
          -- apply n. congruence.
          -- exact (Hn w Hw).
  Qed.

  Lemma maps_to_lookup (l : list (K * X)) k v :
    maps_to l k v -> assoc_lookup dec k l = Some v.
  Proof.
    intros (l1 & l2 & E & Hn). subst l.
    induction l1 as [|[k' v'] l1 IH]; simpl.
    - destruct (dec k k) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
    - destruct (dec k k') as [e|n].
      + exfalso. subst k'. apply (Hn v'). left. reflexivity.
      + apply IH. intros w Hw. apply (Hn w). right. exact Hw.
  Qed.

  Lemma lk_none (l : list (K * X)) k :
    assoc_lookup dec k l = None -> no_key l k.
  Proof.
    induction l as [|[k' v'] l IH]; simpl; intros H w Hw.
    - exact Hw.
    - destruct (dec k k') as [e|n]; [discriminate H|].
      destruct Hw as [Hw|Hw].
      + apply n. congruence.
      + exact (IH H w Hw).
  Qed.

  Lemma no_key_lookup (l : list (K * X)) k :
    no_key l k -> assoc_lookup dec k l = None.
  Proof.
    intro Hn. destruct (assoc_lookup dec k l) as [v|] eqn:E; [|reflexivity].
    exfalso. apply lk_some in E. exact (maps_to_no_key l k v E Hn).
  Qed.

  Lemma has_key_lookup (l : list (K * X)) k :
    has_key l k -> exists v, assoc_lookup dec k l = Some v.
  Proof.
    intros [v Hv]. destruct (assoc_lookup dec k l) as [v'|] eqn:E.
    - exists v'. reflexivity.
    - apply lk_none in E. destruct (E v Hv).
  Qed.

End AssocFacts.

Arguments maps_to_in {K X} l k v _.
Arguments maps_to_no_key {K X} l k v _ _.
Arguments maps_to_has_key {K X} l k v _.
Arguments maps_to_fun {K X} l k v1 v2 _ _.
Arguments lk_some {K X} dec l k v _.
Arguments maps_to_lookup {K X} dec l k v _.
Arguments lk_none {K X} dec l k _.
Arguments no_key_lookup {K X} dec l k _.
Arguments has_key_lookup {K X} dec l k _.

Lemma assoc_lookup_correct_proof : assoc_lookup_correct.
Proof.
  intros K X dec l k v. split.
  - apply lk_some.
  - apply maps_to_lookup.
Qed.

Lemma maps_to_iff_in_proof : maps_to_iff_in.
Proof.
  intros K X dec l k v Ha. split.
  - apply maps_to_in.
  - intro Hin.
    destruct (has_key_lookup dec l k (ex_intro _ v Hin)) as [v' E].
    apply lk_some in E.
    rewrite (Ha k v v' Hin (maps_to_in l k v' E)). exact E.
Qed.

Lemma mem_true (X : Type) (dec : forall x y : X, {x = y} + {x <> y}) x l :
  mem_dec dec x l = true -> In x l.
Proof.
  induction l as [|y l IH]; simpl; intro H.
  - discriminate H.
  - destruct (dec x y) as [e|n]; [left; congruence | right; exact (IH H)].
Qed.

Lemma mem_false (X : Type) (dec : forall x y : X, {x = y} + {x <> y}) x l :
  mem_dec dec x l = false -> ~ In x l.
Proof.
  induction l as [|y l IH]; simpl; intros H Hin.
  - exact Hin.
  - destruct (dec x y) as [e|n]; [discriminate H|].
    destruct Hin as [Hin|Hin]; [apply n; congruence | exact (IH H Hin)].
Qed.

Lemma len_app (A : Type) (l l' : list A) :
  length (l ++ l') = length l + length l'.
Proof.
  induction l as [|a l IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma snoc_app (A : Type) (l : list A) a l' : (l ++ [a]) ++ l' = l ++ a :: l'.
Proof.
  rewrite <- app_assoc. reflexivity.
Qed.

Lemma len_snoc (A : Type) (l : list A) a : length (l ++ [a]) = S (length l).
Proof.
  induction l as [|b l IH]; simpl; [reflexivity | rewrite IH; reflexivity].
Qed.

(* The symbol lookup of the signature piece is this file's lookup. *)
Lemma sig_lookup_assoc (Ty Sym : Type)
    (dec : forall x y : Sym, {x = y} + {x <> y}) (S : base_sig Ty Sym) f :
  sig_lookup dec S f = assoc_lookup dec f (sig_syms S).
Proof.
  unfold sig_lookup. induction (sig_syms S) as [|[g d] es IH]; simpl.
  - reflexivity.
  - destruct (dec f g); [reflexivity | exact IH].
Qed.

Lemma sort_eqb_refl (Ty En : Type) (Td : forall x y : Ty, {x = y} + {x <> y})
    (Ed : forall x y : En, {x = y} + {x <> y}) (s : sort Ty En) :
  sort_eqb Td Ed s s = true.
Proof.
  destruct s as [a|a]; unfold sort_eqb.
  - destruct (Td a a) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
  - destruct (Ed a a) as [_|n]; [reflexivity | exfalso; apply n; reflexivity].
Qed.

Lemma sort_eqb_true (Ty En : Type) (Td : forall x y : Ty, {x = y} + {x <> y})
    (Ed : forall x y : En, {x = y} + {x <> y}) (s1 s2 : sort Ty En) :
  sort_eqb Td Ed s1 s2 = true -> s1 = s2.
Proof.
  destruct s1 as [a|a]; destruct s2 as [b|b]; unfold sort_eqb; intro H;
    try discriminate H.
  - destruct (Td a b); [congruence | discriminate H].
  - destruct (Ed a b); [congruence | discriminate H].
Qed.

Lemma sort_eqb_neq (Ty En : Type) (Td : forall x y : Ty, {x = y} + {x <> y})
    (Ed : forall x y : En, {x = y} + {x <> y}) (s1 s2 : sort Ty En) :
  s1 <> s2 -> sort_eqb Td Ed s1 s2 = false.
Proof.
  intro Hn. destruct (sort_eqb Td Ed s1 s2) eqn:E; [|reflexivity].
  exfalso. apply Hn. exact (sort_eqb_true Ty En Td Ed s1 s2 E).
Qed.

(* ------------------------------------------------------------------ *)
(* A term has at most one sort. No equality test, no induction: the    *)
(* sort is read off the declaration of what stands at the top.         *)
(* ------------------------------------------------------------------ *)

Lemma has_sort_unique_proof : has_sort_unique.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls obj_test D ctxt ctxe t s1 s2 H1 H2.
  inversion H1; subst; inversion H2; subst;
    repeat match goal with
    | Ha : maps_to ?l ?k _, Hb : no_key ?l ?k |- _ =>
        exfalso; exact (maps_to_no_key _ _ _ Ha Hb)
    | Ha : maps_to ?l ?k ?v1, Hb : maps_to ?l ?k ?v2 |- _ =>
        generalize (maps_to_fun l k v1 v2 Ha Hb); clear Hb; intro
    end;
    congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* The function against the two relations.                             *)
(* ------------------------------------------------------------------ *)

Create HintDb ttdb.
#[local] Hint Constructors has_sort first_fault : ttdb.
#[local] Hint Resolve maps_to_has_key : ttdb.

Section Main.

  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Gen Sk Cls.
  Variable ctxt : list (V * Ty).
  Variable ctxe : list (V * En).
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (sort Ty En).
  Local Abbreviation TR := (type_result V Ty En Sym Fk Att Gen Sk Obj Cls).
  Local Abbreviation tt :=
    (term_type obj_test D ctxt ctxe V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation HS := (has_sort obj_test D ctxt ctxe).
  Local Abbreviation FF := (first_fault obj_test D ctxt ctxe).
  Local Abbreviation cd := (check_declared D Ty_eq_dec En_eq_dec).
  Local Abbreviation seqb := (sort_eqb Ty_eq_dec En_eq_dec).

  (* The last step. *)
  Lemma cd_cases_ty (t : tm) ty :
    (sort_declared D (s_ty ty) /\ cd t (s_ty ty) = type_ok (s_ty ty))
    \/ (~ sort_declared D (s_ty ty)
        /\ cd t (s_ty ty) = type_bad t (tr_result_type_undeclared ty)).
  Proof.
    unfold check_declared.
    destruct (mem_dec Ty_eq_dec ty (sig_sorts (td_sig D))) eqn:E;
      [left | right]; split; try reflexivity.
    - exact (mem_true _ _ _ _ E).
    - exact (mem_false _ _ _ _ E).
  Qed.

  Lemma cd_cases_en (t : tm) en :
    (sort_declared D (s_en en) /\ cd t (s_en en) = type_ok (s_en en))
    \/ (~ sort_declared D (s_en en)
        /\ cd t (s_en en) = type_bad t (tr_result_entity_undeclared en)).
  Proof.
    unfold check_declared.
    destruct (mem_dec En_eq_dec en (td_ens D)) eqn:E;
      [left | right]; split; try reflexivity.
    - exact (mem_true _ _ _ _ E).
    - exact (mem_false _ _ _ _ E).
  Qed.

  Lemma cd_ok_ty (t : tm) ty :
    sort_declared D (s_ty ty) -> cd t (s_ty ty) = type_ok (s_ty ty).
  Proof.
    intro H. destruct (cd_cases_ty t ty) as [[_ E]|[Hn _]];
      [exact E | destruct (Hn H)].
  Qed.

  Lemma cd_ok_en (t : tm) en :
    sort_declared D (s_en en) -> cd t (s_en en) = type_ok (s_en en).
  Proof.
    intro H. destruct (cd_cases_en t en) as [[_ E]|[Hn _]];
      [exact E | destruct (Hn H)].
  Qed.

  Lemma cd_bad_ty (t : tm) ty :
    ~ sort_declared D (s_ty ty) ->
    cd t (s_ty ty) = type_bad t (tr_result_type_undeclared ty).
  Proof.
    intro H. destruct (cd_cases_ty t ty) as [[Hd _]|[_ E]];
      [destruct (H Hd) | exact E].
  Qed.

  Lemma cd_bad_en (t : tm) en :
    ~ sort_declared D (s_en en) ->
    cd t (s_en en) = type_bad t (tr_result_entity_undeclared en).
  Proof.
    intro H. destruct (cd_cases_en t en) as [[Hd _]|[_ E]];
      [destruct (H Hd) | exact E].
  Qed.

  (* The loop over the arguments of a symbol term, given a name. Same
     text as the inner fix of term_type. *)
  Definition check_args (t : tm) (f : Sym) (cod : Ty) :=
    fix check_args (i : nat) (us : list tm) (ds : list Ty)
        {struct us} : TR :=
      match us, ds with
      | u :: us', d :: ds' =>
          match tt u with
          | type_bad w r => type_bad w r
          | type_ok s =>
              if seqb s (s_ty d) then check_args (S i) us' ds'
              else type_bad t (tr_sym_arg_sort f i s d)
          end
      | _, _ => cd t (s_ty cod)
      end.

  Lemma tt_sym_eq f args :
    tt (t_sym f args) =
    match assoc_lookup Sym_eq_dec f (sig_syms (td_sig D)) with
    | None => type_bad (t_sym f args) (tr_sym_undeclared f)
    | Some (dom, cod) =>
        if Nat.eqb (length dom) (length args)
        then check_args (t_sym f args) f cod 0 args dom
        else type_bad (t_sym f args)
                      (tr_sym_arity f (length args) (length dom))
    end.
  Proof.
    rewrite <- sig_lookup_assoc. reflexivity.
  Qed.

  Lemma check_args_nil t f cod i ds :
    check_args t f cod i [] ds = cd t (s_ty cod).
  Proof. reflexivity. Qed.

  Lemma check_args_cons t f cod i u us d ds :
    check_args t f cod i (u :: us) (d :: ds) =
    match tt u with
    | type_bad w r => type_bad w r
    | type_ok s =>
        if seqb s (s_ty d) then check_args t f cod (S i) us ds
        else type_bad t (tr_sym_arg_sort f i s d)
    end.
  Proof. reflexivity. Qed.

  #[local] Arguments check_declared : simpl never.
  #[local] Arguments sort_eqb : simpl never.

  (* ---------------------------------------------------------------- *)
  (* Soundness: the answer of the function is allowed by the rules.    *)
  (* ---------------------------------------------------------------- *)

  Definition res_ok (t : tm) (r : TR) : Prop :=
    match r with
    | type_ok s => HS t s
    | type_bad w why => FF t w why
    end.

  Ltac conv :=
    repeat match goal with
    | H : assoc_lookup _ _ _ = Some _ |- _ => apply lk_some in H
    | H : assoc_lookup _ _ _ = None |- _ => apply lk_none in H
    end.

  Ltac cdcase :=
    match goal with
    | |- context [check_declared _ _ _ ?t (s_ty ?ty)] =>
        destruct (cd_cases_ty t ty) as [[? ->]|[? ->]]
    | |- context [check_declared _ _ _ ?t (s_en ?en)] =>
        destruct (cd_cases_en t en) as [[? ->]|[? ->]]
    end.

  Ltac fin := simpl; solve [eauto with ttdb].

  Lemma check_args_sound f cod :
    forall us a0 d0 ds,
      (forall u, In u us -> res_ok u (tt u)) ->
      length us = length ds ->
      Forall2 (fun u d => HS u (s_ty d)) a0 d0 ->
      maps_to (sig_syms (td_sig D)) f (d0 ++ ds, cod) ->
      res_ok (t_sym f (a0 ++ us))
             (check_args (t_sym f (a0 ++ us)) f cod (length a0) us ds).
  Proof.
    induction us as [|u us IH]; intros a0 d0 ds Hs Hl HF Hm.
    - destruct ds as [|d ds]; [|discriminate Hl].
      rewrite check_args_nil. rewrite app_nil_r in *.
      cdcase; simpl.
      + eapply hs_sym; eauto.
      + eapply ff_sym_result; eauto.
    - destruct ds as [|d ds]; [discriminate Hl|].
      injection Hl as Hl.
      assert (length (d0 ++ d :: ds) = length (a0 ++ u :: us)) as Hlen.
      { rewrite !len_app. simpl. rewrite Hl.
        rewrite (Forall2_length HF). reflexivity. }
      rewrite check_args_cons.
      pose proof (Hs u (or_introl eq_refl)) as Hu.
      destruct (tt u) as [s|w r] eqn:Eu; simpl in Hu.
      + destruct (seqb s (s_ty d)) eqn:Es.
        * apply sort_eqb_true in Es. subst s.
          specialize (IH (a0 ++ [u]) (d0 ++ [d]) ds).
          rewrite !snoc_app, len_snoc in IH.
          apply IH.
          -- intros u' Hu'. apply Hs. right. exact Hu'.
          -- exact Hl.
          -- apply Forall2_app; [exact HF|].
             constructor; [exact Hu | constructor].
          -- exact Hm.
        * simpl. eapply ff_sym_arg_sort; eauto.
          intro Hc. subst s. rewrite sort_eqb_refl in Es. discriminate Es.
      + simpl. eapply ff_sym_arg_fault; eauto.
  Qed.

  Theorem term_type_sound : forall t : tm, res_ok t (tt t).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
              (fun t => res_ok t (tt t)) _ _ _ _ _ _ _).
    - (* variable *)
      intro x. simpl.
      destruct (assoc_lookup V_eq_dec x ctxt) as [ty|] eqn:E1;
        destruct (assoc_lookup V_eq_dec x ctxe) as [en|] eqn:E2; conv.
      + fin.
      + cdcase; fin.
      + cdcase; fin.
      + fin.
    - (* typeside symbol *)
      intros f args HF. rewrite tt_sym_eq.
      destruct (assoc_lookup Sym_eq_dec f (sig_syms (td_sig D)))
        as [[dom cod]|] eqn:E; conv.
      + destruct (Nat.eqb (length dom) (length args)) eqn:EL.
        * apply Nat.eqb_eq in EL.
          apply (check_args_sound f cod args [] [] dom).
          -- apply Forall_forall. exact HF.
          -- symmetry. exact EL.
          -- constructor.
          -- exact E.
        * apply Nat.eqb_neq in EL. fin.
      + fin.
    - (* attribute *)
      intros a arg IH. simpl.
      destruct (assoc_lookup Att_eq_dec a (td_atts D)) as [[en ty]|] eqn:E;
        conv.
      + destruct (tt arg) as [s|w r] eqn:Ea; simpl in IH.
        * destruct (seqb s (s_en en)) eqn:Es.
          -- apply sort_eqb_true in Es. subst s. cdcase; fin.
          -- assert (s <> s_en en) as Hne.
             { intro Hc. subst s. rewrite sort_eqb_refl in Es.
               discriminate Es. }
             fin.
        * fin.
      + fin.
    - (* foreign key *)
      intros k arg IH. simpl.
      destruct (tt arg) as [[ty|en]|w r] eqn:Ea; simpl in IH.
      + fin.
      + destruct (assoc_lookup Fk_eq_dec k (td_fks D)) as [[en1 en2]|] eqn:E;
          conv.
        * destruct (En_eq_dec en en1) as [e|n].
          -- subst en1. cdcase; fin.
          -- fin.
        * fin.
      + fin.
    - (* generator *)
      intro g. simpl.
      destruct (assoc_lookup Gen_eq_dec g (td_gens D)) as [en|] eqn:E; conv.
      + cdcase; fin.
      + fin.
    - (* labelled null *)
      intro s. simpl.
      destruct (assoc_lookup Sk_eq_dec s (td_sks D)) as [ty|] eqn:E; conv.
      + cdcase; fin.
      + fin.
    - (* external value *)
      intros o ty. simpl.
      destruct (assoc_lookup Ty_eq_dec ty (td_java_tys D)) as [c|] eqn:E;
        conv.
      + destruct (obj_test c o) eqn:Eo.
        * cdcase; fin.
        * fin.
        * fin.
      + fin.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Completeness: what the rules allow is what the function answers.  *)
  (* ---------------------------------------------------------------- *)

  Ltac rw :=
    repeat first
      [ match goal with
        | H : maps_to ?l ?k ?v |- context [assoc_lookup ?dec ?k ?l] =>
            rewrite (maps_to_lookup dec l k v H)
        | H : no_key ?l ?k |- context [assoc_lookup ?dec ?k ?l] =>
            rewrite (no_key_lookup dec l k H)
        | H : has_key ?l ?k |- context [assoc_lookup ?dec ?k ?l] =>
            destruct (has_key_lookup dec l k H) as [? ->]
        | H : obj_test ?c ?o = _ |- context [obj_test ?c ?o] => rewrite H
        | H : tt ?u = _ |- context [tt ?u] => rewrite H
        end
      | rewrite cd_ok_ty by assumption
      | rewrite cd_ok_en by assumption
      | rewrite cd_bad_ty by assumption
      | rewrite cd_bad_en by assumption
      | rewrite sort_eqb_refl
      | rewrite sort_eqb_neq by assumption ].

  (* A prefix of arguments that all have the required sorts is passed
     over by the loop. *)
  Lemma check_args_prefix t f cod :
    forall a1 d1,
      Forall2 (fun u d => HS u (s_ty d)) a1 d1 ->
      (forall u, In u a1 -> forall s, HS u s -> tt u = type_ok s) ->
      forall i us ds,
        check_args t f cod i (a1 ++ us) (d1 ++ ds)
        = check_args t f cod (length a1 + i) us ds.
  Proof.
    induction 1 as [|u d a1 d1 Hu HF IH]; intros Hc i us ds.
    - reflexivity.
    - change ((u :: a1) ++ us) with (u :: (a1 ++ us)).
      change ((d :: d1) ++ ds) with (d :: (d1 ++ ds)).
      rewrite check_args_cons.
      rewrite (Hc u (or_introl eq_refl) _ Hu).
      rewrite sort_eqb_refl.
      rewrite IH.
      + simpl. rewrite <- plus_n_Sm. reflexivity.
      + intros u' Hu'. apply Hc. right. exact Hu'.
  Qed.

  Definition complete (t : tm) : Prop :=
    (forall s, HS t s -> tt t = type_ok s)
    /\ (forall w r, FF t w r -> tt t = type_bad w r).

  Theorem term_type_complete : forall t : tm, complete t.
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj complete
              _ _ _ _ _ _ _).
    - (* variable *)
      intro x. split.
      + intros s H. inversion H; subst; simpl; rw; reflexivity.
      + intros w r H. inversion H; subst; simpl; rw; reflexivity.
    - (* typeside symbol *)
      intros f args HF.
      assert (forall u, In u args -> complete u) as HC.
      { apply Forall_forall. exact HF. }
      clear HF. split.
      + intros s H. inversion H; subst.
        rewrite tt_sym_eq. rw.
        match goal with
        | HF2 : Forall2 _ args ?dom |- _ =>
            rewrite <- (Forall2_length HF2), Nat.eqb_refl;
            pose proof (check_args_prefix (t_sym f args) f cod args dom HF2
                          (fun u Hu => proj1 (HC u Hu)) 0 [] []) as HP
        end.
        rewrite !app_nil_r in HP. rewrite HP, check_args_nil.
        rw. reflexivity.
      + intros w r H. inversion H; subst; rewrite tt_sym_eq; rw.
        * (* not declared *)
          reflexivity.
        * (* wrong number of arguments *)
          match goal with
          | Hn : length _ <> length _ |- _ =>
              apply Nat.eqb_neq in Hn; rewrite Hn
          end.
          reflexivity.
        * (* an argument is rejected *)
          match goal with
          | Hl : length _ = length _ |- _ => rewrite Hl, Nat.eqb_refl
          end.
          match goal with
          | HF2 : Forall2 _ ?a1 ?d1 |- _ =>
              rewrite (check_args_prefix _ f cod a1 d1 HF2
                         (fun u' Hu' => proj1 (HC u' (in_or_app _ _ _
                                                        (or_introl Hu')))))
          end.
          rewrite check_args_cons.
          match goal with
          | Hf : FF ?u w r |- _ =>
              rewrite (proj2 (HC u (in_elt u _ _)) w r Hf)
          end.
          reflexivity.
        * (* an argument has the wrong sort *)
          match goal with
          | Hl : length _ = length _ |- _ => rewrite Hl, Nat.eqb_refl
          end.
          match goal with
          | HF2 : Forall2 _ ?a1 ?d1 |- _ =>
              rewrite (check_args_prefix _ f cod a1 d1 HF2
                         (fun u' Hu' => proj1 (HC u' (in_or_app _ _ _
                                                        (or_introl Hu')))))
          end.
          rewrite check_args_cons.
          match goal with
          | Hh : HS ?u ?s0, Hne : ?s0 <> _ |- _ =>
              rewrite (proj1 (HC u (in_elt u _ _)) s0 Hh);
              rewrite (sort_eqb_neq _ _ _ _ _ _ Hne)
          end.
          rewrite <- plus_n_O. reflexivity.
        * (* the result type is not declared *)
          match goal with
          | HF2 : Forall2 _ args ?dom |- _ =>
              rewrite <- (Forall2_length HF2), Nat.eqb_refl;
              pose proof (check_args_prefix (t_sym f args) f cod args dom HF2
                            (fun u Hu => proj1 (HC u Hu)) 0 [] []) as HP
          end.
          rewrite !app_nil_r in HP. rewrite HP, check_args_nil.
          rw. reflexivity.
    - (* attribute *)
      intros a arg [IH1 IH2]. split.
      + intros s H. inversion H; subst.
        repeat match goal with
        | Hh : HS arg _ |- _ => apply IH1 in Hh
        end.
        simpl; rw; reflexivity.
      + intros w r H. inversion H; subst;
          repeat match goal with
          | Hh : HS arg _ |- _ => apply IH1 in Hh
          | Hf : FF arg _ _ |- _ => apply IH2 in Hf
          end;
          simpl; rw; reflexivity.
    - (* foreign key *)
      intros k arg [IH1 IH2]. split.
      + intros s H. inversion H; subst.
        repeat match goal with
        | Hh : HS arg _ |- _ => apply IH1 in Hh
        end.
        simpl; rw.
        destruct (En_eq_dec en1 en1) as [_|n];
          [rw; reflexivity | exfalso; apply n; reflexivity].
      + intros w r H. inversion H; subst;
          repeat match goal with
          | Hh : HS arg _ |- _ => apply IH1 in Hh
          | Hf : FF arg _ _ |- _ => apply IH2 in Hf
          end;
          simpl; rw; try reflexivity;
          match goal with
          | |- context [En_eq_dec ?x ?y] =>
              destruct (En_eq_dec x y) as [e|n];
                [ try (exfalso; congruence) | try (exfalso; congruence) ]
          end; rw; reflexivity.
    - (* generator *)
      intro g. split.
      + intros s H. inversion H; subst; simpl; rw; reflexivity.
      + intros w r H. inversion H; subst; simpl; rw; reflexivity.
    - (* labelled null *)
      intro s0. split.
      + intros s H. inversion H; subst; simpl; rw; reflexivity.
      + intros w r H. inversion H; subst; simpl; rw; reflexivity.
    - (* external value *)
      intros o ty. split.
      + intros s H. inversion H; subst; simpl; rw; reflexivity.
      + intros w r H. inversion H; subst; simpl; rw; reflexivity.
  Qed.

  Lemma term_type_correct_sec (t : tm) (s : srt) :
    tt t = type_ok s <-> HS t s.
  Proof.
    split.
    - intro E. pose proof (term_type_sound t) as H. rewrite E in H. exact H.
    - apply (proj1 (term_type_complete t)).
  Qed.

  Lemma term_type_first_fault_sec (t w : tm) r :
    tt t = type_bad w r <-> FF t w r.
  Proof.
    split.
    - intro E. pose proof (term_type_sound t) as H. rewrite E in H. exact H.
    - apply (proj2 (term_type_complete t)).
  Qed.

End Main.

Lemma term_type_correct_proof : term_type_correct.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls obj_test D ctxt ctxe
         Vd Tyd End_ Symd Fkd Attd Gend Skd t s.
  apply term_type_correct_sec.
Qed.

Lemma term_type_first_fault_proof : term_type_first_fault.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj Cls obj_test D ctxt ctxe
         Vd Tyd End_ Symd Fkd Attd Gend Skd t w r.
  apply term_type_first_fault_sec.
Qed.
