(* Proofs for piece rel-sigma-eds. Statements: Spec/rel_sigma_eds.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Status: see the comment at the end of this file for what is not yet proved. *)

From Stdlib Require Import List Bool Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_mapping Spec.base_translate Spec.rel_sigma_eds.
From CqlCoq Require Import Proofs.base_term_type Proofs.base_term
  Proofs.base_translate.

(* ------------------------------------------------------------------ *)
(* Dedup helpers: generic over the equality test eqb.                  *)
(* ------------------------------------------------------------------ *)

Section Dedup.

  Variable A : Type.
  Variable eqb : A -> A -> bool.

  (* Every element of l is not eqb-related to any later element. *)
  Fixpoint EF (l : list A) : Prop :=
    match l with
    | [] => True
    | x :: l' => (forall y, In y l' -> eqb x y = false) /\ EF l'
    end.

  Lemma filter_id_dd (p : A -> bool) (l : list A) :
    (forall y, In y l -> p y = true) -> filter p l = l.
  Proof.
    induction l as [|x l IH]; intros H; simpl.
    - reflexivity.
    - rewrite (H x (or_introl eq_refl)). simpl. f_equal.
      apply IH. intros y Hy. apply H. right. exact Hy.
  Qed.

  Lemma EF_filter_dd (p : A -> bool) (l : list A) : EF l -> EF (filter p l).
  Proof.
    induction l as [|x l IH]; intros H; simpl in *.
    - exact I.
    - destruct H as [Hx HE].
      destruct (p x) eqn:Hp; simpl.
      + split.
        * intros y Hy. apply Hx. apply filter_In in Hy. exact (proj1 Hy).
        * apply IH. exact HE.
      + apply IH. exact HE.
  Qed.

  Lemma EF_dedup_by (l : list A) : EF (dedup_by eqb l).
  Proof.
    induction l as [|x l IH]; simpl.
    - exact I.
    - split.
      + intros y Hy. apply filter_In in Hy. destruct Hy as [_ Hy].
        apply Bool.negb_true_iff. exact Hy.
      + apply EF_filter_dd. exact IH.
  Qed.

  Lemma dedup_by_EF_id (l : list A) : EF l -> dedup_by eqb l = l.
  Proof.
    induction l as [|x l IH]; intros H; simpl in *.
    - reflexivity.
    - destruct H as [Hx HE].
      rewrite (IH HE). f_equal.
      apply filter_id_dd. intros y Hy. simpl.
      apply Bool.negb_true_iff. exact (Hx y Hy).
  Qed.

  Lemma dedup_by_idem_dd (l : list A) :
    dedup_by eqb (dedup_by eqb l) = dedup_by eqb l.
  Proof. apply dedup_by_EF_id. apply EF_dedup_by. Qed.

End Dedup.

Lemma dedup_keys_idem_dd {K X : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) :
  dedup_keys K_eq_dec (dedup_keys K_eq_dec l) = dedup_keys K_eq_dec l.
Proof.
  unfold dedup_keys. apply dedup_by_idem_dd.
Qed.

(* ------------------------------------------------------------------ *)
(* Facts about the Sigma and constructor definitions.                  *)
(* ------------------------------------------------------------------ *)

Section Sig.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable des0 : V -> V.

  (* The output of the data constructor of ED is already normal: copying
     it again changes nothing (for unique = false). *)
  Lemma ed_sigma_unique_false_dd (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (x : ed V Ty En1 Sym Fk1 Att1 Obj) (y : ed V Ty En2 Sym Fk2 Att2 Obj) :
    ed_unique x = false ->
    ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y ->
    ed_unique y = false /\
    ed_copy V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      (ed_as y) (ed_es y) (ed_awh y) (ed_ewh y) false = y.
  Proof.
    intros Hu H. unfold ed_sigma in H.
    destruct (ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_as x)))
      as [as0|e1] eqn:E1.
    2: { try rewrite E1 in H. simpl in H. discriminate. }
    try rewrite E1 in H. simpl in H.
    destruct (ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_es x)))
      as [es0|e2] eqn:E2.
    2: { try rewrite E2 in H. simpl in H. discriminate. }
    try rewrite E2 in H. simpl in H.
    destruct (eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_awh x))
      as [awh0|e3] eqn:E3.
    2: { try rewrite E3 in H. simpl in H. discriminate. }
    try rewrite E3 in H. simpl in H.
    destruct (eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_ewh x))
      as [ewh0|e4] eqn:E4.
    2: { try rewrite E4 in H. simpl in H. discriminate. }
    try rewrite E4 in H. simpl in H.
    unfold ed_make in H. rewrite Hu in H. simpl in H.
    injection H as Hy. subst y.
    split.
    - reflexivity.
    - unfold ed_copy. simpl.
      rewrite !dedup_keys_idem_dd, !dedup_by_idem_dd. reflexivity.
  Qed.

  (* Sigma on a list of EDs: the outputs are copies of themselves when the
     inputs are not unique. *)
  Lemma eds_sigma_unique_false_dd (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
    forall (l : list (ed V Ty En1 Sym Fk1 Att1 Obj)) ys,
      Forall (fun x => ed_unique x = false) l ->
      eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Fk2_eq_dec Att2_eq_dec Obj_eq_dec M l = inl ys ->
      Forall (fun y => ed_unique y = false) ys /\
      Forall (fun y => ed_copy V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                Att2_eq_dec Obj_eq_dec (ed_as y) (ed_es y) (ed_awh y)
                (ed_ewh y) false = y) ys.
  Proof.
    induction l as [|x l IH]; intros ys Hf H.
    - simpl in H. injection H as <-. split; constructor.
    - inversion Hf as [|x' l' Hx Hl]; subst.
      simpl in H.
      destruct (ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x)
        as [y|e] eqn:Hs.
      2: { try rewrite Hs in H. simpl in H. discriminate. }
      try rewrite Hs in H. simpl in H.
      destruct (eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M l)
        as [ys'|e'] eqn:Hl'.
      2: { try rewrite Hl' in H. simpl in H. discriminate. }
      try rewrite Hl' in H. simpl in H. injection H as <-.
      destruct (ed_sigma_unique_false_dd M x y Hx Hs) as [Hu Hc].
      destruct (IH ys' Hl eq_refl) as [Hu' Hc'].
      split; constructor; assumption.
  Qed.

  (* The one-step unfolding of desugar. *)
  Lemma desugar_cons_dd (y : ed V Ty En2 Sym Fk2 Att2 Obj)
      (ys : list (ed V Ty En2 Sym Fk2 Att2 Obj)) :
    desugar V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      des0 (y :: ys)
    = ed_copy V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
        (ed_as y) (ed_es y) (ed_awh y) (ed_ewh y) false
      :: (if ed_unique y
          then [uniqueness V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec Obj_eq_dec des0 y]
          else [])
      ++ desugar V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
           Obj_eq_dec des0 ys.
  Proof. unfold desugar. reflexivity. Qed.

  (* desugar is the identity on lists of normal, non-unique EDs. *)
  Lemma desugar_id_dd (ys : list (ed V Ty En2 Sym Fk2 Att2 Obj)) :
    Forall (fun y => ed_unique y = false) ys ->
    Forall (fun y => ed_copy V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec (ed_as y) (ed_es y) (ed_awh y)
              (ed_ewh y) false = y) ys ->
    desugar V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      des0 ys = ys.
  Proof.
    induction ys as [|y ys IH]; intros Hu Hc.
    - reflexivity.
    - inversion Hu as [|y' ys' Hy Hu']; subst.
      inversion Hc as [|y'' ys'' Hcy Hc']; subst.
      rewrite desugar_cons_dd, Hy, Hcy. simpl.
      rewrite IH by assumption. reflexivity.
  Qed.

  (* The EDs sigma gives for constraints built with unique = false are
     exactly what the rebuild produces. *)
  Lemma constraints_sigma_desugared_dd (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : constraints V Ty En1 Sym Fk1 Att1 Obj)
      (D : constraints V Ty En2 Sym Fk2 Att2 Obj) :
    Forall (fun x => ed_unique x = false) (cs_eds C) ->
    constraints_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0 M C = scs_ok D ->
    eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M (cs_eds C)
    = inl (cs_eds D).
  Proof.
    intros Hf HD. unfold constraints_sigma in HD.
    destruct (eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M (cs_eds C))
      as [ys|e] eqn:Hl.
    - try rewrite Hl in HD. injection HD as <-.
      destruct (eds_sigma_unique_false_dd M (cs_eds C) ys Hf Hl) as [Hu Hc].
      f_equal. unfold constraints_make. simpl.
      symmetry. apply desugar_id_dd; assumption.
    - try rewrite Hl in HD. discriminate.
  Qed.

  (* Sigma on constraints, as an existence of an answer. *)
  Lemma eds_sigma_inl_iff_dd (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) :
    forall (l : list (ed V Ty En1 Sym Fk1 Att1 Obj)),
      (exists ys, eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M l = inl ys)
      <->
      Forall (fun x => exists y,
                ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x
                = sge_ok y) l.
  Proof.
    induction l as [|x l IH]; split.
    - intros _. constructor.
    - intros _. exists []. reflexivity.
    - intros [ys H]. simpl in H.
      destruct (ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                  Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x)
        as [y|e] eqn:Hs.
      + try rewrite Hs in H. simpl in H.
        destruct (eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                    Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M l)
          as [ys'|e'] eqn:Hl.
        * constructor.
          -- exists y. exact Hs.
          -- apply IH. exists ys'. reflexivity.
        * try rewrite Hl in H. simpl in H. discriminate.
      + try rewrite Hs in H. simpl in H. discriminate.
    - intros HF. inversion HF as [|x' l' Hx Hl]; subst.
      destruct Hx as [y Hy].
      destruct (proj2 (IH) Hl) as [ys' Hys'].
      exists (y :: ys'). simpl. rewrite Hy. rewrite Hys'. reflexivity.
  Qed.

End Sig.

(* ------------------------------------------------------------------ *)
(* The statements.                                                     *)
(* ------------------------------------------------------------------ *)

Lemma desugar_shape_proof : desugar_shape.
Proof.
  unfold desugar_shape.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec des0 l.
  split; [|split].
  - intros y Hy. unfold desugar in Hy. apply in_flat_map in Hy.
    destruct Hy as [x [_ Hy]].
    destruct Hy as [<- | Hy].
    + reflexivity.
    + destruct (ed_unique x); simpl in Hy; [| contradiction].
      destruct Hy as [<- | []]. unfold uniqueness. reflexivity.
  - unfold desugar.
    induction l as [|x l IH]; simpl.
    + reflexivity.
    + destruct (ed_unique x) eqn:Hu; simpl.
      * simpl. rewrite IH. simpl. lia.
      * simpl. rewrite IH. simpl. lia.
  - intros x. unfold uniqueness. reflexivity.
Qed.


(* ------------------------------------------------------------------ *)
(* Tools for ed_sigma_ok_iff and ed_sigma_fields.                      *)
(* ------------------------------------------------------------------ *)

Section GenericTools.

  Lemma Forall2_in_iff {A B : Type} (R : A -> B -> Prop)
      (Hf : forall a b b', R a b -> R a b' -> b = b')
      (l : list A) (r : list B) :
    Forall2 R l r -> forall p, In p r <-> exists q, In q l /\ R q p.
  Proof.
    intros H. induction H as [|a b l r Hab H IH]; intros p; simpl.
    - split; [intros []|intros [q [[] _]]].
    - split.
      + intros [<-|Hp].
        * exists a. split; [left; reflexivity | exact Hab].
        * apply IH in Hp. destruct Hp as [q [Hq Rq]].
          exists q. split; [right; exact Hq | exact Rq].
      + intros [q [[<-|Hq] Rq]].
        * left. exact (Hf _ _ _ Hab Rq).
        * right. apply IH. exists q. split; assumption.
  Qed.

  Lemma assoc_lookup_in_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (m : list (K * X)) k v :
    assoc_lookup dec k m = Some v -> In (k, v) m.
  Proof.
    induction m as [|[k0 v0] m IH]; simpl; intros H.
    - discriminate.
    - destruct (dec k k0) as [->|n].
      + injection H as <-. left. reflexivity.
      + right. apply IH. exact H.
  Qed.

  Lemma assoc_lookup_nodup_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (m : list (K * X)) k v :
    NoDup (map fst m) -> In (k, v) m -> assoc_lookup dec k m = Some v.
  Proof.
    induction m as [|[k0 v0] m IH]; simpl; intros Hn Hin.
    - destruct Hin.
    - apply NoDup_cons_iff in Hn. destruct Hn as [Hn1 Hn2].
      destruct (dec k k0) as [->|n].
      + destruct Hin as [Hin|Hin].
        * injection Hin as <-. reflexivity.
        * exfalso. apply Hn1. apply in_map_iff. exists (k0, v). split; [reflexivity|exact Hin].
      + destruct Hin as [Hin|Hin].
        * injection Hin as H1 H2. exfalso. apply n. symmetry. exact H1.
        * apply IH; assumption.
  Qed.

  Lemma lookup_filter_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (p : K * X -> bool)
      (m : list (K * X)) k :
    (forall y, In y m -> fst y = k -> p y = true) ->
    assoc_lookup dec k (filter p m) = assoc_lookup dec k m.
  Proof.
    induction m as [|[k0 v0] m IH]; simpl; intros H.
    - reflexivity.
    - destruct (p (k0, v0)) eqn:Hp; simpl.
      + destruct (dec k k0); [reflexivity|].
        apply IH. intros y Hy. apply H. right. exact Hy.
      + destruct (dec k k0) as [->|n].
        * rewrite (H (k0, v0) (or_introl eq_refl) eq_refl) in Hp. discriminate.
        * apply IH. intros y Hy. apply H. right. exact Hy.
  Qed.

  Lemma lookup_dedup_keys_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k :
    assoc_lookup dec k (dedup_keys dec l) = assoc_lookup dec k l.
  Proof.
    induction l as [|[k0 v0] l IH]; [reflexivity|].
    unfold dedup_keys in *. simpl.
    destruct (dec k k0) as [->|n]; [reflexivity|].
    rewrite lookup_filter_dd.
    - exact IH.
    - intros y Hy Hk. simpl. destruct (dec k0 (fst y)) as [e|ne]; [|reflexivity].
      exfalso. apply n. rewrite <- Hk. symmetry. exact e.
  Qed.

  Lemma EF_keys_nodup_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) :
    EF _ (fun p q => if dec (fst p) (fst q) then true else false) l ->
    NoDup (map fst l).
  Proof.
    induction l as [|x l IH]; simpl; intros H.
    - constructor.
    - destruct H as [Hx HE]. constructor.
      + intros Hin. apply in_map_iff in Hin. destruct Hin as [y [Hy Hy']].
        specialize (Hx y Hy'). destruct (dec (fst x) (fst y)) as [|n].
        * discriminate.
        * apply n. symmetry. exact Hy.
      + apply IH. exact HE.
  Qed.

  Lemma dedup_keys_nodup_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) :
    NoDup (map fst (dedup_keys dec l)).
  Proof.
    apply (EF_keys_nodup_dd dec). unfold dedup_keys. apply EF_dedup_by.
  Qed.

  (* In an entry list cut to one entry per key = first entry counts. *)
  Lemma in_dedup_keys_iff_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
    In (k, v) (dedup_keys dec l) <-> assoc_lookup dec k l = Some v.
  Proof.
    rewrite <- (lookup_dedup_keys_dd dec l k). split.
    - intros H. apply assoc_lookup_nodup_dd; [apply dedup_keys_nodup_dd | exact H].
    - apply assoc_lookup_in_dd.
  Qed.

  Lemma maps_to_lookup_dd {K X : Type}
      (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) k v :
    maps_to l k v <-> assoc_lookup dec k l = Some v.
  Proof.
    split; intros H.
    - exact (proj2 (assoc_lookup_correct_proof K X dec l k v) H).
    - exact (proj1 (assoc_lookup_correct_proof K X dec l k v) H).
  Qed.

  Lemma NoDup_of_EF_dd {A : Type} (eqb : A -> A -> bool) (l : list A) :
    (forall x, eqb x x = true) -> EF A eqb l -> NoDup l.
  Proof.
    intros Hr. induction l as [|x l IH]; simpl; intros H.
    - constructor.
    - destruct H as [Hx HE]. constructor.
      + intros Hin. specialize (Hx x Hin). rewrite Hr in Hx. discriminate.
      + apply IH. exact HE.
  Qed.

  Lemma in_dedup_by_iff_dd {A : Type} (eqb : A -> A -> bool) (l : list A) y :
    (forall a b, eqb a b = true -> a = b) ->
    In y (dedup_by eqb l) <-> In y l.
  Proof.
    intros Hc. induction l as [|x l IH]; simpl.
    - tauto.
    - split.
      + intros [->|Hy]; [left; reflexivity|]. right.
        apply filter_In in Hy. destruct Hy as [Hy _]. apply IH. exact Hy.
      + intros [->|Hy]; [left; reflexivity|].
        destruct (eqb x y) eqn:E.
        * left. apply Hc in E. exact E.
        * right. apply filter_In. split; [apply IH; exact Hy|].
          simpl. rewrite E. reflexivity.
  Qed.

  Lemma dedup_by_nil_dd {A : Type} (eqb : A -> A -> bool) (l : list A) :
    dedup_by eqb l = [] -> l = [].
  Proof. destruct l; simpl; [reflexivity | discriminate]. Qed.

End GenericTools.

Section PairTools.
  Variables V Ty Sym Fk Att Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Lemma eq_pair_eqb_correct_dd (p q : sch_term V Ty Sym Fk Att Obj * sch_term V Ty Sym Fk Att Obj) :
    eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec p q = true
    <-> p = q.
  Proof.
    unfold eq_pair_eqb. rewrite andb_true_iff.
    rewrite (term_eqb_correct_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec empty_set_eq_dec
      empty_set_eq_dec Obj_eq_dec (fst p) (fst q)).
    rewrite (term_eqb_correct_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec empty_set_eq_dec
      empty_set_eq_dec Obj_eq_dec (snd p) (snd q)).
    destruct p as [p1 p2], q as [q1 q2]. simpl. split.
    - intros [-> ->]. reflexivity.
    - intros H. injection H as -> ->. split; reflexivity.
  Qed.

End PairTools.

Section SigmaTools.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Definition ctx_rel (l : list (V * sort Ty En1)) (r : list (V * sort Ty En2)) : Prop :=
    Forall2 (fun p q => fst p = fst q /\
               sort_sigma En1_eq_dec M (snd p) = Some (snd q)) l r.

  Lemma ctx_sigma_rel_dd (l : list (V * sort Ty En1)) r :
    ctx_sigma En1_eq_dec M l = inl r -> ctx_rel l r.
  Proof.
    revert r. induction l as [|[v s] l IH]; intros r H; simpl in H.
    - injection H as <-. constructor.
    - destruct s as [t|en].
      + destruct (ctx_sigma En1_eq_dec M l) as [r'|e] eqn:E; [|discriminate].
        injection H as <-. constructor; [simpl; split; reflexivity | exact (IH _ eq_refl)].
      + destruct (map_en_img En1_eq_dec M en) as [en'|] eqn:Ei; [|discriminate].
        destruct (ctx_sigma En1_eq_dec M l) as [r'|e] eqn:E; [|discriminate].
        injection H as <-. constructor.
        * simpl. split; [reflexivity|]. unfold sort_sigma. rewrite Ei. reflexivity.
        * exact (IH _ eq_refl).
  Qed.

  Lemma ctx_sigma_ok_dd (l : list (V * sort Ty En1)) :
    (exists r, ctx_sigma En1_eq_dec M l = inl r) <->
    (forall v e, In (v, s_en e) l -> exists e', map_en_img En1_eq_dec M e = Some e').
  Proof.
    induction l as [|[v s] l IH]; split.
    - intros _ v e [].
    - intros _. exists []. reflexivity.
    - intros [r H] v0 e Hin. simpl in H.
      destruct s as [t|en].
      + destruct (ctx_sigma En1_eq_dec M l) as [r'|e'] eqn:E; [|discriminate].
        destruct Hin as [Hin|Hin]; [discriminate|].
        refine (proj1 IH _ v0 e Hin). exists r'; first [exact E|reflexivity].
      + destruct (map_en_img En1_eq_dec M en) as [en'|] eqn:Ei; [|discriminate].
        destruct (ctx_sigma En1_eq_dec M l) as [r'|e'] eqn:E; [|discriminate].
        destruct Hin as [Hin|Hin].
        * injection Hin as _ <-. exists en'. exact Ei.
        * refine (proj1 IH _ v0 e Hin). exists r'; first [exact E|reflexivity].
    - intros H. simpl.
      assert (Htl : exists r, ctx_sigma En1_eq_dec M l = inl r).
      { apply (proj2 IH). intros v0 e Hin. exact (H v0 e (or_intror Hin)). }
      destruct Htl as [r' Htl].
      destruct s as [t|en].
      + rewrite Htl. eexists. reflexivity.
      + destruct (H v en (or_introl eq_refl)) as [en' Ei].
        rewrite Ei, Htl. eexists. reflexivity.
  Qed.

  Lemma ctx_rel_lookup_dd (l : list (V * sort Ty En1)) r :
    ctx_rel l r -> forall k,
    assoc_lookup V_eq_dec k r =
      match assoc_lookup V_eq_dec k l with
      | Some s0 => sort_sigma En1_eq_dec M s0
      | None => None
      end.
  Proof.
    intros H k. induction H as [|[v1 s1] [v2 s2] l r [Hv Hs] H IH]; simpl in *.
    - reflexivity.
    - subst v2. destruct (V_eq_dec k v1); [symmetry; exact Hs | exact IH].
  Qed.

  Lemma ctx_rel_nil_dd l r : ctx_rel l r -> (r = [] <-> l = []).
  Proof.
    intros H. inversion H; subst; split; intros E; try reflexivity; discriminate.
  Qed.

  Definition eqs_rel (l : list (sch_term V Ty Sym Fk1 Att1 Obj * sch_term V Ty Sym Fk1 Att1 Obj))
      (r : list (sch_term V Ty Sym Fk2 Att2 Obj * sch_term V Ty Sym Fk2 Att2 Obj)) : Prop :=
    Forall2 (fun q p => eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p) l r.

  Lemma eqs_sigma_rel_dd l r :
    eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inl r -> eqs_rel l r.
  Proof.
    revert r. induction l as [|[a b] l IH]; intros r H; simpl in H.
    - injection H as <-. constructor.
    - destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M a) as [a'|e] eqn:Ea;
        [|discriminate].
      destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M b) as [b'|e] eqn:Eb;
        [|discriminate].
      destruct (eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M l) as [r'|e] eqn:E;
        [|discriminate].
      injection H as <-. constructor.
      + unfold eq_sigma, term_sigma. simpl. rewrite Ea, Eb. reflexivity.
      + exact (IH _ eq_refl).
  Qed.

  Definition term_ok (t : sch_term V Ty Sym Fk1 Att1 Obj) : Prop :=
    (forall k, In k (term_fks t) -> exists img, map_fk_img Fk1_eq_dec M k = Some img)
    /\ (forall a, In a (term_atts t) -> exists img, map_att_img Att1_eq_dec M a = Some img).

  Lemma term_ok_iff_dd (t : sch_term V Ty Sym Fk1 Att1 Obj) :
    (exists t', map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok t')
    <-> term_ok t.
  Proof.
    split.
    - intros [t' Hok]. split.
      + intros k Hk. destruct (map_fk_img Fk1_eq_dec M k) as [img|] eqn:E.
        * exists img. reflexivity.
        * exfalso.
          destruct (map_trans_term_err_if_missing_proof V Ty Sym En1 Fk1 Att1
                      En2 Fk2 Att2 Empty_set Empty_set Obj V_eq_dec Fk1_eq_dec
                      Att1_eq_dec M t (or_introl (ex_intro _ k (conj Hk E))))
            as [e He].
          rewrite He in Hok. discriminate.
      + intros a Ha. destruct (map_att_img Att1_eq_dec M a) as [img|] eqn:E.
        * exists img. reflexivity.
        * exfalso.
          destruct (map_trans_term_err_if_missing_proof V Ty Sym En1 Fk1 Att1
                      En2 Fk2 Att2 Empty_set Empty_set Obj V_eq_dec Fk1_eq_dec
                      Att1_eq_dec M t (or_intror (ex_intro _ a (conj Ha E))))
            as [e He].
          rewrite He in Hok. discriminate.
    - intros [Hk Ha].
      exact (map_trans_term_ok_if_images_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
               Att2 Empty_set Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M
               t Hk Ha).
  Qed.

  Lemma eqs_sigma_ok_dd l :
    (exists r, eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inl r) <->
    (forall q, In q l -> term_ok (fst q) /\ term_ok (snd q)).
  Proof.
    induction l as [|[a b] l IH]; split.
    - intros _ q [].
    - intros _. exists []. reflexivity.
    - intros [r H] q Hq. simpl in H.
      destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M a) as [a'|e] eqn:Ea;
        [|discriminate].
      destruct (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                  V_eq_dec Fk1_eq_dec Att1_eq_dec M b) as [b'|e] eqn:Eb;
        [|discriminate].
      destruct (eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M l) as [r'|e] eqn:E;
        [|discriminate].
      destruct Hq as [<-|Hq].
      + simpl. split; apply term_ok_iff_dd; [exists a'; exact Ea | exists b'; exact Eb].
      + refine (proj1 IH _ q Hq). exists r'; first [exact E|reflexivity].
    - intros H.
      assert (Htl : exists r, eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inl r).
      { apply (proj2 IH). intros q Hq. apply H. right. exact Hq. }
      destruct Htl as [r' Htl].
      destruct (H (a, b) (or_introl eq_refl)) as [Ha Hb]. simpl in Ha, Hb.
      apply term_ok_iff_dd in Ha. apply term_ok_iff_dd in Hb.
      destruct Ha as [a' Ea]. destruct Hb as [b' Eb].
      simpl. rewrite Ea, Eb, Htl. eexists. reflexivity.
  Qed.


  Lemma ed_make_ok_dd (as_ es : list (V * sort Ty En2)) (awh ewh : list (sch_term V Ty Sym Fk2 Att2 Obj * sch_term V Ty Sym Fk2 Att2 Obj)) (u : bool) :
    (exists y, ed_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                 Obj_eq_dec as_ es awh ewh u = edm_ok y)
    <-> ~ (u = true /\ es = []).
  Proof.
    unfold ed_make. destruct u; destruct es; simpl; split.
    - intros [y H]. discriminate.
    - intros H. exfalso. apply H. split; reflexivity.
    - intros _ [_ H]. discriminate.
    - intros _. eexists. reflexivity.
    - intros _ [H _]. discriminate.
    - intros _. eexists. reflexivity.
    - intros _ [H _]. discriminate.
    - intros _. eexists. reflexivity.
  Qed.

  Lemma ed_sigma_inv_dd (x : ed V Ty En1 Sym Fk1 Att1 Obj) y :
    ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y ->
    exists as0 es0 awh0 ewh0,
      ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_as x)) = inl as0 /\
      ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_es x)) = inl es0 /\
      eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_awh x) = inl awh0 /\
      eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_ewh x) = inl ewh0 /\
      ed_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
        as0 es0 awh0 ewh0 (ed_unique x) = edm_ok y.
  Proof.
    intros H. unfold ed_sigma in H.
    destruct (ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_as x))) as [as0|e1] eqn:E1;
      [|try rewrite E1 in H; discriminate].
    try rewrite E1 in H.
    destruct (ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_es x))) as [es0|e2] eqn:E2;
      [|try rewrite E2 in H; discriminate].
    try rewrite E2 in H.
    destruct (eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_awh x)) as [awh0|e3] eqn:E3;
      [|try rewrite E3 in H; discriminate].
    try rewrite E3 in H.
    destruct (eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_ewh x)) as [ewh0|e4] eqn:E4;
      [|try rewrite E4 in H; discriminate].
    try rewrite E4 in H.
    exists as0, es0, awh0, ewh0. repeat split; try assumption.
    destruct (ed_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Obj_eq_dec as0 es0 awh0 ewh0 (ed_unique x)) as [y'|] eqn:Em.
    - simpl in H. injection H as <-. reflexivity.
    - simpl in H. discriminate.
  Qed.

  Lemma ed_sigma_build_dd (x : ed V Ty En1 Sym Fk1 Att1 Obj) as0 es0 awh0 ewh0 y :
    ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_as x)) = inl as0 ->
    ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec (ed_es x)) = inl es0 ->
    eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_awh x) = inl awh0 ->
    eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M (ed_ewh x) = inl ewh0 ->
    ed_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      as0 es0 awh0 ewh0 (ed_unique x) = edm_ok y ->
    ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y.
  Proof.
    intros E1 E2 E3 E4 Em. unfold ed_sigma.
    rewrite E1, E2, E3, E4, Em. reflexivity.
  Qed.

  Lemma ed_make_ok_form_dd (as_ es : list (V * sort Ty En2)) (awh ewh : list (sch_term V Ty Sym Fk2 Att2 Obj * sch_term V Ty Sym Fk2 Att2 Obj)) (u : bool) y :
    ed_make V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      as_ es awh ewh u = edm_ok y ->
    y = ed_copy V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
          as_ es awh ewh u.
  Proof.
    unfold ed_make. destruct u, es; simpl; intros H; try discriminate;
      injection H as <-; reflexivity.
  Qed.

  Lemma ed_sigma_ok_iff_dd (x : ed V Ty En1 Sym Fk1 Att1 Obj) :
    (exists y,
       ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y)
    <->
    ((forall v e, (maps_to (ed_as x) v (s_en e) \/ maps_to (ed_es x) v (s_en e)) ->
        exists e', map_en_img En1_eq_dec M e = Some e')
     /\ (forall p, In p (ed_awh x ++ ed_ewh x) ->
           forall k, In k (term_fks (fst p) ++ term_fks (snd p)) ->
             exists img, map_fk_img Fk1_eq_dec M k = Some img)
     /\ (forall p, In p (ed_awh x ++ ed_ewh x) ->
           forall a, In a (term_atts (fst p) ++ term_atts (snd p)) ->
             exists img, map_att_img Att1_eq_dec M a = Some img)
     /\ ~ (ed_unique x = true /\ ed_es x = [])).
  Proof.
    (* Condition on one variable list, in maps_to form. *)
    assert (Hctx : forall l,
      (exists r, ctx_sigma En1_eq_dec M (dedup_keys V_eq_dec l) = inl r) <->
      (forall v e, maps_to l v (s_en e) ->
         exists e', map_en_img En1_eq_dec M e = Some e')).
    { intros l. rewrite ctx_sigma_ok_dd. split.
      - intros H v e Hm. apply (H v e). apply in_dedup_keys_iff_dd.
        apply (maps_to_lookup_dd V_eq_dec). exact Hm.
      - intros H v e Hin. apply (H v e). apply (maps_to_lookup_dd V_eq_dec).
        apply in_dedup_keys_iff_dd. exact Hin. }
    assert (Heqs : forall l,
      (exists r, eqs_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M l = inl r) <->
      ((forall p, In p l -> forall k, In k (term_fks (fst p) ++ term_fks (snd p)) ->
          exists img, map_fk_img Fk1_eq_dec M k = Some img)
       /\ (forall p, In p l -> forall a, In a (term_atts (fst p) ++ term_atts (snd p)) ->
          exists img, map_att_img Att1_eq_dec M a = Some img))).
    { intros l. rewrite eqs_sigma_ok_dd. split.
      - intros H. split.
        + intros p Hp k Hk. destruct (H p Hp) as [[H1 _] [H2 _]].
          apply in_app_iff in Hk. destruct Hk as [Hk|Hk]; [apply H1 | apply H2]; exact Hk.
        + intros p Hp a Ha. destruct (H p Hp) as [[_ H1] [_ H2]].
          apply in_app_iff in Ha. destruct Ha as [Ha|Ha]; [apply H1 | apply H2]; exact Ha.
      - intros [H1 H2] q Hq. split; split.
        + intros k Hk. exact (H1 q Hq k (in_or_app _ _ _ (or_introl Hk))).
        + intros a Ha. exact (H2 q Hq a (in_or_app _ _ _ (or_introl Ha))).
        + intros k Hk. exact (H1 q Hq k (in_or_app _ _ _ (or_intror Hk))).
        + intros a Ha. exact (H2 q Hq a (in_or_app _ _ _ (or_intror Ha))). }
    split.
    - intros [y Hy].
      destruct (ed_sigma_inv_dd x y Hy) as [as0 [es0 [awh0 [ewh0 [E1 [E2 [E3 [E4 Em]]]]]]]].
      assert (Ha := proj1 (Hctx (ed_as x)) (ex_intro _ _ E1)).
      assert (He := proj1 (Hctx (ed_es x)) (ex_intro _ _ E2)).
      assert (Hw1 := proj1 (Heqs (ed_awh x)) (ex_intro _ _ E3)).
      assert (Hw2 := proj1 (Heqs (ed_ewh x)) (ex_intro _ _ E4)).
      assert (Hm : ~ (ed_unique x = true /\ es0 = [])).
      { exact (proj1 (ed_make_ok_dd _ _ _ _ _) (ex_intro _ _ Em)). }
      repeat split.
      + intros v e [H|H]; [exact (Ha v e H) | exact (He v e H)].
      + intros p Hp k Hk. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        * exact (proj1 Hw1 p Hp k Hk).
        * exact (proj1 Hw2 p Hp k Hk).
      + intros p Hp k Hk. apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        * exact (proj2 Hw1 p Hp k Hk).
        * exact (proj2 Hw2 p Hp k Hk).
      + intros [Hu Hn]. apply Hm. split; [exact Hu|].
        apply (ctx_rel_nil_dd _ _ (ctx_sigma_rel_dd _ _ E2)).
        rewrite Hn. reflexivity.
    - intros [Ha [Hw1 [Hw2 Hu]]].
      destruct (proj2 (Hctx (ed_as x)) (fun v e Hm => Ha v e (or_introl Hm))) as [as0 E1].
      destruct (proj2 (Hctx (ed_es x)) (fun v e Hm => Ha v e (or_intror Hm))) as [es0 E2].
      destruct (proj2 (Heqs (ed_awh x))
        (conj (fun p Hp => Hw1 p (in_or_app _ _ _ (or_introl Hp)))
              (fun p Hp => Hw2 p (in_or_app _ _ _ (or_introl Hp))))) as [awh0 E3].
      destruct (proj2 (Heqs (ed_ewh x))
        (conj (fun p Hp => Hw1 p (in_or_app _ _ _ (or_intror Hp)))
              (fun p Hp => Hw2 p (in_or_app _ _ _ (or_intror Hp))))) as [ewh0 E4].
      destruct (proj2 (ed_make_ok_dd as0 es0 awh0 ewh0 (ed_unique x))) as [y Em].
      { intros [Hu1 Hn]. apply Hu. split; [exact Hu1|].
        pose proof (proj1 (ctx_rel_nil_dd _ _ (ctx_sigma_rel_dd _ _ E2)) Hn) as Hn'.
        apply dedup_by_nil_dd in Hn'. exact Hn'. }
      exists y. eapply ed_sigma_build_dd; eassumption.
  Qed.

  Lemma ed_sigma_fields_dd (x : ed V Ty En1 Sym Fk1 Att1 Obj)
      (y : ed V Ty En2 Sym Fk2 Att2 Obj) :
    ed_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x = sge_ok y ->
    ed_unique y = ed_unique x
    /\ (forall v s, maps_to (ed_as y) v s <->
          exists s0, maps_to (ed_as x) v s0
                     /\ sort_sigma En1_eq_dec M s0 = Some s)
    /\ (forall v s, maps_to (ed_es y) v s <->
          exists s0, maps_to (ed_es x) v s0
                     /\ sort_sigma En1_eq_dec M s0 = Some s)
    /\ (forall p, In p (ed_awh y) <->
          exists q, In q (ed_awh x)
                    /\ eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p)
    /\ (forall p, In p (ed_ewh y) <->
          exists q, In q (ed_ewh x)
                    /\ eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p)
    /\ NoDup (map fst (ed_as y))
    /\ NoDup (map fst (ed_es y))
    /\ NoDup (ed_awh y)
    /\ NoDup (ed_ewh y).
  Proof.
    intros Hy.
    destruct (ed_sigma_inv_dd x y Hy) as [as0 [es0 [awh0 [ewh0 [E1 [E2 [E3 [E4 Em]]]]]]]].
    apply ed_make_ok_form_dd in Em. subst y.
    assert (Hcx : forall l r, ctx_rel l r -> forall v s,
      maps_to (dedup_keys V_eq_dec r) v s <->
      exists s0, maps_to (dedup_keys V_eq_dec l) v s0 /\ sort_sigma En1_eq_dec M s0 = Some s).
    { intros l r Hr v s.
      rewrite (maps_to_lookup_dd V_eq_dec), lookup_dedup_keys_dd,
        (ctx_rel_lookup_dd _ _ Hr).
      split.
      - destruct (assoc_lookup V_eq_dec v l) as [s0|] eqn:El; [|discriminate].
        intros H. exists s0. split; [|exact H].
        apply (maps_to_lookup_dd V_eq_dec). rewrite lookup_dedup_keys_dd. exact El.
      - intros [s0 [Hm Hs]]. apply (maps_to_lookup_dd V_eq_dec) in Hm.
        rewrite lookup_dedup_keys_dd in Hm. rewrite Hm. exact Hs. }
    assert (Hcx' : forall l r, ctx_rel (dedup_keys V_eq_dec l) r -> forall v s,
      maps_to (dedup_keys V_eq_dec r) v s <->
      exists s0, maps_to l v s0 /\ sort_sigma En1_eq_dec M s0 = Some s).
    { intros l r Hr v s. rewrite (Hcx _ _ Hr v s).
      split; intros [s0 [Hm Hs]]; exists s0; split; try exact Hs;
        apply (maps_to_lookup_dd V_eq_dec) in Hm;
        apply (maps_to_lookup_dd V_eq_dec);
        (repeat rewrite lookup_dedup_keys_dd in Hm);
        (repeat rewrite lookup_dedup_keys_dd); exact Hm. }
    pose (Hc2 := @eq_pair_eqb_correct_dd V Ty Sym Fk2 Att2 Obj V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec).
    assert (Hpair : forall l r, eqs_rel l r -> forall p,
      In p (dedup_by (eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Obj_eq_dec) r) <->
      exists q, In q l /\ eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p).
    { intros l r Hr p.
      rewrite in_dedup_by_iff_dd.
      - refine (Forall2_in_iff (fun q p0 => eq_sigma V_eq_dec Fk1_eq_dec Att1_eq_dec M q = Some p0) _ l r Hr p).
        intros a b b' H1 H2. rewrite H1 in H2. injection H2 as <-. reflexivity.
      - intros a b H. apply (proj1 (Hc2 a b)). exact H. }
    repeat split; simpl.
    - apply (Hcx' _ _ (ctx_sigma_rel_dd _ _ E1)).
    - apply (Hcx' _ _ (ctx_sigma_rel_dd _ _ E1)).
    - apply (Hcx' _ _ (ctx_sigma_rel_dd _ _ E2)).
    - apply (Hcx' _ _ (ctx_sigma_rel_dd _ _ E2)).
    - apply (Hpair _ _ (eqs_sigma_rel_dd _ _ E3)).
    - apply (Hpair _ _ (eqs_sigma_rel_dd _ _ E3)).
    - apply (Hpair _ _ (eqs_sigma_rel_dd _ _ E4)).
    - apply (Hpair _ _ (eqs_sigma_rel_dd _ _ E4)).
    - apply dedup_keys_nodup_dd.
    - apply dedup_keys_nodup_dd.
    - apply (NoDup_of_EF_dd _ _ (fun a => proj2 (Hc2 a a) eq_refl)).
      apply EF_dedup_by.
    - apply (NoDup_of_EF_dd _ _ (fun a => proj2 (Hc2 a a) eq_refl)).
      apply EF_dedup_by.
  Qed.

End SigmaTools.

Lemma ed_sigma_ok_iff_proof : ed_sigma_ok_iff.
Proof.
  unfold ed_sigma_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x.
  apply ed_sigma_ok_iff_dd.
Qed.

Lemma ed_sigma_fields_proof : ed_sigma_fields.
Proof.
  unfold ed_sigma_fields.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M x y.
  apply ed_sigma_fields_dd.
Qed.


Lemma constraints_sigma_ok_iff_proof : constraints_sigma_ok_iff.
Proof.
  unfold constraints_sigma_ok_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0 M C.
  split.
  - rewrite <- eds_sigma_inl_iff_dd.
    unfold constraints_sigma.
    destruct (eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M (cs_eds C))
      as [ys|e] eqn:Hl.
    + split.
      * intros _. exists ys. reflexivity.
      * intros _. eexists. reflexivity.
    + split.
      * intros [D HD]. discriminate.
      * intros [ys' H']. discriminate.
  - intros D HD. unfold constraints_sigma in HD.
    destruct (eds_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M (cs_eds C))
      as [ys|e] eqn:Hl.
    + injection HD as <-. reflexivity.
    + discriminate.
Qed.

Lemma constraints_sigma_desugared_proof : constraints_sigma_desugared.
Proof.
  unfold constraints_sigma_desugared.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec des0
    M C D Hf HD.
  eapply constraints_sigma_desugared_dd; eassumption.
Qed.
