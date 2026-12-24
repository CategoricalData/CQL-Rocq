(* Proofs for piece sort-with-check-agree. Statements: Spec/sort_with_check_agree.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix swc_) go above the proofs. No axioms.

   All three are proved (Qed): sort_with_check_agree_proof,
   sort_with_check_eqs_sorted_proof, sort_with_check_no_type_error_proof.
   Print Assumptions (end of file): closed under the global context.
   Route: (A) swc_kb_sound, kb_sort over a table meeting swc_tbl_ok gives
   has_sort; (B) swc_tbl_inst, the table kb_syms_of (pi_dec_collage P J)
   meets swc_tbl_ok for ic_decls P (swc_lk_* per head, swc_objs_ok and the
   lift lemmas for external values, swc_accepted for J); (C) swc_subst,
   tf_apply of a has_sort source term is a has_sort target term of the
   same sort; then the passes computed by swc_pass1_none and
   swc_pass2_benign. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.sort_with_check_agree.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_schema
  Spec.base_typeside_check Spec.base_schema_check Spec.base_instance
  Spec.base_instance_check Spec.base_collage Spec.base_decide
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_transform Spec.base_transform_shape
  Spec.base_transform_check Spec.pi_inst Spec.pi_universal.
From CqlCoq Require Proofs.base_term Proofs.base_term_type.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Small list facts.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma swc_forall2_in {A B : Type} (R : A -> B -> Prop) l1 l2 x :
  Forall2 R l1 l2 -> In x l1 -> exists y, R x y.
Proof.
  intro H. induction H as [|a b l1 l2 Hab H IH]; intro Hx; [destruct Hx|].
  destruct Hx as [<-|Hx]; [exists b; exact Hab|exact (IH Hx)].
Qed.

Lemma swc_maps_nil {K X : Type} (k : K) (v : X) : maps_to [] k v -> False.
Proof.
  intros (l1 & l2 & E & _). destruct l1; discriminate E.
Qed.

Lemma swc_mem_in {X : Type} (dec : forall x y : X, {x = y} + {x <> y}) x l :
  mem_dec dec x l = true -> In x l.
Proof.
  induction l as [|y l IH]; simpl; [discriminate|].
  destruct (dec x y) as [->|_]; [intros _; left; reflexivity|].
  intro H. right. exact (IH H).
Qed.

Lemma swc_sig_lookup_maps {Ty Sym : Type}
    (dec : forall x y : Sym, {x = y} + {x <> y}) (l : list (Sym * (list Ty * Ty))) f d :
  Spec.base_sig.sym_lookup Ty Sym dec f l = Some d -> maps_to l f d.
Proof.
  intro H. apply (Proofs.base_term_type.lk_some dec).
  revert H. induction l as [|[g e] l IH]; simpl; [discriminate|].
  destruct (dec f g); [exact (fun h => h)|exact IH].
Qed.

(* ------------------------------------------------------------------ *)
(* External values of a well-sorted term pass the class test.          *)
(* ------------------------------------------------------------------ *)

Section Objs.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Lemma swc_objs_ok (D : term_decls Ty En Sym Fk Att Gen Sk Cls) ctxt ctxe :
    forall (t : term V Ty Sym Fk Att Gen Sk Obj) s,
      has_sort obj_test D ctxt ctxe t s ->
      forall p, In p (Spec.base_collage.term_objs t) ->
        exists c, maps_to (td_java_tys D) (snd p) c /\ obj_test c (fst p) = obj_ok
                  /\ In (snd p) (Spec.base_sig.sig_sorts (td_sig D)).
  Proof.
    intro t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, has_sort obj_test D ctxt ctxe t s ->
        forall p, In p (Spec.base_collage.term_objs t) ->
        exists c, maps_to (td_java_tys D) (snd p) c /\ obj_test c (fst p) = obj_ok
                  /\ In (snd p) (Spec.base_sig.sig_sorts (td_sig D)))
      _ _ _ _ _ _ _ t); clear t.
    - intros x s _ p [].
    - intros f args IH s H p Hp. inversion H; subst. simpl in Hp.
      apply in_flat_map in Hp. destruct Hp as (a & Ha & Hpa).
      match goal with HF : Forall2 _ args _ |- _ =>
        destruct (swc_forall2_in _ _ _ _ HF Ha) as (d & Hd) end.
      rewrite Forall_forall in IH. exact (IH a Ha _ Hd p Hpa).
    - intros a arg IH s H p Hp. inversion H; subst. simpl in Hp. eauto.
    - intros k arg IH s H p Hp. inversion H; subst. simpl in Hp. eauto.
    - intros g s _ p [].
    - intros k s _ p [].
    - intros o ty s H p Hp. simpl in Hp. destruct Hp as [<-|[]].
      inversion H; subst. exists c. simpl. auto.
  Qed.
End Objs.

(* Lifting a typeside or schema term keeps its external values. *)
Lemma swc_ts_lift_objs {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : Spec.base_typeside.ts_term V Ty Sym Obj) :
  Spec.base_collage.term_objs
    (Spec.base_collage.col_ts_lift (V := V) (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
  = Spec.base_collage.term_objs t.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
    Empty_set Empty_set Obj
    (fun t => Spec.base_collage.term_objs
       (Spec.base_collage.col_ts_lift (V := V) (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
     = Spec.base_collage.term_objs t) _ _ _ _ _ _ _ t); clear t.
  - reflexivity.
  - intros f args IH. simpl. induction IH as [|a l Ha _ IH']; [reflexivity|].
    simpl. rewrite Ha. f_equal. exact IH'.
  - intros [].
  - intros [].
  - intros [].
  - intros [].
  - reflexivity.
Qed.

Lemma swc_sch_lift_objs {V Ty Sym Fk Att Gen Sk Obj : Type}
    (t : Spec.base_schema.sch_term V Ty Sym Fk Att Obj) :
  Spec.base_collage.term_objs
    (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) t)
  = Spec.base_collage.term_objs t.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att
    Empty_set Empty_set Obj
    (fun t => Spec.base_collage.term_objs
       (Spec.base_collage.col_sch_lift (Gen := Gen) (Sk := Sk) t)
     = Spec.base_collage.term_objs t) _ _ _ _ _ _ _ t); clear t.
  - reflexivity.
  - intros f args IH. simpl. induction IH as [|a l Ha _ IH']; [reflexivity|].
    simpl. rewrite Ha. f_equal. exact IH'.
  - intros a arg IH. simpl. exact IH.
  - intros k arg IH. simpl. exact IH.
  - intros [].
  - intros [].
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The symbol table and kb_sort.                                       *)
(* ------------------------------------------------------------------ *)

Section Table.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation entry := (hd * (list srt * srt))%type.
  Local Abbreviation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).

  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation heq := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma swc_heq_true (h1 h2 : hd) : heq h1 h2 = true -> h1 = h2.
  Proof.
    destruct h1, h2; simpl; try discriminate;
      repeat match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  Lemma swc_srt_eqb_true (s1 s2 : srt) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s1 s2 = true -> s1 = s2.
  Proof.
    destruct s1, s2; simpl; try discriminate;
      repeat match goal with |- context [if ?d then _ else _] => destruct d end;
      congruence.
  Qed.

  Lemma swc_lk_in h (l : list entry) e : lk h l = Some e -> In (h, e) l.
  Proof.
    induction l as [|[h' e'] l IH]; simpl; [discriminate|].
    destruct (heq h h') eqn:E.
    - intro H. injection H as <-. apply swc_heq_true in E. subst. left. reflexivity.
    - intro H. right. exact (IH H).
  Qed.

  Lemma swc_lk_skip h (l1 l2 : list entry) :
    (forall p, In p l1 -> heq h (fst p) = false) -> lk h (l1 ++ l2) = lk h l2.
  Proof.
    induction l1 as [|[h' e'] l1 IH]; simpl; intro H; [reflexivity|].
    pose proof (H (h', e') (or_introl eq_refl)) as E0; simpl in E0; rewrite E0. apply IH. intros p Hp. exact (H p (or_intror Hp)).
  Qed.

  Lemma swc_lk_app h (l1 l2 : list entry) :
    (forall p, In p l2 -> heq h (fst p) = false) -> lk h (l1 ++ l2) = lk h l1.
  Proof.
    intro H. induction l1 as [|[h' e'] l1 IH]; simpl.
    - clear - H. induction l2 as [|[h' e'] l2 IH]; simpl; [reflexivity|].
      pose proof (H (h', e') (or_introl eq_refl)) as E0; simpl in E0; rewrite E0. apply IH. intros p Hp. exact (H p (or_intror Hp)).
    - destruct (heq h h'); [reflexivity|exact IH].
  Qed.

  Ltac swc_heads :=
    intros p Hp; repeat rewrite in_app_iff in Hp;
    repeat match goal with
           | H : _ \/ _ |- _ => destruct H as [H|H]
           end;
    apply in_map_iff in Hp; destruct Hp as (q & <- & _); reflexivity.

  Lemma swc_lk_sym (C : col) f :
    lk (h_sym f) (Spec.base_collage.kb_syms_of C)
    = option_map (fun d => (map inl (fst d), inl (snd d)))
        (Spec.base_sig.sym_lookup Ty Sym Sym_eq_dec f
           (Spec.base_sig.sig_syms (Spec.base_collage.col_sig C))).
  Proof.
    unfold Spec.base_collage.kb_syms_of.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_app by swc_heads.
    unfold Spec.base_collage.kb_sym_entries.
    induction (Spec.base_sig.sig_syms (Spec.base_collage.col_sig C)) as [|[g d] l IH];
      simpl; [reflexivity|].
    destruct (Sym_eq_dec f g); [reflexivity|exact IH].
  Qed.

  Lemma swc_lk_fk (C : col) k :
    lk (h_fk k) (Spec.base_collage.kb_syms_of C)
    = option_map (fun d => ([inr (fst d)], inr (snd d)))
        (assoc_lookup Fk_eq_dec k (Spec.base_collage.col_fks C)).
  Proof.
    unfold Spec.base_collage.kb_syms_of.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_app by swc_heads.
    unfold Spec.base_collage.kb_fk_entries.
    induction (Spec.base_collage.col_fks C) as [|[g d] l IH]; simpl; [reflexivity|].
    destruct (Fk_eq_dec k g); [reflexivity|exact IH].
  Qed.

  Lemma swc_lk_att (C : col) a :
    lk (h_att a) (Spec.base_collage.kb_syms_of C)
    = option_map (fun d => ([inr (fst d)], inl (snd d)))
        (assoc_lookup Att_eq_dec a (Spec.base_collage.col_atts C)).
  Proof.
    unfold Spec.base_collage.kb_syms_of.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_app by swc_heads.
    unfold Spec.base_collage.kb_att_entries.
    induction (Spec.base_collage.col_atts C) as [|[g d] l IH]; simpl; [reflexivity|].
    destruct (Att_eq_dec a g); [reflexivity|exact IH].
  Qed.

  Lemma swc_lk_gen (C : col) g :
    lk (h_gen g) (Spec.base_collage.kb_syms_of C)
    = option_map (fun d => ([] : list srt, inr d))
        (assoc_lookup Gen_eq_dec g (Spec.base_collage.col_gens C)).
  Proof.
    unfold Spec.base_collage.kb_syms_of.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_app by swc_heads.
    unfold Spec.base_collage.kb_gen_entries.
    induction (Spec.base_collage.col_gens C) as [|[g' d] l IH]; simpl; [reflexivity|].
    destruct (Gen_eq_dec g g'); [reflexivity|exact IH].
  Qed.

  Lemma swc_lk_sk (C : col) k :
    lk (h_sk k) (Spec.base_collage.kb_syms_of C)
    = option_map (fun d => ([] : list srt, inl d))
        (assoc_lookup Sk_eq_dec k (Spec.base_collage.col_sks C)).
  Proof.
    unfold Spec.base_collage.kb_syms_of.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    rewrite swc_lk_skip by swc_heads.
    unfold Spec.base_collage.kb_sk_entries.
    induction (Spec.base_collage.col_sks C) as [|[g' d] l IH]; simpl; [reflexivity|].
    destruct (Sk_eq_dec k g'); [reflexivity|exact IH].
  Qed.

  Lemma swc_lk_obj (C : col) o ty e :
    lk (h_obj o ty) (Spec.base_collage.kb_syms_of C) = Some e ->
    e = ([], inl ty) /\
    In (o, ty) (flat_map (fun q => Spec.base_collage.term_objs (Spec.base_collage.ceq_lhs q)
                                 ++ Spec.base_collage.term_objs (Spec.base_collage.ceq_rhs q))
                         (Spec.base_collage.col_eqs C)).
  Proof.
    intro H. apply swc_lk_in in H.
    unfold Spec.base_collage.kb_syms_of in H.
    repeat rewrite in_app_iff in H.
    destruct H as [H|[H|[H|[H|[H|H]]]]]; apply in_map_iff in H;
      destruct H as (q & Eq & Hq); try discriminate Eq.
    destruct q as [o' ty']. simpl in Eq. injection Eq as E1 E2 E3. subst.
    split; [reflexivity|exact Hq].
  Qed.

  (* The condition (A) needs of a table against declarations D. *)
  Definition swc_tbl_ok (syms : list entry) (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
      : Prop :=
    (forall f e, lk (h_sym f) syms = Some e -> exists dom cod,
        maps_to (Spec.base_sig.sig_syms (td_sig D)) f (dom, cod)
        /\ e = (map inl dom, inl cod) /\ In cod (Spec.base_sig.sig_sorts (td_sig D)))
    /\ (forall a e, lk (h_att a) syms = Some e -> exists en ty,
        maps_to (td_atts D) a (en, ty) /\ e = ([inr en], inl ty)
        /\ In ty (Spec.base_sig.sig_sorts (td_sig D)))
    /\ (forall k e, lk (h_fk k) syms = Some e -> exists en1 en2,
        maps_to (td_fks D) k (en1, en2) /\ e = ([inr en1], inr en2)
        /\ In en2 (td_ens D))
    /\ (forall g e, lk (h_gen g) syms = Some e -> exists en,
        maps_to (td_gens D) g en /\ e = ([], inr en) /\ In en (td_ens D))
    /\ (forall k e, lk (h_sk k) syms = Some e -> exists ty,
        maps_to (td_sks D) k ty /\ e = ([], inl ty)
        /\ In ty (Spec.base_sig.sig_sorts (td_sig D)))
    /\ (forall o ty e, lk (h_obj o ty) syms = Some e -> e = ([], inl ty) /\
        exists c, maps_to (td_java_tys D) ty c /\ obj_test c o = obj_ok
                  /\ In ty (Spec.base_sig.sig_sorts (td_sig D))).

  (* The argument loop of kb_sort, named. *)
  Fixpoint swc_args_ok (syms : list entry) (c : Spec.base_decide.dp_ctx V Ty En)
      (ts : list tm) (ss : list srt) : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match ks syms c u with
        | Some s' => Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s'
                     && swc_args_ok syms c ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Lemma swc_ks_sym syms c f args :
    ks syms c (t_sym f args) =
    match lk (h_sym f) syms with
    | Some (ss, r) => if swc_args_ok syms c args ss then Some r else None
    | None => None
    end.
  Proof.
    simpl. destruct (lk (h_sym f) syms) as [[ss r]|]; [|reflexivity].
    match goal with |- (if ?X then _ else _) = (if ?Y then _ else _) =>
      replace X with Y; [reflexivity|] end.
    revert ss. induction args as [|a args IH]; intros [|s ss]; simpl; try reflexivity.
    destruct (ks syms c a); [|reflexivity]. rewrite IH. reflexivity.
  Qed.

  Lemma swc_kb_sound syms D :
    swc_tbl_ok syms D ->
    forall (t : tm) s, ks syms [] t = Some s ->
      has_sort obj_test D [] [] t (sws_sort s).
  Proof.
    intros (Hsym & Hatt & Hfk & Hgen & Hsk & Hobj) t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall s, ks syms [] t = Some s ->
        has_sort obj_test D [] [] t (sws_sort s)) _ _ _ _ _ _ _ t); clear t.
    - intros x s H. simpl in H. discriminate H.
    - intros f args IH s H. rewrite swc_ks_sym in H.
      destruct (lk (h_sym f) syms) as [e|] eqn:E; [|discriminate H].
      destruct (Hsym f e E) as (dom & cod & Hm & -> & Hd).
      destruct (swc_args_ok syms [] args (map inl dom)) eqn:EA; [|discriminate H].
      injection H as <-. simpl. eapply hs_sym; [exact Hm| |exact Hd].
      clear - IH EA. revert dom EA.
      induction IH as [|a args Ha _ IH']; intros [|d dom] EA; simpl in EA;
        try discriminate EA; [constructor|].
      destruct (ks syms [] a) as [s'|] eqn:Ea; [|discriminate EA].
      apply andb_true_iff in EA. destruct EA as [Es EA].
      apply (swc_srt_eqb_true (inl d) s') in Es. subst s'.
      constructor; [exact (Ha (inl d) eq_refl)|exact (IH' dom EA)].
    - intros a arg IH s H. simpl in H.
      destruct (lk (h_att a) syms) as [e|] eqn:E; [|discriminate H].
      destruct (Hatt a e E) as (en & ty & Hm & -> & Hd).
      destruct (ks syms [] arg) as [s'|] eqn:Ea; [|discriminate H].
      destruct s' as [ty'|en']; simpl in H; [discriminate H|].
      destruct (En_eq_dec en en') as [<-|_]; [|discriminate H]. injection H as <-.
      eapply hs_att; [exact Hm|exact (IH _ eq_refl)|exact Hd].
    - intros k arg IH s H. simpl in H.
      destruct (lk (h_fk k) syms) as [e|] eqn:E; [|discriminate H].
      destruct (Hfk k e E) as (en1 & en2 & Hm & -> & Hd).
      destruct (ks syms [] arg) as [s'|] eqn:Ea; [|discriminate H].
      destruct s' as [ty'|en']; simpl in H; [discriminate H|].
      destruct (En_eq_dec en1 en') as [<-|_]; [|discriminate H]. injection H as <-.
      eapply hs_fk; [exact Hm|exact (IH _ eq_refl)|exact Hd].
    - intros g s H. simpl in H.
      destruct (lk (h_gen g) syms) as [e|] eqn:E; [|discriminate H].
      destruct (Hgen g e E) as (en & Hm & -> & Hd).
      injection H as <-. eapply hs_gen; [exact Hm|exact Hd].
    - intros k s H. simpl in H.
      destruct (lk (h_sk k) syms) as [e|] eqn:E; [|discriminate H].
      destruct (Hsk k e E) as (ty & Hm & -> & Hd).
      injection H as <-. eapply hs_sk; [exact Hm|exact Hd].
    - intros o ty s H. simpl in H.
      destruct (lk (h_obj o ty) syms) as [e|] eqn:E; [|discriminate H].
      destruct (Hobj o ty e E) as (-> & c & Hm & Ht & Hd).
      injection H as <-. eapply hs_obj; [exact Hm|exact Ht|exact Hd].
  Qed.

End Table.

(* ------------------------------------------------------------------ *)
(* (B) The table of an instance's collage with values declared.        *)
(* ------------------------------------------------------------------ *)

Section Inst.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation IP := (Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ceq := (Spec.base_collage.col_eq V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Definition swc_eq_objs (l : list ceq) : list (Obj * Ty) :=
    flat_map (fun q => Spec.base_collage.term_objs (Spec.base_collage.ceq_lhs q)
                       ++ Spec.base_collage.term_objs (Spec.base_collage.ceq_rhs q)) l.

  Lemma swc_declare_objs (C : col) L p :
    In p (swc_eq_objs (Spec.base_collage.col_eqs (Spec.pi_inst.pi_declare C L))) ->
    In p (swc_eq_objs (Spec.base_collage.col_eqs C)) \/ In p L.
  Proof.
    unfold Spec.pi_inst.pi_declare, swc_eq_objs. cbn [Spec.base_collage.col_eqs].
    rewrite flat_map_app, in_app_iff. intros [H|H]; [left; exact H|right].
    apply in_flat_map in H. destruct H as (q & Hq & Hp).
    apply in_map_iff in Hq. destruct Hq as (x & <- & Hx). simpl in Hp.
    destruct x as [o ty]. simpl in Hp.
    destruct Hp as [<-|[<-|[]]]; exact Hx.
  Qed.

  Lemma swc_pdc_eqs_objs (P : IP) J p :
    In p (swc_eq_objs (Spec.base_collage.col_eqs (Spec.pi_inst.pi_dec_collage P J))) ->
    In p (swc_eq_objs (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P)))
    \/ In p J.
  Proof.
    destruct J as [|j J]; [intro H; left; exact H|].
    exact (swc_declare_objs _ (j :: J) p).
  Qed.

  Lemma swc_inst_objs (P : IP) p :
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_instance.inst_sch P) ->
    Spec.base_instance_check.inst_wf java_tys obj_test P ->
    In p (swc_eq_objs (Spec.base_collage.col_eqs (Spec.base_collage.inst_collage P))) ->
    exists c, maps_to java_tys (snd p) c /\ obj_test c (fst p) = obj_ok
      /\ In (snd p) (Spec.base_sig.sig_sorts
                       (Spec.base_typeside.ts_sig
                          (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P)))).
  Proof.
    intros HS HI Hp.
    destruct HS as ((_ & Hts) & _ & _ & _ & _ & Hse).
    destruct HI as (_ & _ & _ & _ & Hie).
    unfold swc_eq_objs in Hp. apply in_flat_map in Hp. destruct Hp as (q & Hq & Hp).
    unfold Spec.base_collage.inst_collage, Spec.base_collage.sch_collage in Hq.
    simpl Spec.base_collage.col_eqs in Hq.
    repeat rewrite in_app_iff in Hq.
    destruct Hq as [[Hq|Hq]|Hq]; apply in_map_iff in Hq; destruct Hq as (e & <- & He).
    - (* schema equation *)
      destruct (Hse e He) as (_ & s & Hl & Hr).
      unfold Spec.base_collage.sch_eq_to_col in Hp. simpl in Hp.
      rewrite !swc_sch_lift_objs in Hp. apply in_app_iff in Hp.
      destruct Hp as [Hp|Hp].
      + exact (swc_objs_ok obj_test _ _ _ _ _ Hl p Hp).
      + exact (swc_objs_ok obj_test _ _ _ _ _ Hr p Hp).
    - (* typeside equation *)
      destruct (Hts e He) as (_ & _ & ty & Hl & Hr).
      unfold Spec.base_collage.ts_eq_to_col in Hp. simpl in Hp.
      rewrite !swc_ts_lift_objs in Hp. apply in_app_iff in Hp.
      destruct Hp as [Hp|Hp].
      + exact (swc_objs_ok obj_test _ _ _ _ _ Hl p Hp).
      + exact (swc_objs_ok obj_test _ _ _ _ _ Hr p Hp).
    - (* instance equation *)
      destruct (Hie e He) as (s & Hl & Hr).
      unfold Spec.base_collage.inst_eq_to_col in Hp. simpl in Hp.
      apply in_app_iff in Hp.
      destruct Hp as [Hp|Hp].
      + exact (swc_objs_ok obj_test _ _ _ _ _ Hl p Hp).
      + exact (swc_objs_ok obj_test _ _ _ _ _ Hr p Hp).
  Qed.

  Lemma swc_accepted p sorts :
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true ->
    exists c, maps_to java_tys (snd p) c /\ obj_test c (fst p) = obj_ok
      /\ In (snd p) sorts.
  Proof.
    unfold Spec.pi_universal.pu_obj_accepted. intro H.
    apply andb_true_iff in H. destruct H as [Hm H].
    destruct (assoc_lookup Ty_eq_dec (snd p) java_tys) as [c|] eqn:E; [|discriminate H].
    exists c. split; [exact (Proofs.base_term_type.lk_some Ty_eq_dec _ _ _ E)|].
    split; [destruct (obj_test c (fst p)); first [reflexivity|discriminate H]|].
    exact (swc_mem_in Ty_eq_dec _ _ Hm).
  Qed.

  Lemma swc_tbl_inst (P : IP) J :
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_instance.inst_sch P) ->
    Spec.base_instance_check.inst_wf java_tys obj_test P ->
    (forall p, In p J ->
       Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts
            (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) p = true) ->
    swc_tbl_ok obj_test Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec
      (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage P J))
      (Spec.base_instance_check.ic_decls java_tys P).
  Proof.
    intros HS HI HJ.
    set (C := Spec.pi_inst.pi_dec_collage P J).
    assert (Esig : Spec.base_collage.col_sig C
                   = Spec.base_typeside.ts_sig
                       (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch P)))
      by (subst C; destruct J; reflexivity).
    assert (Eatts : Spec.base_collage.col_atts C
                    = Spec.base_schema.sch_atts (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    assert (Efks : Spec.base_collage.col_fks C
                   = Spec.base_schema.sch_fks (Spec.base_instance.inst_sch P))
      by (subst C; destruct J; reflexivity).
    assert (Egens : Spec.base_collage.col_gens C = Spec.base_instance.inst_gens P)
      by (subst C; destruct J; reflexivity).
    assert (Esks : Spec.base_collage.col_sks C = Spec.base_instance.inst_sks P)
      by (subst C; destruct J; reflexivity).
    pose proof HS as (( (_ & Hsig) & _) & _ & _ & Hatts & Hfks & _).
    pose proof HI as (_ & _ & Hgens & Hsks & _).
    split; [|split; [|split; [|split; [|split]]]].
    - intros f e E. rewrite swc_lk_sym, Esig in E.
      destruct (Spec.base_sig.sym_lookup Ty Sym Sym_eq_dec f _) as [[dom cod]|] eqn:E2;
        [|discriminate E].
      injection E as <-. apply swc_sig_lookup_maps in E2.
      exists dom, cod. split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (Hsig f dom cod (Proofs.base_term_type.maps_to_in _ _ _ E2))).
    - intros a e E. rewrite swc_lk_att, Eatts in E.
      destruct (assoc_lookup Att_eq_dec a _) as [[en ty]|] eqn:E2; [|discriminate E].
      injection E as <-. apply (Proofs.base_term_type.lk_some Att_eq_dec) in E2.
      exists en, ty. split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (Hatts a en ty (Proofs.base_term_type.maps_to_in _ _ _ E2))).
    - intros k e E. rewrite swc_lk_fk, Efks in E.
      destruct (assoc_lookup Fk_eq_dec k _) as [[en1 en2]|] eqn:E2; [|discriminate E].
      injection E as <-. apply (Proofs.base_term_type.lk_some Fk_eq_dec) in E2.
      exists en1, en2. split; [exact E2|]. split; [reflexivity|].
      exact (proj1 (Hfks k en1 en2 (Proofs.base_term_type.maps_to_in _ _ _ E2))).
    - intros g e E. rewrite swc_lk_gen, Egens in E.
      destruct (assoc_lookup Gen_eq_dec g _) as [en|] eqn:E2; [|discriminate E].
      injection E as <-. apply (Proofs.base_term_type.lk_some Gen_eq_dec) in E2.
      exists en. split; [exact E2|]. split; [reflexivity|].
      exact (Hgens g en (Proofs.base_term_type.maps_to_in _ _ _ E2)).
    - intros k e E. rewrite swc_lk_sk, Esks in E.
      destruct (assoc_lookup Sk_eq_dec k _) as [ty|] eqn:E2; [|discriminate E].
      injection E as <-. apply (Proofs.base_term_type.lk_some Sk_eq_dec) in E2.
      exists ty. split; [exact E2|]. split; [reflexivity|].
      exact (Hsks k ty (Proofs.base_term_type.maps_to_in _ _ _ E2)).
    - intros o ty e E. apply swc_lk_obj in E. destruct E as [-> Hin].
      split; [reflexivity|].
      apply swc_pdc_eqs_objs in Hin. destruct Hin as [Hin|Hin].
      + exact (swc_inst_objs P (o, ty) HS HI Hin).
      + exact (swc_accepted (o, ty) _ (HJ (o, ty) Hin)).
  Qed.

  (* Theorem 1 in the form used below: a sort pu_sort_with gives is a
     has_sort sort over the instance's declarations. *)
  Lemma swc_sort_with_has_sort (P : IP) js u s :
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_instance.inst_sch P) ->
    Spec.base_instance_check.inst_wf java_tys obj_test P ->
    (forall p, In p js ->
       Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts
            (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P))) p = true) ->
    Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En_eq_dec P js u = Some s ->
    has_sort obj_test (Spec.base_instance_check.ic_decls java_tys P) [] [] u (sws_sort s).
  Proof.
    intros HS HI Hjs H.
    apply (swc_kb_sound obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
             Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
             (Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_dec_collage P
                (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
                   (Spec.base_sig.sig_sorts
                      (Spec.base_collage.col_sig (Spec.base_collage.inst_collage P)))
                   [u])))).
    - apply swc_tbl_inst; [exact HS|exact HI|].
      intros p Hp. apply in_app_iff in Hp. destruct Hp as [Hp|Hp]; [exact (Hjs p Hp)|].
      unfold Spec.pi_universal.pu_term_values in Hp. apply filter_In in Hp. exact (proj2 Hp).
    - exact H.
  Qed.

End Inst.

Definition sort_with_check_agree_proof : sort_with_check_agree.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec T js u s HS HI Hjs H.
  pose proof (swc_sort_with_has_sort java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
    (Spec.base_transform.tf_dst T) js u s HS HI Hjs H) as Hs.
  unfold Spec.base_transform_check.tfc_dst_type, Spec.base_transform_shape.tsh_type.
  apply (proj2 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
    obj_test _ [] [] V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen2_eq_dec Sk2_eq_dec u (sws_sort s))).
  exact Hs.
Qed.

(* ------------------------------------------------------------------ *)
(* (C) Carrying a well-sorted source term over keeps its sort.         *)
(* ------------------------------------------------------------------ *)

Section Subst.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Local Abbreviation stm := (term V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation dtm := (term V Ty Sym Fk Att Gen2 Sk2 Obj).
  Local Abbreviation miss := (Spec.base_transform.tf_missing Gen1 Sk1).
  Local Abbreviation app := (Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec T).

  Fixpoint swc_go (xs : list stm) : list dtm + miss :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match app x with
        | inr e => inr e
        | inl y =>
            match swc_go xs' with
            | inl ys => inl (y :: ys)
            | inr e => inr e
            end
        end
    end.

  Lemma swc_apply_sym f args :
    app (t_sym f args) =
    match swc_go args with
    | inl ys => inl (t_sym f ys)
    | inr e => inr e
    end.
  Proof.
    simpl.
    match goal with |- match ?X with _ => _ end = match ?Y with _ => _ end =>
      replace X with Y; [reflexivity|] end.
    induction args as [|a args IH]; simpl; [reflexivity|].
    destruct (app a); [rewrite IH; reflexivity|reflexivity].
  Qed.

  Variable sg : Spec.base_sig.base_sig Ty Sym.
  Variable jt : list (Ty * Cls).
  Variable ens : list En.
  Variable atts : list (Att * (En * Ty)).
  Variable fks : list (Fk * (En * En)).
  Variable gens1 : list (Gen1 * En).
  Variable sks1 : list (Sk1 * Ty).
  Variable gens2 : list (Gen2 * En).
  Variable sks2 : list (Sk2 * Ty).

  Local Abbreviation D1 := (Build_term_decls sg jt ens atts fks gens1 sks1).
  Local Abbreviation D2 := (Build_term_decls sg jt ens atts fks gens2 sks2).

  Lemma swc_subst :
    (forall g en, maps_to gens1 g en -> exists u,
        Spec.base_transform.tf_gen_img Gen1_eq_dec T g = Some u
        /\ has_sort obj_test D2 [] [] u (s_en en)) ->
    (forall k ty, maps_to sks1 k ty -> exists u,
        Spec.base_transform.tf_sk_img Sk1_eq_dec T k = Some u
        /\ has_sort obj_test D2 [] [] u (s_ty ty)) ->
    forall (t : stm) s, has_sort obj_test D1 [] [] t s ->
      exists l, app t = inl l /\ has_sort obj_test D2 [] [] l s.
  Proof.
    intros Hgen Hsk t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun t => forall s, has_sort obj_test D1 [] [] t s ->
        exists l, app t = inl l /\ has_sort obj_test D2 [] [] l s)
      _ _ _ _ _ _ _ t); clear t.
    - intros x s H. inversion H; subst;
        match goal with Hm : maps_to [] _ _ |- _ => destruct (swc_maps_nil _ _ Hm) end.
    - intros f args IH s H.
      inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
      assert (Hgo : exists ys, swc_go args = inl ys /\
                Forall2 (fun u d => has_sort obj_test D2 [] [] u (s_ty d)) ys dom).
      { clear - IH HF. revert dom HF.
        induction IH as [|a args Ha _ IH']; intros dom HF;
          inversion HF as [|a' d args' dom' Had HF']; subst.
        - exists []. split; [reflexivity|constructor].
        - destruct (Ha _ Had) as (y & Ey & Hy).
          destruct (IH' dom' HF') as (ys & Eys & Hys).
          exists (y :: ys). split; [simpl; rewrite Ey, Eys; reflexivity|constructor; assumption]. }
      destruct Hgo as (ys & Eys & Hys).
      exists (t_sym f ys). split; [rewrite swc_apply_sym, Eys; reflexivity|].
      eapply hs_sym; [exact Hm|exact Hys|exact Hd].
    - intros a arg IH s H. inversion H; subst.
      match goal with
      | Hm : maps_to _ a (?en, ?ty), Ha : has_sort _ _ _ _ arg _,
        Hd : sort_declared _ _ |- _ =>
        destruct (IH _ Ha) as (l & El & Hl);
        exists (t_att a l); split; [simpl; rewrite El; reflexivity|];
        eapply hs_att; [exact Hm|exact Hl|exact Hd]
      end.
    - intros k arg IH s H. inversion H; subst.
      match goal with
      | Hm : maps_to _ k (?en1, ?en2), Ha : has_sort _ _ _ _ arg _,
        Hd : sort_declared _ _ |- _ =>
        destruct (IH _ Ha) as (l & El & Hl);
        exists (t_fk k l); split; [simpl; rewrite El; reflexivity|];
        eapply hs_fk; [exact Hm|exact Hl|exact Hd]
      end.
    - intros g s H. inversion H; subst.
      match goal with Hm : maps_to _ g ?en |- _ =>
        destruct (Hgen g en Hm) as (u & Hu & Hus);
        exists u; split; [|exact Hus];
        simpl; unfold Spec.base_transform.tf_gen_img in *; rewrite Hu; reflexivity
      end.
    - intros k s H. inversion H; subst.
      match goal with Hm : maps_to _ k ?ty |- _ =>
        destruct (Hsk k ty Hm) as (u & Hu & Hus);
        exists u; split; [|exact Hus];
        simpl; unfold Spec.base_transform.tf_sk_img in *; rewrite Hu; reflexivity
      end.
    - intros o ty s H. inversion H; subst.
      exists (t_obj o ty). split; [reflexivity|].
      eapply hs_obj; eassumption.
  Qed.

End Subst.

Definition sort_with_check_eqs_sorted_proof : sort_with_check_eqs_sorted.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec T js Hsch HS HI Heqs Hjs Hgen Hsk e He.
  destruct (Heqs e He) as (s & Hl & Hr).
  pose proof Hl as Hl'. pose proof Hr as Hr'.
  unfold Spec.base_instance_check.ic_has_sort, Spec.base_instance_check.ic_decls in Hl', Hr'.
  rewrite Hsch in Hl', Hr'.
  assert (Hg : forall g en,
    maps_to (Spec.base_instance.inst_gens (Spec.base_transform.tf_src T)) g en ->
    exists u, Spec.base_transform.tf_gen_img Gen1_eq_dec T g = Some u
      /\ has_sort obj_test
           (Spec.base_instance_check.ic_decls java_tys (Spec.base_transform.tf_dst T))
           [] [] u (s_en en)).
  { intros g en Hm. destruct (Hgen g en Hm) as (u & Hu & Hus).
    exists u. split; [exact Hu|].
    exact (swc_sort_with_has_sort java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.base_transform.tf_dst T) js u (inr en) HS HI Hjs Hus). }
  assert (Hk : forall k ty,
    maps_to (Spec.base_instance.inst_sks (Spec.base_transform.tf_src T)) k ty ->
    exists u, Spec.base_transform.tf_sk_img Sk1_eq_dec T k = Some u
      /\ has_sort obj_test
           (Spec.base_instance_check.ic_decls java_tys (Spec.base_transform.tf_dst T))
           [] [] u (s_ty ty)).
  { intros k ty Hm. destruct (Hsk k ty Hm) as (u & Hu & Hus).
    exists u. split; [exact Hu|].
    exact (swc_sort_with_has_sort java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.base_transform.tf_dst T) js u (inl ty) HS HI Hjs Hus). }
  destruct (swc_subst obj_test Gen1_eq_dec Sk1_eq_dec T _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hl')
    as (l & El & Hld).
  destruct (swc_subst obj_test Gen1_eq_dec Sk1_eq_dec T _ _ _ _ _ _ _ _ _ Hg Hk _ _ Hr')
    as (r & Er & Hrd).
  exists l, r, s.
  split; [split; [exact El|exact Er]|].
  unfold Spec.base_transform_check.tfc_dst_type, Spec.base_transform_shape.tsh_type,
    Spec.base_transform_check.tfc_src_type.
  split; [|split; [|split]];
    apply (proj2 (Proofs.base_term_type.term_type_correct_proof _ _ _ _ _ _ _ _ _ _
      obj_test _ [] [] V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      _ _ _ s)); assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The check makes no type complaint.                                  *)
(* ------------------------------------------------------------------ *)

Lemma swc_tfc_sort_eqb_refl {Ty En : Type}
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y}) (s : sort Ty En) :
  Spec.base_transform_check.tfc_sort_eqb Ty_eq_dec En_eq_dec s s = true.
Proof.
  unfold Spec.base_transform_check.tfc_sort_eqb, sort_eqb.
  destruct s as [a|a]; [destruct (Ty_eq_dec a a)|destruct (En_eq_dec a a)];
    congruence.
Qed.

Section Passes.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable T : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Variable dp : Spec.base_decide.built V Ty En Sym Fk Att Gen2 Sk2 Obj.

  Local Abbreviation ieq := (Spec.base_instance.inst_eq V Ty Sym Fk Att Gen1 Sk1 Obj).

  Definition swc_sorted (e : ieq) : Prop :=
    exists l r s,
      Spec.base_transform_check.tfc_images Gen1_eq_dec Sk1_eq_dec T e l r
      /\ Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
           Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
           Sk2_eq_dec T l = type_ok s
      /\ Spec.base_transform_check.tfc_dst_type java_tys obj_test V_eq_dec
           Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec
           Sk2_eq_dec T r = type_ok s
      /\ Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
           Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
           Sk1_eq_dec T (Spec.base_instance.ieq_lhs e) = type_ok s
      /\ Spec.base_transform_check.tfc_src_type java_tys obj_test V_eq_dec
           Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
           Sk1_eq_dec T (Spec.base_instance.ieq_rhs e) = type_ok s.

  Lemma swc_pass1_none (l : list ieq) :
    (forall e, In e l -> swc_sorted e) ->
    Spec.base_transform_check.tfc_pass1 java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec T l = None.
  Proof.
    induction l as [|e l IH]; intro H; [reflexivity|].
    cbn [Spec.base_transform_check.tfc_pass1].
    destruct (H e (or_introl eq_refl)) as (a & b & s & [E1 E2] & Da & Db & _ & _).
    unfold Spec.base_transform_check.tfc_pass1_one.
    rewrite E1, E2, Da, Db, swc_tfc_sort_eqb_refl.
    apply IH. intros e' He'. exact (H e' (or_intror He')).
  Qed.

  Lemma swc_pass2_benign (l : list ieq) :
    (forall e, In e l -> swc_sorted e) ->
    match Spec.base_transform_check.tfc_pass2 java_tys obj_test V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec dp T l with
    | None => True
    | Some err => sws_no_type_error (Spec.base_transform_check.tfc_bad err) = true
    end.
  Proof.
    induction l as [|e l IH]; intro H; [exact I|].
    cbn [Spec.base_transform_check.tfc_pass2].
    destruct (H e (or_introl eq_refl)) as (a & b & s & [E1 E2] & Da & Db & Sa & Sb).
    unfold Spec.base_transform_check.tfc_pass2_one, Spec.base_transform_check.tfc_pass1_one.
    rewrite E1, E2, Da, Db, swc_tfc_sort_eqb_refl.
    cbv beta iota.
    rewrite Sa, Sb, !swc_tfc_sort_eqb_refl.
    destruct (Spec.base_transform_check.tfc_ask dp a b); [|reflexivity|reflexivity].
    apply IH. intros e' He'. exact (H e' (or_intror He')).
  Qed.

End Passes.

Definition sort_with_check_no_type_error_proof : sort_with_check_no_type_error.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
    Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec T js dont_validate dp
    Hsch HS HI Heqs Hjs Hgen Hsk.
  pose proof (sort_with_check_eqs_sorted_proof V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2
    Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec T js
    Hsch HS HI Heqs Hjs Hgen Hsk) as Hall.
  unfold Spec.base_transform_check.tf_eqs_check.
  rewrite (swc_pass1_none java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T _ Hall).
  destruct dont_validate; [reflexivity|].
  pose proof (swc_pass2_benign java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T dp _ Hall) as Hp.
  destruct (Spec.base_transform_check.tfc_pass2 _ _ _ _ _ _ _ _ _ _ _ _ dp T _);
    [exact Hp|reflexivity].
Qed.

Print Assumptions sort_with_check_agree_proof.
Print Assumptions sort_with_check_eqs_sorted_proof.
Print Assumptions sort_with_check_no_type_error_proof.
