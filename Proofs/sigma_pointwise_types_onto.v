(* Helper for piece sigma-pointwise: proof of the gap pw_ty_gap_onto of
   Proofs/sigma_pointwise_types.v (every term of type tau of J, external
   values as constants, is J-provably equal to the translation of a term
   of type tau of I). Induction on the J-term (claim, Section Onto):
   - function symbols: argument by argument, the typeside is shared;
   - attributes a(w0): w0 is an entity term, so sigma_pw_onto gives
     w0 = tr(u0) in J; is_dopf lifts a(v) to a source term g, and
     a(w0) = a(tr u0) = trans(g)[tr u0] = tr(g[u0]) (pa_lift_ty,
     pa_trs_ty of Proofs/sigma_pointwise_types_pa.v);
   - external values: those of J's equations pass the source class test
     (they come from the target schema, the typeside, or translations
     of I's equations, whose values come from I or attribute images);
   - skolems: J has the skolems of I.
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.base_decide_sound Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_lpa.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_pointwise_types_or
  Proofs.sigma_pointwise_types_pa Proofs.sigma_pw_onto Proofs.sigma_pw_reflect_pl.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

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

Ltac incl_tac := let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; rewrite ?in_app_iff in *; tauto.

(* ------------------------------------------------------------------ *)
(* External values of substitutions, lifts, paths and translations.    *)
(* ------------------------------------------------------------------ *)
Section ObjsT.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd : forall x y : V, {x = y} + {x <> y}}.
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).

  Lemma objs_subst1 : forall x (r t : tm) p,
    In p (term_objs (term_subst1 Vd x r t)) ->
    In p (term_objs r) \/ In p (term_objs t).
  Proof.
    intros x r t. revert t.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall p, In p (term_objs (term_subst1 Vd x r t)) ->
         In p (term_objs r) \/ In p (term_objs t)) _ _ _ _ _ _ _).
    - intros y p H. cbn [term_subst1] in H.
      destruct (Vd x y); [left; exact H | destruct H].
    - intros f args HF p H. cbn [term_subst1 term_objs] in H |- *.
      apply in_flat_map in H. destruct H as [a [Ha Hp]].
      apply in_map_iff in Ha. destruct Ha as [a0 [<- Ha0]].
      rewrite Forall_forall in HF.
      destruct (HF a0 Ha0 p Hp) as [H|H]; [left; exact H|].
      right. apply in_flat_map. exists a0. split; assumption.
    - intros a arg IH p H. exact (IH p H).
    - intros k arg IH p H. exact (IH p H).
    - intros g p H. right. exact H.
    - intros s p H. right. exact H.
    - intros o ty p H. right. exact H.
  Qed.

  Lemma objs_fold : forall (path : list Fk) (r : tm),
    term_objs (fold_left (fun r k => t_fk k r) path r) = term_objs r.
  Proof.
    intros path. induction path as [|k path IH]; intros r; [reflexivity|].
    cbn [fold_left]. rewrite IH. reflexivity.
  Qed.
End ObjsT.

Section StlEq.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.

  Lemma stl_eq : forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
    sch_term_lift (Gen := Gen) (Sk := Sk) t = col_sch_lift (Gen := Gen) (Sk := Sk) t.
  Proof. intros t. reflexivity. Qed.

  Lemma objs_stl : forall t : term V Ty Sym Fk Att Empty_set Empty_set Obj,
    term_objs (sch_term_lift (Gen := Gen) (Sk := Sk) t) = term_objs t.
  Proof. intros t. rewrite stl_eq. apply objs_sch_lift. Qed.
End StlEq.

Section TrObjs.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tr := (map_trans_term Vd Fk1d Att1d M).

  Fixpoint trlO (l : list tm1) : sum (list tm2) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match tr x with
        | tr_err e => inr e
        | tr_ok r =>
            match trlO l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Lemma trS : forall f args,
    tr (t_sym f args) =
    match trlO args with inr e => tr_err e | inl rs => tr_ok (t_sym f rs) end.
  Proof.
    intros f args. cbn [map_trans_term].
    assert (E : forall l : list tm1,
      (fix trans_args (l0 : list tm1) {struct l0}
         : sum (list tm2) (trans_error Fk1 Att1) :=
         match l0 with
         | [] => inl []
         | x :: l' =>
             match tr x with
             | tr_err e => inr e
             | tr_ok r =>
                 match trans_args l' with
                 | inr e => inr e
                 | inl rs => inl (r :: rs)
                 end
             end
         end) l = trlO l).
    { induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. }
    rewrite E. reflexivity.
  Qed.

  Lemma trlO_in : forall l us w, trlO l = inl us -> In w us ->
    exists a, In a l /\ tr a = tr_ok w.
  Proof.
    induction l as [|a l IH]; intros us w H Hw.
    - cbn in H. injection H as <-. destruct Hw.
    - cbn [trlO] in H.
      destruct (tr a) as [r|e] eqn:Ea; [|discriminate].
      destruct (trlO l) as [rs|e] eqn:El; [|discriminate].
      injection H as <-. destruct Hw as [<-|Hw].
      + exists a. split; [left; reflexivity | exact Ea].
      + destruct (IH rs w eq_refl Hw) as [b [Hb Eb]].
        exists b. split; [right; exact Hb | exact Eb].
  Qed.

  Lemma objs_tr : forall (u : tm1) (u' : tm2) p, tr u = tr_ok u' ->
    In p (term_objs u') ->
    In p (term_objs u) \/
    exists a img, In (a, img) (map_atts M) /\ In p (term_objs (ai_term img)).
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun u => forall (u' : tm2) p, tr u = tr_ok u' ->
        In p (term_objs u') ->
        In p (term_objs u) \/
        exists a img, In (a, img) (map_atts M) /\ In p (term_objs (ai_term img)))
      _ _ _ _ _ _ _).
    - intros x u' p H Hp. cbn in H. injection H as <-. left. exact Hp.
    - intros f args HF u' p H Hp. rewrite trS in H.
      destruct (trlO args) as [us|e] eqn:E; [|discriminate].
      injection H as <-. cbn [term_objs] in Hp.
      apply in_flat_map in Hp. destruct Hp as [w [Hw Hpw]].
      destruct (trlO_in args us w E Hw) as [a [Ha Ea]].
      rewrite Forall_forall in HF.
      destruct (HF a Ha w p Ea Hpw) as [H|H]; [|right; exact H].
      left. cbn [term_objs]. apply in_flat_map. exists a. split; assumption.
    - intros a arg IH u' p H Hp. cbn [map_trans_term] in H.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|e] eqn:Er; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ei; [|discriminate].
      injection H as <-.
      apply objs_subst1 in Hp. destruct Hp as [Hp|Hp].
      + exact (IH r p eq_refl Hp).
      + right. exists a, img. split.
        * exact (Proofs.sigma_pw_onto.lk_in_gen Att1d _ _ _ Ei).
        * rewrite objs_stl in Hp. exact Hp.
    - intros k arg IH u' p H Hp. cbn [map_trans_term] in H.
      destruct (map_trans_term Vd Fk1d Att1d M arg) as [r|e] eqn:Er; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[x path]|] eqn:Ei; [|discriminate].
      injection H as <-. unfold apply_path in Hp. rewrite objs_fold in Hp.
      exact (IH r p eq_refl Hp).
    - intros g u' p H Hp. cbn in H. injection H as <-. left. exact Hp.
    - intros s u' p H Hp. cbn in H. injection H as <-. left. exact Hp.
    - intros o ty u' p H Hp. cbn in H. injection H as <-. left. exact Hp.
  Qed.
End TrObjs.

(* ------------------------------------------------------------------ *)
(* Entity-sorted terms need no external values; argument lists.        *)
(* ------------------------------------------------------------------ *)
Section Strip.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ks := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PA := (provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma strip_en : forall (C : col) L (w : tm) e,
    ks (kb_syms (with_lits (col_to_kb C) L)) [] w = Some (inr e) ->
    ks (kb_syms (col_to_kb C)) [] w = Some (inr e).
  Proof.
    intros C L.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun w => forall e, ks (kb_syms (with_lits (col_to_kb C) L)) [] w = Some (inr e) ->
         ks (kb_syms (col_to_kb C)) [] w = Some (inr e)) _ _ _ _ _ _ _).
    - intros x e H. cbn in H. discriminate.
    - intros f args _ e H. exfalso.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 _]].
      rewrite lkX in H1 by discriminate. rewrite lk_symI in H1.
      destruct (assoc_lookup Symd f (sig_syms (col_sig C))) as [[d c]|];
        congruence.
    - intros a arg _ e H. exfalso.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [H1 _]].
      rewrite lkX in H1 by discriminate. rewrite lk_attI in H1.
      destruct (assoc_lookup Attd a (col_atts C)) as [[x y]|]; congruence.
    - intros k arg IH e H.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 H2]].
      rewrite lkX in H1 by discriminate. rewrite ks_fk in H1.
      destruct (assoc_lookup Fkd k (col_fks C)) as [[a b]|] eqn:E; [|discriminate].
      injection H1 as E1 E2. subst s0 b.
      apply (ksort_fk_intro _ _ _ _ (inr a)).
      + rewrite ks_fk, E. reflexivity.
      + exact (IH _ H2).
    - intros g e H. cbn [kb_sort] in H |- *. rewrite lkX in H by discriminate.
      exact H.
    - intros sk e H. exfalso. cbn [kb_sort] in H. rewrite lkX in H by discriminate.
      rewrite ks_sk in H.
      destruct (assoc_lookup Skd sk (col_sks C)); cbn in H; congruence.
    - intros o ty e H. exfalso. apply ksort_obj_inv in H. apply lkO_out in H.
      destruct H as [E _]. congruence.
  Qed.

  Lemma pa_mono : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) L1 L2,
    incl L1 L2 -> forall c ts us,
    PA (with_lits th L1) c ts us -> PA (with_lits th L2) c ts us.
  Proof.
    intros th L1 L2 Hi c ts us H.
    induction H as [c|c t u ts us Hp _ IH].
    - apply pa_nil.
    - apply pa_cons; [|exact IH].
      exact (Proofs.sigma_pw_reflect_pl.pvL_mono th L1 L2 Hi _ _ _ Hp).
  Qed.

  Lemma pa_sorts : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) c ts us,
    PA th c ts us -> forall ss,
    Forall2 (fun a x => ks (kb_syms th) c a = Some x) ts ss ->
    Forall2 (fun a x => ks (kb_syms th) c a = Some x) us ss.
  Proof.
    intros th c ts us H.
    induction H as [c|c t u ts us Hp _ IH]; intros ss Hf.
    - inversion Hf. constructor.
    - inversion Hf as [|x0 y0 l0 l0' Hh Ht]; subst.
      destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp)
        as [_ [s [H1 H2]]].
      unfold sort_of in H1, H2.
      constructor; [congruence | exact (IH _ Ht)].
  Qed.
End Strip.

Lemma Forall2_in_r {A B : Type} (R : A -> B -> Prop) l1 l2 b :
  Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intros H; induction H as [|x y l1' l2' Hxy _ IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists x. split; [left; reflexivity | exact Hxy].
  - destruct (IH Hin) as [a [Ha Ra]]. exists a. split; [right; exact Ha | exact Ra].
Qed.

(* ------------------------------------------------------------------ *)
(* The external values of J's equations pass the source class test.    *)
(* ------------------------------------------------------------------ *)
Section JObjs.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Hws2 : sch_wf java_tys obj_test (map_dst M).
  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable Hwf : map_wf java_tys obj_test fk_var M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term Vd Fk1d Att1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
          map_trans_term Vd Fk1d Att1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J).

  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).

  Lemma ETs1 : ts_sig (sch_ts (map_dst M)) = ts_sig (sch_ts (inst_sch I)).
  Proof. rewrite Hsch, Hts. reflexivity. Qed.

  Lemma lok1_att : forall a img p, In (a, img) (map_atts M) ->
    In p (term_objs (ai_term img)) -> lok1 p.
  Proof.
    intros a img p Hq Hp.
    pose proof Hwf as W. destruct W as (_ & _ & _ & _ & _ & W6 & _).
    destruct (W6 a img Hq) as [en' [ty' [_ [_ H3]]]].
    assert (HP : objP obj_test (dst_decls java_tys M) p)
      by exact (hs_objs obj_test _ _ _ _ _ H3 p Hp).
    refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
      [reflexivity | exact ETs1].
  Qed.

  Lemma lok1_ieqI : forall q p, In q (inst_eqs I) ->
    In p (term_objs (ieq_lhs q)) \/ In p (term_objs (ieq_rhs q)) -> lok1 p.
  Proof.
    intros q p Hq Hp.
    pose proof Hiwf as W. destruct W as (_ & _ & _ & _ & Hiq).
    destruct (Hiq q Hq) as [s [Hl Hr]].
    assert (HP : objP obj_test (ic_decls java_tys I) p)
      by (destruct Hp as [Hp|Hp];
          [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
          |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
    refine (lok_of_objP java_tys obj_test _ _ p _ _ HP); reflexivity.
  Qed.

  Lemma lok1_J : forall p, In p (col_objs (inst_collage J)) -> lok1 p.
  Proof.
    intros p Hp. unfold col_objs in Hp. apply in_flat_map in Hp.
    destruct Hp as [e [He Hp]].
    cbn [inst_collage col_eqs sch_collage] in He.
    rewrite !in_app_iff in He. destruct He as [[He|He]|He];
      apply in_map_iff in He; destruct He as [q [<- Hq]].
    - cbn [sch_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_sch_lift in Hp.
      rewrite HJ in Hq.
      pose proof Hws2 as W. destruct W as (_ & _ & _ & _ & _ & Heqw).
      destruct (Heqw q Hq) as [_ [s [Hl Hr]]].
      apply in_app_iff in Hp.
      assert (HP : objP obj_test (sch_decls java_tys (map_dst M)) p)
        by (destruct Hp as [Hp|Hp];
            [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
            |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
      refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
        [reflexivity | exact ETs1].
    - cbn [ts_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_ts_lift in Hp.
      rewrite HJ in Hq.
      pose proof Hws2 as W. destruct W as ([_ Htw] & _).
      destruct (Htw q Hq) as [_ [_ [ty [Hl Hr]]]].
      apply in_app_iff in Hp.
      assert (HP : objP obj_test (ts_decls java_tys (ts_sig (sch_ts (map_dst M)))) p)
        by (destruct Hp as [Hp|Hp];
            [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
            |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
      refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
        [reflexivity | exact ETs1].
    - cbn [inst_eq_to_col ceq_lhs ceq_rhs] in Hp.
      destruct (Forall2_in_r _ _ _ _ Heqs Hq) as [q0 [Hq0 [E1 E2]]].
      apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
      + destruct (objs_tr M _ _ p E1 Hp) as [H|[a [img [Ha H]]]].
        * exact (lok1_ieqI q0 p Hq0 (or_introl H)).
        * exact (lok1_att a img p Ha H).
      + destruct (objs_tr M _ _ p E2 Hp) as [H|[a [img [Ha H]]]].
        * exact (lok1_ieqI q0 p Hq0 (or_intror H)).
        * exact (lok1_att a img p Ha H).
  Qed.
End JObjs.

(* ------------------------------------------------------------------ *)
(* The claim, by induction on the J-term.                              *)
(* ------------------------------------------------------------------ *)
Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,    {x = y} + {x <> y}}.
  Context {E1d  : forall x y : En1,  {x = y} + {x <> y}}.
  Context {F1d  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {A1d  : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Syd  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {E2d  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {F2d  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {A2d  : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gd   : forall x y : Gen,  {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Od   : forall x y : Obj,  {x = y} + {x <> y}}.

  Local Abbreviation E0 := empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation kss1 := (kb_sort Vd Tyd Syd F1d A1d E0 E0 Od E1d).
  Local Abbreviation PV2 := (provable Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation PA2 := (provable_args Vd Tyd Syd F2d A2d Gd Skd Od E2d).
  Local Abbreviation PVs2 := (provable Vd Tyd Syd F2d A2d E0 E0 Od E2d).

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable fk_var : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.

  Local Abbreviation tr := (map_trans_term Vd F1d A1d M).
  Local Abbreviation lok1 := (lit_ok java_tys obj_test (inst_sch I)).
  Local Abbreviation lok2 := (lit_ok java_tys obj_test (inst_sch J)).
  Local Abbreviation TH1 := (fun L => with_lits (col_to_kb (inst_collage I)) L).
  Local Abbreviation TH2 := (fun L => with_lits (col_to_kb (inst_collage J)) L).

  Variable Hts : sch_ts (map_src M) = sch_ts (map_dst M).
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hsk : inst_sks J = inst_sks I.
  Variable Hdopf : is_dopf Vd Tyd Syd E1d F1d A1d E2d F2d A2d Od java_tys obj_test M.
  Variable HLOK : forall p, lok2 p -> lok1 p.
  Variable HJO : forall p, In p (col_objs (inst_collage J)) -> lok1 p.
  Variable ONTO : forall (t : En2) (w : tm2),
    ks2 (kb_syms (col_to_kb (inst_collage J))) [] w = Some (inr t) ->
    exists s (u : tm1) (w' : tm2),
      In s (fibre E1d E2d M t) /\
      ks1 (kb_syms (col_to_kb (inst_collage I))) [] u = Some (inr s) /\
      tr u = tr_ok w' /\
      PV2 (col_to_kb (inst_collage J)) [] w w'.
  Variable LIFT : forall (W : list (Obj * Ty)) (v : V) (t : En2)
      (g' f : sch_term V Ty Sym Fk2 Att2 Obj),
    Forall (lit_ok java_tys obj_test (map_dst M)) W ->
    PVs2 (with_lits (sch_theory (map_dst M)) W) [(v, inr t)] g' f ->
    exists L, Forall lok2 L /\
      PV2 (with_lits (col_to_kb (inst_collage J)) L) [(v, inr t)]
        (col_sch_lift (Gen := Gen) (Sk := Sk) g')
        (col_sch_lift (Gen := Gen) (Sk := Sk) f).
  Variable TRS : forall (s : En1) (v : V) (g : sch_term V Ty Sym Fk1 Att1 Obj)
      (L1 : list (Obj * Ty)) (tau' : Ty) (r : tm1) (w : tm2)
      (g' : sch_term V Ty Sym Fk2 Att2 Obj),
    Forall (lit_ok java_tys obj_test (map_src M)) L1 ->
    kss1 (kb_syms (with_lits (sch_theory (map_src M)) L1)) [(v, inr s)] g
      = Some (inl tau') ->
    trans_sch Vd F1d A1d M g = tr_ok g' ->
    ks1 (kb_syms (col_to_kb (inst_collage I))) [] r = Some (inr s) ->
    tr r = tr_ok w ->
    tr (tm_subst (fun _ => r) (sch_term_lift g)) =
    tr_ok (tm_subst (fun _ => w) (col_sch_lift (Gen := Gen) (Sk := Sk) g')).

  Lemma sigIJ : sig_syms (col_sig (inst_collage I)) = sig_syms (col_sig (inst_collage J)).
  Proof.
    change (sig_syms (ts_sig (sch_ts (inst_sch I))) = sig_syms (ts_sig (sch_ts (inst_sch J)))).
    rewrite Hsch, HJ, Hts. reflexivity.
  Qed.

  Definition CLAIM (w : tm2) : Prop :=
    forall L2 tau, Forall lok2 L2 ->
    ks2 (kb_syms (TH2 L2)) [] w = Some (inl tau) ->
    exists (u : tm1) (u' : tm2) L1 L3,
      Forall lok1 L1 /\ ks1 (kb_syms (TH1 L1)) [] u = Some (inl tau) /\
      tr u = tr_ok u' /\ Forall lok2 L3 /\ PV2 (TH2 (L2 ++ L3)) [] w u'.

  Lemma claim : forall w, CLAIM w.
  Proof.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Gen Sk Obj CLAIM _ _ _ _ _ _ _);
      unfold CLAIM; cbv beta.
    - (* var *) intros x L2 tau _ H. cbn in H. discriminate.
    - (* sym *) intros f args HF L2 tau HL2 H.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [Hl HA]].
      rewrite lkX in Hl by discriminate. rewrite lk_symI in Hl.
      destruct (assoc_lookup Syd f (sig_syms (col_sig (inst_collage J)))) as [[dd cod]|] eqn:Ea;
        [|discriminate].
      injection Hl as Ess Ecod. subst ss cod.
      assert (Hargs : forall (tys : list Ty) args0, incl args0 args ->
        Forall2 (fun a x => ks2 (kb_syms (with_lits (col_to_kb (inst_collage J)) L2)) [] a = Some x)
          args0 (map inl tys) ->
        exists (us : list tm1) (us' : list tm2) L1 L3,
          Forall lok1 L1 /\
          Forall2 (fun a x => ks1 (kb_syms (with_lits (col_to_kb (inst_collage I)) L1)) [] a = Some x)
            us (map inl tys) /\
          trlO (Vd:=Vd) (Fk1d:=F1d) (Att1d:=A1d) M us = inl us' /\ Forall lok2 L3 /\
          PA2 (with_lits (col_to_kb (inst_collage J)) (L2 ++ L3)) [] args0 us').
      { clear H HA Ea.
        induction tys as [|ty tys IH]; intros args0 Hi HA0; cbn [map] in HA0 |- *.
        - inversion HA0; subst.
          exists [], [], [], []. split; [constructor|]. split; [constructor|].
          split; [reflexivity|]. split; [constructor|]. apply pa_nil.
        - inversion HA0 as [|a x args1 ss1 Ha HA1]; subst.
          rewrite Forall_forall in HF.
          destruct (HF a (Hi a (or_introl eq_refl)) L2 ty HL2 Ha)
            as [ua [ua' [La1 [La3 [HLa1 [Ka [Ta [HLa3 Pa]]]]]]]].
          destruct (IH args1 (fun y Hy => Hi y (or_intror Hy)) HA1)
            as [us [us' [Lb1 [Lb3 [HLb1 [Kb [Tb [HLb3 Pb]]]]]]]].
          exists (ua :: us), (ua' :: us'), (La1 ++ Lb1), (La3 ++ Lb3).
          split; [apply Forall_app; split; assumption|].
          split.
          + constructor.
            * refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ La1 (La1 ++ Lb1) _ _ _ _ Ka).
              incl_tac.
            * eapply Forall2_impl; [|exact Kb]. intros a0 x0 K0.
              refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ Lb1 (La1 ++ Lb1) _ _ _ _ K0).
              incl_tac.
          + split; [cbn [trlO]; rewrite Ta, Tb; reflexivity|].
            split; [apply Forall_app; split; assumption|].
            apply pa_cons.
            * refine (Proofs.sigma_pw_reflect_pl.pvL_mono _ (L2 ++ La3) (L2 ++ (La3 ++ Lb3)) _ _ _ _ Pa).
              incl_tac.
            * refine (pa_mono _ (L2 ++ Lb3) (L2 ++ (La3 ++ Lb3)) _ _ _ _ Pb). incl_tac. }
      destruct (Hargs dd args (incl_refl _) HA)
        as [us [us' [L1 [L3 [HL1 [Kus [Tus [HL3 Pus]]]]]]]].
      exists (t_sym f us), (t_sym f us'), L1, L3.
      split; [exact HL1|]. split.
      + apply ksort_sym_intro with (ss := map inl dd); [|exact Kus].
        rewrite lkX by discriminate. rewrite lk_symI, sigIJ, Ea. reflexivity.
      + split; [rewrite trS, Tus; reflexivity|]. split; [exact HL3|].
        apply pv_sym with (s := inl tau).
        * intros ? ? Hx; destruct Hx.
        * exact Pus.
        * unfold sort_of.
          refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ L2 (L2 ++ L3) _ _ _ _ H). incl_tac.
        * unfold sort_of. apply ksort_sym_intro with (ss := map inl dd).
          -- rewrite lkX by discriminate. rewrite lk_symI, Ea. reflexivity.
          -- apply (pa_sorts _ _ _ _ Pus). eapply Forall2_impl; [|exact HA].
             intros a0 x0 K0.
             refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ L2 (L2 ++ L3) _ _ _ _ K0). incl_tac.
    - (* att *) intros a arg _ L2 tau HL2 H.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s0 [Hl Harg]].
      rewrite lkX in Hl by discriminate. rewrite lk_attI in Hl.
      destruct (assoc_lookup A2d a (col_atts (inst_collage J))) as [[t ty]|] eqn:Ea;
        [|discriminate].
      injection Hl as Es0 Ety. subst s0 ty.
      assert (Hst : ks2 (kb_syms (col_to_kb (inst_collage J))) [] arg = Some (inr t))
        by exact (strip_en _ L2 arg t Harg).
      destruct (ONTO t arg Hst) as [s [u0 [w0 [Hfib [Hu0 [Htr0 Hpv0]]]]]].
      unfold fibre in Hfib. rewrite filter_In, nodup_In in Hfib.
      destruct Hfib as [Hens Hm].
      destruct (map_en_img E1d M s) as [t'|] eqn:Ei; [|discriminate].
      destruct (E2d t' t) as [->|]; [|discriminate].
      assert (Ea' : assoc_lookup A2d a (sch_atts (map_dst M)) = Some (t, tau)).
      { rewrite <- HJ. exact Ea. }
      assert (Hls : lit_sort Vd Tyd Syd F2d A2d E0 E0 Od E2d (sch_theory (map_dst M))
                 (lit_ok java_tys obj_test (map_dst M)) [(fk_var, inr t)]
                 (t_att a (t_var fk_var)) (inl tau)).
      { exists []. split; [constructor|]. unfold sort_of.
        apply ksort_att_intro with (s0 := inr t).
        - rewrite lkX by discriminate. unfold sch_theory. rewrite lk_attI.
          change (col_atts (sch_collage (Gen := Empty_set) (Sk := Empty_set) (map_dst M)))
            with (sch_atts (map_dst M)).
          rewrite Ea'. reflexivity.
        - cbn [kb_sort ctx_lookup]. destruct (Vd fk_var fk_var) as [_|n];
            [reflexivity | exfalso; exact (n eq_refl)]. }
      destruct (Hdopf s t fk_var (t_att a (t_var fk_var)) (inl tau) Hens Ei Hls)
        as [[s1 [g [HLs [Himg1 [g' [Htg HLp]]]]]] _].
      assert (Es1 : s1 = inl tau).
      { destruct s1 as [ty1|e1]; cbn in Himg1.
        - injection Himg1 as ->. reflexivity.
        - destruct (map_en_img E1d M e1); discriminate. }
      subst s1.
      destruct HLp as [W [HW P]].
      destruct (LIFT W fk_var t g' _ HW P) as [L3 [HL3 P3]].
      destruct HLs as [L1 [HL1 K]].
      pose proof (TRS s fk_var g L1 tau u0 w0 g' HL1 K Htg Hu0 Htr0) as Etr.
      pose proof (Proofs.sigma_pointwise_types_pa.SORTall (Gend := Gd) (Skd := Skd)
                    (map_src M) I Hsch L1 g _ _ K) as K1.
      exists (tm_subst (fun _ => u0) (sch_term_lift g)),
             (tm_subst (fun _ => w0) (col_sch_lift (Gen := Gen) (Sk := Sk) g')), L1, L3.
      split; [rewrite Hsch; exact HL1|]. split.
      + rewrite stl_eq.
        assert (Hm1 : ctx_morphism Vd Tyd Syd F1d A1d Gd Skd Od E1d
                        (with_lits (col_to_kb (inst_collage I)) L1) [] [(fk_var, inr s)]
                        (fun _ => u0)).
        { intros x0 s3 Hx0. unfold sort_of in Hx0 |- *. cbn [kb_sort ctx_lookup] in Hx0.
          destruct (Vd x0 fk_var); [|discriminate].
          injection Hx0 as <-. exact (Proofs.sigma_pointwise_types_pa.ks_lits _ L1 _ _ _ Hu0). }
        pose proof (sort_subst V Ty En1 Sym Fk1 Att1 Gen Sk Obj Vd Tyd Syd F1d A1d Gd Skd Od E1d
                      _ [] [(fk_var, inr s)] (fun _ => u0) Hm1
                      (col_sch_lift (Gen := Gen) (Sk := Sk) g)) as A.
        unfold sort_of in A. rewrite A; [exact K1 | rewrite K1; discriminate].
      + split; [exact Etr|]. split; [exact HL3|].
        destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpv0)
          as [_ [s' [Hs1 Hs2]]].
        unfold sort_of in Hs1, Hs2.
        assert (Hw0 : ks2 (kb_syms (col_to_kb (inst_collage J))) [] w0 = Some (inr t))
          by congruence.
        apply pv_trans with (t' := t_att a w0).
        * apply pv_att with (s := inl tau).
          -- exact (Proofs.sigma_pointwise_types_pa.pv_lits _ (L2 ++ L3) _ _ _ Hpv0).
          -- unfold sort_of.
             refine (Proofs.sigma_pw_reflect_pl.ksL_mono _ L2 (L2 ++ L3) _ _ _ _ H). incl_tac.
          -- unfold sort_of. apply ksort_att_intro with (s0 := inr t).
             ++ rewrite lkX by discriminate. rewrite lk_attI, Ea. reflexivity.
             ++ exact (Proofs.sigma_pointwise_types_pa.ks_lits _ _ _ _ _ Hw0).
        * apply pv_symm.
          change (t_att a w0) with (tm_subst (fun _ : V => w0)
            (col_sch_lift (Gen := Gen) (Sk := Sk)
               (t_att (Gen := Empty_set) (Sk := Empty_set) a (t_var fk_var)))).
          apply pv_subst with (theta := [(fk_var, inr t)]).
          -- refine (Proofs.sigma_pw_reflect_pl.pvL_mono _ L3 (L2 ++ L3) _ _ _ _ P3). incl_tac.
          -- intros ? ? Hx; destruct Hx.
          -- intros x0 s3 Hx0. unfold sort_of in Hx0 |- *. cbn [kb_sort ctx_lookup] in Hx0.
             destruct (Vd x0 fk_var); [|discriminate].
             injection Hx0 as <-. exact (Proofs.sigma_pointwise_types_pa.ks_lits _ _ _ _ _ Hw0).
    - (* fk *) intros k arg _ L2 tau _ H. exfalso.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s0 [H1 _]].
      rewrite lkX in H1 by discriminate. rewrite ks_fk in H1.
      destruct (assoc_lookup F2d k (col_fks (inst_collage J))) as [[a b]|];
        congruence.
    - (* gen *) intros g L2 tau _ H. exfalso. cbn [kb_sort] in H.
      rewrite lkX in H by discriminate. rewrite ks_gen in H.
      destruct (assoc_lookup Gd g (col_gens (inst_collage J))); cbn in H; congruence.
    - (* sk *) intros sk L2 tau _ H.
      pose proof H as H0. cbn [kb_sort] in H.
      rewrite lkX in H by discriminate. rewrite ks_sk in H.
      destruct (assoc_lookup Skd sk (col_sks (inst_collage J))) as [ty|] eqn:E;
        cbn in H; [|discriminate].
      injection H as <-.
      exists (t_sk sk), (t_sk sk), [], []. split; [constructor|]. split.
      + cbn [kb_sort]. rewrite lkX by discriminate. rewrite ks_sk.
        change (col_sks (inst_collage J)) with ([] ++ inst_sks J) in E.
        change (col_sks (inst_collage I)) with ([] ++ inst_sks I).
        rewrite Hsk in E. rewrite E. reflexivity.
      + split; [reflexivity|]. split; [constructor|].
        eapply pv_refl; [intros ? ? Hx; destruct Hx|].
        unfold sort_of. rewrite app_nil_r. exact H0.
    - (* obj *) intros o ty L2 tau HL2 H.
      pose proof H as H0.
      apply ksort_obj_inv in H. apply lkO_out in H. destruct H as [E Hin].
      injection E as E1. subst tau.
      assert (Hok : lok1 (o, ty)).
      { destruct Hin as [Hin|Hin]; [exact (HJO _ Hin)|].
        apply HLOK. rewrite Forall_forall in HL2. exact (HL2 _ Hin). }
      exists (t_obj o ty), (t_obj o ty), [(o, ty)], []. split; [constructor; [exact Hok | constructor]|].
      split.
      + apply ksort_obj_intro. apply lkO_in. left. reflexivity.
      + split; [reflexivity|]. split; [constructor|].
        eapply pv_refl; [intros ? ? Hx; destruct Hx|].
        unfold sort_of. rewrite app_nil_r. exact H0.
  Qed.
End Main.

(* ------------------------------------------------------------------ *)
(* The gap.                                                            *)
(* ------------------------------------------------------------------ *)
Lemma pw_ty_gap_onto_proof : Proofs.sigma_pointwise_types.pw_ty_gap_onto.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau Hset.
  pose proof (Proofs.sigma_pw_onto.sigma_pw_onto_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Cls Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o Hset) as ONTO.
  pose proof (Proofs.sigma_pointwise_types_pa.pa_lift_ty_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj Cls Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau Hset) as LIFT.
  pose proof (Proofs.sigma_pointwise_types_pa.pa_trs_ty_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj Cls Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau Hset) as TRS.
  assert (HLOK : forall p, lit_ok java_tys obj_test (inst_sch (sgt_out_pres o)) p ->
                           lit_ok java_tys obj_test (inst_sch I) p).
  { intros p. exact (proj2 (Proofs.sigma_pointwise_types_or.pw_lok_iff V Ty Sym En1 Fk1 Att1
      En2 Fk2 Att2 Gen Sk Obj Cls Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys
      obj_test fk_var dv d fuel M I TI o Hset p)). }
  destruct Hset as (Hws & Hws2 & Hts & Hwf & Hresp & Hdopf & Hiwf & Hsch & HPI & Hd & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                     Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  pose proof (lok1_J (Vd := Vd) (Fk1d := F1d) (Att1d := A1d) java_tys obj_test fk_var M I
                (sgt_out_pres o) Hws2 Hts Hwf Hiwf Hsch HJ Heqs) as HJO.
  cbv zeta. intros w [L2 [HL2 Hs]].
  destruct (claim java_tys obj_test fk_var M I (sgt_out_pres o) Hts Hsch HJ Hsk Hdopf
              HLOK HJO ONTO LIFT TRS w L2 tau HL2 Hs)
    as [u [u' [L1 [L3 [HL1 [Ku [Tu [HL3 Pw]]]]]]]].
  exists u, u'. split; [|split; [exact Tu|]].
  - exists L1. split; [exact HL1 | exact Ku].
  - exists (L2 ++ L3). split; [apply Forall_app; split; assumption | exact Pw].
Qed.

Print Assumptions pw_ty_gap_onto_proof.
