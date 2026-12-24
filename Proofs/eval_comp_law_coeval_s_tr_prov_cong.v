(* Helpers for ecl_cv_tr_prov.
   Generic facts about ecl_cv_subst over any theory:
   - cv_tr_prov_gens: the generators (FROM variables) a query term uses;
   - cv_tr_prov_cong: ecl_cv_subst is a congruence for provable equality
     (pointwise provably equal images of the generators used give
     provably equal results, when the left result has a sort);
   - cv_tr_prov_gens_decl: in a term typed (has_sort) against
     declarations with no function symbols, every generator used is
     declared. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_term_type
  Spec.base_sig.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.base_decide_sound Proofs.eval_comp_law_coeval_iface
  Proofs.eval_comp_law_coeval_s_tr_prov_skel.
Import Proofs.eval_comp_law_coeval_iface.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Definition cv_tr_prov_gens {V Ty Sym Fk Att Obj : Type}
    (s : term V Ty Sym Fk Att V V Obj) : list V :=
  term_fold (X := list V) (fun _ => []) (fun _ _ => [])
    (fun _ l => concat l) (fun _ x => x) (fun _ x => x)
    (fun g => [g]) (fun _ => []) s.

Section Cong.
  Variables V Ty En Sym Fk Att G K Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G_eq_dec   : forall x y : G,   {x = y} + {x <> y}.
  Variable K_eq_dec   : forall x y : K,   {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att G K Obj).
  Variable th : kb_theory V Ty En Sym Fk Att G K Obj.
  Local Abbreviation SO := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec th).
  Local Abbreviation PV := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec th).
  Local Abbreviation PA := (provable_args V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec th).

  Lemma cv_tr_prov_var_unsorted (x : V) :
    SO [] (t_var x : tm) = None.
  Proof. reflexivity. Qed.

  Lemma cv_tr_prov_args_sorted (t : tm) s :
    SO [] t = Some s -> forall a, In a (term_args t) ->
    exists s', SO [] a = Some s'.
  Proof.
    intros H a Ha.
    exact (Proofs.base_decide_sound.ksort_args V Ty En Sym Fk Att G K Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec
      Obj_eq_dec En_eq_dec (kb_syms th) [] t s H a Ha).
  Qed.

  Lemma cv_tr_prov_head_cong (t u : tm) s :
    SO [] t = Some s -> term_head t = term_head u ->
    (exists h, term_head t = Some h) ->
    PA [] (term_args t) (term_args u) -> PV [] t u.
  Proof.
    intros H1 H2 H3 H4.
    exact (Proofs.base_decide_sound.pv_head_cong V Ty En Sym Fk Att G K Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec
      Obj_eq_dec En_eq_dec th t u s H1 H2 H3 H4).
  Qed.

  Lemma cv_tr_prov_cong (a a' : V -> tm) :
    forall s : term V Ty Sym Fk Att V V Obj,
      (forall v, In v (cv_tr_prov_gens s) -> PV [] (a v) (a' v)) ->
      forall S, SO [] (ecl_cv_subst a s) = Some S ->
      PV [] (ecl_cv_subst a s) (ecl_cv_subst a' s).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att V V Obj _ _ _ _ _ _ _ _).
    - intros x _ S HS. eapply pv_refl; [apply Proofs.base_decide_sound.ctx_decl_nil|exact HS].
    - intros f args HF Hg S HS.
      apply (cv_tr_prov_head_cong _ _ S HS); [reflexivity|eexists; reflexivity|].
      cbn [term_args]. unfold ecl_cv_subst in HS |- *. cbn [term_fold] in HS |- *.
      pose proof (cv_tr_prov_args_sorted _ S HS) as Hargs. cbn [term_args] in Hargs.
      clear HS.
      unfold cv_tr_prov_gens in Hg. cbn [term_fold] in Hg.
      induction args as [|x args IH]; cbn [map] in *; [constructor|].
      inversion HF as [|? ? Hx HF']; subst.
      constructor.
      + destruct (Hargs _ (or_introl eq_refl)) as [s1 E1].
        apply (Hx (fun v Hv => Hg v (in_or_app _ _ _ (or_introl Hv))) s1 E1).
      + apply IH; [exact HF'| |].
        * intros v Hv. apply Hg. cbn [concat]. apply in_or_app. right. exact Hv.
        * intros a0 Ha0. apply Hargs. right. exact Ha0.
    - intros b x IH Hg S HS.
      apply (cv_tr_prov_head_cong _ _ S HS); [reflexivity|eexists; reflexivity|].
      cbn [term_args].
      destruct (cv_tr_prov_args_sorted _ S HS _ (or_introl eq_refl)) as [s1 E1].
      constructor; [|constructor].
      exact (IH Hg s1 E1).
    - intros k x IH Hg S HS.
      apply (cv_tr_prov_head_cong _ _ S HS); [reflexivity|eexists; reflexivity|].
      cbn [term_args].
      destruct (cv_tr_prov_args_sorted _ S HS _ (or_introl eq_refl)) as [s1 E1].
      constructor; [|constructor].
      exact (IH Hg s1 E1).
    - intros g Hg S HS. apply Hg. left. reflexivity.
    - intros x _ S HS. eapply pv_refl; [apply Proofs.base_decide_sound.ctx_decl_nil|exact HS].
    - intros o ty _ S HS. eapply pv_refl; [apply Proofs.base_decide_sound.ctx_decl_nil|exact HS].
  Qed.
End Cong.

Lemma cv_tr_prov_maps_to_in {K X : Type} (l : list (K * X)) k v :
  maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & E & _). subst l. apply in_or_app. right. left. reflexivity.
Qed.

Lemma cv_tr_prov_gens_decl {V Ty En Sym Fk Att Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att V V Cls) :
  sig_syms (td_sig D) = [] ->
  forall (s : term V Ty Sym Fk Att V V Obj) srt,
    has_sort obj_test D [] [] s srt ->
    forall v, In v (cv_tr_prov_gens s) -> exists en, In (v, en) (td_gens D).
Proof.
  intros Hsig s srt H. induction H; intros v Hv;
    unfold cv_tr_prov_gens in Hv; cbn [term_fold] in Hv;
    try contradiction.
  - apply cv_tr_prov_maps_to_in in H. rewrite Hsig in H. destruct H.
  - exact (IHhas_sort v Hv).
  - exact (IHhas_sort v Hv).
  - destruct Hv as [<-|[]]. exists en. exact (cv_tr_prov_maps_to_in _ _ _ H).
Qed.
