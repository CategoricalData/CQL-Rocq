(* c4_onto (clause 3 of eil_talg_iso): every closed P-term of a type is
   provably the image under eil_up of an A-term of that type.
   Part 1: sort facts of a collage's theory, generic.
   Part 2: the induction. Part 3: assembly. *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.rel_query Spec.eval_inst
  Spec.eval_query_id Spec.eval_id_law Spec.base_instance Spec.base_collage Spec.base_sig.
From CqlCoq Require Import Proofs.eval_id_law_c4.
From CqlCoq Require Proofs.declare_monotone Proofs.eval_id_law_c3 Proofs.eval_id_law_c4_nulls
  Proofs.base_term.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Proofs.eval_id_law_c4_lits Proofs.eval_coeval Proofs.eval_coeval_id_presents
  Proofs.eval_coeval_id_presents_two Proofs.base_saturate_correct.
From Stdlib Require Import ZArith.
Set Warnings "-notation-overridden".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1: the sort of a term in the theory of a collage.              *)
(* ------------------------------------------------------------------ *)

Lemma f2_map_inl {A Ty En : Type} (R : A -> Ty + En -> Prop) (args : list A) (tys : list Ty) :
  Forall2 R args (map inl tys) <-> Forall2 (fun a ty => R a (inl ty)) args tys.
Proof.
  revert tys. induction args as [|a args IH]; intros [|ty tys]; cbn; split; intro H;
    try (inversion H; fail).
  - constructor.
  - constructor.
  - inversion H; subst. constructor; [assumption|]. apply IH. assumption.
  - inversion H; subst. constructor; [assumption|]. apply IH. assumption.
Qed.

Section Gen.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation CO X := (col_objs X).
  Local Abbreviation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation CT X := (Spec.base_saturate_correct.col_theory X).

  Lemma g_so (X : col) c (t : tm) : SO (CT X) c t = KS (kb_syms_of X) c t.
  Proof. reflexivity. Qed.

  Lemma g_obj_in (X : col) c o ty : In (o, ty) (CO X) -> SO (CT X) c (t_obj o ty) = Some (inl ty).
  Proof.
    intro H. rewrite g_so. apply ks_obj_iff.
    eapply obj_lk_in; exact H.
  Qed.

  Lemma g_obj_inv (X : col) c o ty s : SO (CT X) c (t_obj o ty) = Some s ->
    s = inl ty /\ In (o, ty) (CO X).
  Proof.
    rewrite g_so. intro H. apply ks_obj_iff in H.
    destruct (obj_lk_some _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [E H2].
    injection E as E. split; [exact E|exact H2].
  Qed.

  Lemma g_sk X c g s : SO (CT X) c (t_sk g) = Some s <->
    exists ty, key_lookup Sk_eq_dec g (col_sks X) = Some ty /\ s = inl ty.
  Proof.
    rewrite g_so, ks_sk_iff.
    rewrite sk_lk.
    destruct (key_lookup Sk_eq_dec g (col_sks X)) as [t0|]; cbn; split; intro H.
    - injection H as <-. eauto.
    - destruct H as [ty [E ->]]. injection E as <-. reflexivity.
    - discriminate.
    - destruct H as [ty [E _]]. discriminate.
  Qed.

  Lemma g_gen X c g s : SO (CT X) c (t_gen g) = Some s <->
    exists e, key_lookup Gen_eq_dec g (col_gens X) = Some e /\ s = inr e.
  Proof.
    rewrite g_so, ks_gen_iff.
    rewrite gen_lk.
    destruct (key_lookup Gen_eq_dec g (col_gens X)) as [t0|]; cbn; split; intro H.
    - injection H as <-. eauto.
    - destruct H as [e [E ->]]. injection E as <-. reflexivity.
    - discriminate.
    - destruct H as [e [E _]]. discriminate.
  Qed.

  Lemma g_att_inv X c a (u : tm) s : SO (CT X) c (t_att a u) = Some s ->
    exists en ty, key_lookup Att_eq_dec a (col_atts X) = Some (en, ty) /\ s = inl ty
      /\ SO (CT X) c u = Some (inr en).
  Proof.
    rewrite g_so. intro H. apply ks_att_inv in H as [s0 [H1 H2]].
    rewrite att_lk in H1.
    destruct (key_lookup Att_eq_dec a (col_atts X)) as [[en ty]|]; cbn in H1;
      [|discriminate].
    injection H1 as <- <-. exists en, ty. repeat split. exact H2.
  Qed.

  Lemma g_fk X c k (u : tm) s : SO (CT X) c (t_fk k u) = Some s <->
    exists e1 e2, key_lookup Fk_eq_dec k (col_fks X) = Some (e1, e2) /\ s = inr e2
      /\ SO (CT X) c u = Some (inr e1).
  Proof.
    rewrite g_so. split.
    - intro H. apply ks_fk_inv in H as [s0 [H1 H2]].
      rewrite fk_lk in H1.
      destruct (key_lookup Fk_eq_dec k (col_fks X)) as [[e1 e2]|]; cbn in H1;
        [|discriminate].
      injection H1 as <- <-. exists e1, e2. repeat split. exact H2.
    - intros [e1 [e2 [H1 [-> H2]]]]. eapply ks_fk_intro; [|exact H2].
      rewrite fk_lk, H1. reflexivity.
  Qed.

  Lemma g_att_intro X c a (u : tm) en ty :
    key_lookup Att_eq_dec a (col_atts X) = Some (en, ty) ->
    SO (CT X) c u = Some (inr en) -> SO (CT X) c (t_att a u) = Some (inl ty).
  Proof.
    intros H1 H2. rewrite g_so. eapply ks_att_intro; [|exact H2].
    rewrite att_lk, H1. reflexivity.
  Qed.

  Lemma g_sym X c f (args : list tm) s : SO (CT X) c (t_sym f args) = Some s <->
    exists tys res, key_lookup Sym_eq_dec f (sig_syms (col_sig X)) = Some (tys, res)
      /\ s = inl res
      /\ Forall2 (fun a ty => SO (CT X) c a = Some (inl ty)) args tys.
  Proof.
    rewrite g_so, ks_sym_iff.
    rewrite sym_lk.
    split.
    - intros [ss [H1 H2]].
      destruct (key_lookup Sym_eq_dec f (sig_syms (col_sig X))) as [[tys res]|];
        cbn in H1; [|discriminate].
      injection H1 as <- <-. exists tys, res. split; [reflexivity|]. split; [reflexivity|].
      exact (proj1 (f2_map_inl (fun (u : tm) (s0 : Ty + En) => KS (kb_syms_of X) c u = Some s0)
        args tys) H2).
    - intros [tys [res [H1 [-> H2]]]].
      rewrite H1. exists (map inl tys). split; [reflexivity|].
      exact (proj2 (f2_map_inl (fun (u : tm) (s0 : Ty + En) => KS (kb_syms_of X) c u = Some s0)
        args tys) H2).
  Qed.

End Gen.

Lemma col_objs_decl {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Z : collage V Ty En Sym Fk Att Gen Sk Obj) (L : list (Obj * Ty)) p :
  In p (col_objs (Spec.pi_inst.pi_declare Z L)) <-> In p (col_objs Z) \/ In p L.
Proof.
  unfold col_objs, Spec.pi_inst.pi_declare. cbn [col_eqs].
  rewrite flat_map_app, in_app_iff. apply or_iff_compat_l.
  split.
  - intro H. apply in_flat_map in H as [e [He Hp]]. apply in_map_iff in He as [q [<- Hq]].
    cbn in Hp. destruct q as [o ty]. cbn in Hp. destruct Hp as [E|[E|[]]]; subst; exact Hq.
  - intro H. apply in_flat_map. destruct p as [o ty]. exists (Build_col_eq [] (t_obj o ty) (t_obj o ty)).
    split; [apply in_map_iff; exists (o, ty); split; [reflexivity|exact H]|].
    cbn. left. reflexivity.
Qed.

Lemma kl_inr_inv {V En Sk Att Ty : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (l : list (talg_gen Sk Att * Ty)) (s : Spec.eval_coeval_pres.ce_sk V En Sk Att) ty :
  key_lookup (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec) s
    (map (fun p => (inr (fst p) : Spec.eval_coeval_pres.ce_sk V En Sk Att, snd p)) l) = Some ty ->
  exists y, s = inr y /\ key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y l = Some ty.
Proof.
  intro H. destruct s as [x|y].
  - exfalso. induction l as [|[z t0] l IH]; [discriminate|].
    cbn [map key_lookup fst snd] in H.
    destruct (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec
      (inl x) (inr z)) as [E|N]; [discriminate E|exact (IH H)].
  - exists y. split; [reflexivity|].
    rewrite <- H. symmetry. exact (Proofs.eval_id_law_c3.c3_kl_inr V_eq_dec En_eq_dec Sk_eq_dec
      Att_eq_dec l y).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2: the induction.                                              *)
(* ------------------------------------------------------------------ *)

Section Onto.

  Variables V Ty Sym En Fk Att Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Variable S : schema V Ty En Sym Fk Att Obj.
  Variable JA : talg V Ty Sym Sk Att Obj.
  Variable P : inst_pres V Ty En Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En)
                 (Spec.eval_coeval_pres.ce_sk V En Sk Att) Obj.
  Variable js : list (Obj * Ty).
  Variable acc : Obj * Ty -> Prop.

  Local Abbreviation K := (Spec.eval_coeval_pres.ce_sk V En Sk Att).
  Local Abbreviation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec).
  Local Abbreviation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec
    Att_eq_dec).
  Local Abbreviation TD := (talg_gen_eq_dec Att_eq_dec Sk_eq_dec).
  Local Abbreviation ED := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm := (term V Ty Sym Fk Att (Spec.eval_coeval_pres.ce_gen V En) K Obj).
  Local Abbreviation ZP := (inst_collage P).
  Local Abbreviation ZA := (inst_collage (eil_talg_pres S JA)).
  Local Abbreviation up u := (eil_up (Fk := Fk) (En := En) u).
  Local Abbreviation SP L t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [] t).
  Local Abbreviation SA L t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    ED ED ED TD Obj_eq_dec ED
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZA L)) [] t).
  Local Abbreviation PV L a b := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [] a b).

  Hypothesis Hsig : col_sig ZA = col_sig ZP.
  Hypothesis Hatts : col_atts ZP = sch_atts S.
  Hypothesis Hsks : col_sks ZP = map (fun p => (inr (fst p) : K, snd p)) (talg_sks JA).
  Hypothesis HsksA : col_sks ZA = talg_sks JA.
  Hypothesis HO : forall p, In p (col_objs ZP) -> In p js \/ In p (col_objs ZA).
  Hypothesis Hatt : forall a e en ty,
    key_lookup Att_eq_dec a (sch_atts S) = Some (en, ty) ->
    SP [] e = Some (inr en) ->
    exists y, PV [] (t_att a e) (t_sk (inr y : K)) /\
      key_lookup TD y (talg_sks JA) = Some ty.

  Lemma lift_pv L a b : PV [] a b -> PV L a b.
  Proof.
    intro H. eapply Proofs.declare_monotone.dm_pd_provable; [|exact H].
    intros p Hp. destruct Hp.
  Qed.

  Lemma ent_back L (t : tm) en : SP L t = Some (inr en) -> SP [] t = Some (inr en).
  Proof.
    revert en. induction t as [x|f args|a u IH|k u IH|g|s|o ty]; intros en H.
    - cbn in H. discriminate H.
    - apply g_sym in H as [tys [res [_ [E _]]]]. discriminate E.
    - apply g_att_inv in H as [en' [ty [_ [E _]]]]. discriminate E.
    - apply g_fk in H as [e1 [e2 [Hk [E Hu]]]]. apply g_fk.
      exists e1, e2. split; [exact Hk|]. split; [exact E|]. exact (IH e1 Hu).
    - apply g_gen in H as [e [Hg E]]. apply g_gen. exists e. split; [exact Hg|exact E].
    - apply g_sk in H as [ty [_ E]]. discriminate E.
    - apply g_obj_inv in H as [E _]. discriminate E.
  Qed.

  Lemma up_sym f (args : list (talg_term V Ty Sym Sk Att Obj)) :
    up (t_sym f args) = t_sym f (map (fun u => up u) args).
  Proof. unfold eil_up. cbn [Spec.eval_coeval_pres.ce_term_map]. f_equal. Qed.

  Lemma f2_mapl {A B C : Type} (f : A -> B) (R : B -> C -> Prop) l1 l2 :
    Forall2 (fun a c => R (f a) c) l1 l2 -> Forall2 R (map f l1) l2.
  Proof. induction 1; cbn; constructor; assumption. Qed.

  Lemma dctx L : Spec.base_decide_sound.ctx_declared
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [].
  Proof. intros x s H. destruct H. Qed.

  Lemma sk_P L y ty : key_lookup TD y (talg_sks JA) = Some ty ->
    SP L (t_sk (inr y : K)) = Some (inl ty).
  Proof.
    intro H. apply g_sk. exists ty. split; [|reflexivity].
    change (key_lookup KD (inr y) (col_sks ZP) = Some ty).
    rewrite Hsks.
    rewrite (Proofs.eval_id_law_c3.c3_kl_inr V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec).
    exact H.
  Qed.

  Lemma sk_A L y ty : key_lookup TD y (talg_sks JA) = Some ty ->
    SA L (t_sk y) = Some (inl ty).
  Proof.
    intro H. apply g_sk. exists ty. split; [|reflexivity].
    change (key_lookup TD y (col_sks ZA) = Some ty).
    rewrite HsksA. exact H.
  Qed.

  Local Abbreviation PAS L a b := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec GD KD Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare ZP L)) [] a b).

  Local Abbreviation Q L ty t u :=
    ((forall L', incl js L' -> (forall p, In p (term_objs u) -> acc p -> In p L') ->
        SA L' u = Some (inl ty))
     /\ SP L (up u) = Some (inl ty) /\ PV L t (up u)).

  Lemma list_lift L (args : list tm) tys :
    Forall (fun t => forall ty, SP L t = Some (inl ty) -> exists u, Q L ty t u) args ->
    Forall2 (fun a ty => SP L a = Some (inl ty)) args tys ->
    exists us : list (talg_term V Ty Sym Sk Att Obj),
      (forall L', incl js L' -> (forall p, In p (flat_map term_objs us) -> acc p -> In p L') ->
         Forall2 (fun u ty => SA L' u = Some (inl ty)) us tys)
      /\ Forall2 (fun u ty => SP L (up u) = Some (inl ty)) us tys
      /\ PAS L args (map (fun u => up u) us).
  Proof.
    intros HF H2. revert HF. induction H2 as [|a ty args tys Ha H2 IH]; intro HF.
    - exists []. split; [|split].
      + intros; constructor.
      + constructor.
      + constructor.
    - inversion HF as [|a0 args0 Hh Ht]; subst.
      destruct (Hh ty Ha) as [u [Hu1 [Hu2 Hu3]]].
      destruct (IH Ht) as [us [Hs1 [Hs2 Hs3]]].
      exists (u :: us). split; [|split].
      + intros L' Hi Ho. cbn [flat_map] in Ho. constructor.
        * apply Hu1; [exact Hi|]. intros p Hp Hac. apply Ho; [apply in_or_app; left; exact Hp|exact Hac].
        * apply Hs1; [exact Hi|]. intros p Hp Hac. apply Ho; [apply in_or_app; right; exact Hp|exact Hac].
      + constructor; assumption.
      + cbn [map]. constructor; assumption.
  Qed.

  Lemma onto_main L (H1 : incl js L) (H2 : forall p, In p L -> In p js \/ acc p) :
    forall t : tm, forall ty, SP L t = Some (inl ty) -> exists u, Q L ty t u.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att
      (Spec.eval_coeval_pres.ce_gen V En) K Obj
      (fun t => forall ty, SP L t = Some (inl ty) -> exists u, Q L ty t u)
      _ _ _ _ _ _ _).
    - intros x ty H. cbn in H. discriminate H.
    - intros f args HF ty H.
      apply g_sym in H as [tys [res [Hl [E Hargs]]]].
      injection E as E. subst res.
      destruct (list_lift L args tys HF Hargs) as [us [Hs1 [Hs2 Hs3]]].
      exists (t_sym f us). split; [|split].
      + intros L' Hi Ho. apply g_sym. exists tys, ty. split; [|split; [reflexivity|]].
        * change (key_lookup Sym_eq_dec f (sig_syms (col_sig ZA)) = Some (tys, ty)).
          rewrite Hsig. exact Hl.
        * apply Hs1; [exact Hi|exact Ho].
      + rewrite up_sym. apply g_sym. exists tys, ty. split; [exact Hl|split; [reflexivity|]].
        apply f2_mapl. exact Hs2.
      + rewrite up_sym.
        eapply Spec.base_decide_sound.pv_sym with (s := inl ty).
        * apply dctx.
        * exact Hs3.
        * apply g_sym. exists tys, ty. split; [exact Hl|split; [reflexivity|]]. exact Hargs.
        * apply g_sym. exists tys, ty.
          split; [exact Hl|split; [reflexivity|]].
          apply f2_mapl. exact Hs2.
    - intros a arg IH ty H.
      apply g_att_inv in H as [en0 [ty0 [Hl [E Hs]]]].
      injection E as E. subst ty0.
      change (key_lookup Att_eq_dec a (col_atts ZP) = Some (en0, ty)) in Hl.
      rewrite Hatts in Hl.
      pose proof (ent_back L arg en0 Hs) as Hs0.
      destruct (Hatt a arg en0 ty Hl Hs0) as [y [Hpv Hy]].
      exists (t_sk y). split; [|split].
      + intros L' _ _. apply sk_A. exact Hy.
      + exact (sk_P L y ty Hy).
      + apply lift_pv. exact Hpv.
    - intros k arg IH ty H.
      apply g_fk in H as [e1 [e2 [_ [E _]]]]. discriminate E.
    - intros g ty H.
      apply g_gen in H as [e [_ E]]. discriminate E.
    - intros s ty H.
      apply g_sk in H as [ty0 [Hl E]]. injection E as E. subst ty0.
      change (key_lookup KD s (col_sks ZP) = Some ty) in Hl.
      rewrite Hsks in Hl.
      destruct (kl_inr_inv V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec _ s ty Hl) as [y [-> Hy]].
      exists (t_sk y). split; [|split].
      + intros L' _ _. apply sk_A. exact Hy.
      + exact (sk_P L y ty Hy).
      + eapply Spec.base_decide_sound.pv_refl; [apply dctx|]. exact (sk_P L y ty Hy).
    - intros o ty0 ty H.
      pose proof H as H'.
      apply g_obj_inv in H as [E Hin]. injection E as E. subst ty0.
      exists (t_obj o ty). split; [|split].
      + intros L' Hi Ho. apply g_obj_in.
        apply col_objs_decl.
        apply col_objs_decl in Hin as [Hin|Hin].
        * destruct (HO _ Hin) as [Hj|Hj]; [right; apply Hi; exact Hj|left; exact Hj].
        * destruct (H2 _ Hin) as [Hj|Hj]; [right; apply Hi; exact Hj|].
          right. apply Ho; [cbn; left; reflexivity|exact Hj].
      + exact H'.
      + eapply Spec.base_decide_sound.pv_refl; [apply dctx|exact H'].
  Qed.

End Onto.

(* ------------------------------------------------------------------ *)
(* Part 3: assembly.                                                   *)
(* ------------------------------------------------------------------ *)

Lemma c4_onto_proof : Proofs.eval_id_law_c4.c4_onto.
Proof.
  unfold Proofs.eval_id_law_c4.c4_onto. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HJ HT HA Hcv Hd.
  pose proof (Proofs.eval_id_law_c4_lits.c4_lits_proof TE IM OK OV NM RT OX V Ty Sym En Fk
    Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA o d fuel order reduction require
    fast XJ XQ out HwfS HwfI HJ HT HA Hcv Hd) as Hlits0.
  cbv zeta in Hlits0.
  destruct HJ as (ZJ & qz & HZ & Hq & Har).
  pose proof (Proofs.eval_coeval_id_presents.eval_coeval_id_presents_proof
    TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ ZJ qz JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HZ Hq Har HT HA Hcv) as [H1 H2].
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (inst_sch IJ) JT JA
    (Spec.eval_query_id.query_id v (inst_sch IJ)) out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P & C & T & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_tables] in *.
  pose proof (Proofs.eval_id_law_c3.c3_sch V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Hsch.
  pose proof (Proofs.eval_id_law_c3.c3_sks V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Hsks0.
  pose proof (Proofs.eval_id_law_c3.c3_gens_in V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Hgi.
  pose proof (Proofs.eval_id_law_c3.c3_att_eq V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Hae.
  pose proof (Proofs.eval_id_law_c3.c3_att_sort V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Has.
  pose proof (Proofs.eval_id_law_c3.c3_sk_sort V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Hss.
  pose proof (Proofs.eval_id_law_c3.c3_gen_sort V Ty Sym En Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec v (inst_sch IJ) JT JA P HP)
    as Hgs.
  pose proof (Proofs.eval_id_law_c3.c3_ax V Ty Sym En Fk Att Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec P) as Hax.
  set (acc := fun p : Obj * Ty => Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
    (Spec.base_sig.sig_sorts (col_sig (inst_collage P))) p = true).
  assert (Hsig : col_sig (inst_collage (eil_talg_pres (inst_sch IJ) JA)) = col_sig (inst_collage P)).
  { change (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (inst_sch IJ))
      = Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (inst_sch P))).
    rewrite Hsch. reflexivity. }
  assert (Hatts : col_atts (inst_collage P) = sch_atts (inst_sch IJ)).
  { change (sch_atts (inst_sch P) = sch_atts (inst_sch IJ)). rewrite Hsch. reflexivity. }
  assert (Hsks : col_sks (inst_collage P) = map (fun p => (inr (fst p) :
    Spec.eval_coeval_pres.ce_sk V En Sk Att, snd p)) (talg_sks JA)).
  { exact Hsks0. }
  assert (HsksA : col_sks (inst_collage (eil_talg_pres (inst_sch IJ) JA)) = talg_sks JA)
    by reflexivity.
  assert (HO : forall p, In p (col_objs (inst_collage P)) ->
    In p (eil_shared_values java_tys obj_test Ty_eq_dec (inst_sch IJ) JA P) \/
    In p (col_objs (inst_collage (eil_talg_pres (inst_sch IJ) JA)))).
  { intros p Hp. left. exact (proj2 Hlits0 p Hp). }
  assert (Hatt : forall a e en ty, key_lookup Att_eq_dec a (sch_atts (inst_sch IJ)) = Some (en, ty) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec)
      Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory
        (Spec.pi_inst.pi_declare (inst_collage P) [])) [] e = Some (inr en) ->
    exists y, Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En_eq_dec)
      (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En_eq_dec Sk_eq_dec Att_eq_dec)
      Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory
        (Spec.pi_inst.pi_declare (inst_collage P) [])) [] (t_att a e)
      (t_sk (inr y : Spec.eval_coeval_pres.ce_sk V En Sk Att)) /\
      key_lookup (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) y (talg_sks JA) = Some ty).
  { intros a e en ty Hk Hs.
    rewrite Proofs.declare_monotone.dm_pd_nil in Hs |- *.
    destruct (H2 en e Hs) as [g [Hg Hpg]].
    destruct (Hgi g en Hg) as [j [-> [He Hj]]].
    pose proof (Proofs.eval_id_law_c3.c3_talg_att_ty V_eq_dec Ty_eq_dec En_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (inst_sch IJ) (inst_collage IJ) JT JA en j a ty HA He Hj Hk) as Hty.
    exists (inr (j, a)). split; [|exact Hty].
    pose proof (Hgs (v, j, en) en [] Hg) as Hg1.
    pose proof (Has a e en ty [] Hk Hs) as Hs1.
    pose proof (Has a _ en ty [] Hk Hg1) as Hs2.
    pose proof (Hss j a ty [] Hty) as Hs3.
    pose proof (Hax _ _ _ (Hae en j a ty He Hj Hk) Hs3 Hs2) as Hpv.
    unfold Spec.base_saturate_correct.pres_provable in Hpv, Hpg.
    eapply Spec.base_decide_sound.pv_trans.
    - eapply Spec.base_decide_sound.pv_att; [exact Hpg|exact Hs1|exact Hs2].
    - apply Spec.base_decide_sound.pv_symm. exact Hpv. }
  intros t ty H.
  unfold eil_pres_sort, Spec.pi_universal.pu_sort_with in H.
  rewrite Proofs.declare_monotone.dm_pu_th in H.
  unfold Spec.declare_monotone.dm_declared in H.
  pose proof (onto_main V Ty Sym En Fk Att Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec
    Fk_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IJ) JA P
    (eil_shared_values java_tys obj_test Ty_eq_dec (inst_sch IJ) JA P) acc
    Hsig Hatts Hsks HsksA HO Hatt) as OM.
  set (js := eil_shared_values java_tys obj_test Ty_eq_dec (inst_sch IJ) JA P) in *.
  destruct (OM (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts (col_sig (inst_collage P))) [t])
    (fun p Hp => in_or_app _ _ _ (or_introl Hp))
    (fun p Hp => match in_app_or _ _ _ Hp with
       | or_introl h => or_introl h
       | or_intror h => or_intror (proj2 (proj1 (filter_In _ _ _) h)) end)
    t ty H) as [u [Q1 [Q2 Q3]]].
  exists u. split.
  - unfold eil_talg_sort, eil_pres_sort, Spec.pi_universal.pu_sort_with.
    rewrite Proofs.declare_monotone.dm_pu_th.
    unfold Spec.declare_monotone.dm_declared.
    rewrite Hsig.
    apply Q1.
    + intros p Hp. apply in_or_app. left. exact Hp.
    + intros p Hp Hac. apply in_or_app. right. unfold Spec.pi_universal.pu_term_values.
      apply filter_In. split; [|exact Hac].
      cbn [flat_map]. apply in_or_app. left. exact Hp.
  - unfold Spec.pi_universal.pu_eq_with.
    rewrite Proofs.declare_monotone.dm_pu_th.
    unfold Spec.declare_monotone.dm_declared.
    eapply Proofs.declare_monotone.dm_pd_provable; [|exact Q3].
    intros p Hp. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app; [left; exact Hp|right].
    unfold Spec.pi_universal.pu_term_values in Hp |- *.
    apply filter_In in Hp as [Hp1 Hp2]. apply filter_In. split; [|exact Hp2].
    cbn [flat_map] in Hp1 |- *. rewrite app_nil_r in Hp1. apply in_or_app. left. exact Hp1.
Qed.

Print Assumptions c4_onto_proof.
