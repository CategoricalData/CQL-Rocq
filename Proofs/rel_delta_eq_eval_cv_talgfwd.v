(* Proof of rdec_step_talg_eq_fwd (piece rel-delta-eq-eval, co-eval half):
   two terms equal in J's type algebra JA have images under rde_up equal
   in co-eval's presentation P. Generic part first: renaming along
   rde_up preserves sorts and provability between two theories whose
   symbol tables and equations correspond. *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_saturate Spec.base_talg Spec.base_decide Spec.base_instance
  Spec.base_collage Spec.base_diverge_guard.
From CqlCoq Require Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.eval_coeval_pres Spec.rel_delta_eq_eval
  Proofs.base_term.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section Gen.
  Variables V Ty Sym En' Fk' Att' Sk Att Obj En2 : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En'_eq_dec : forall x y : En', {x = y} + {x <> y}.
  Variable Fk'_eq_dec : forall x y : Fk', {x = y} + {x <> y}.
  Variable Att'_eq_dec : forall x y : Att', {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.

  Local Abbreviation GP := (Spec.eval_coeval_pres.ce_gen V En2).
  Local Abbreviation KP := (Spec.eval_coeval_pres.ce_sk V En2 Sk Att).
  Local Abbreviation TG := (talg_gen Sk Att).
  Local Abbreviation tA := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tP := (term V Ty Sym Fk' Att' GP KP Obj).
  Local Abbreviation up := (@Spec.rel_delta_eq_eval.rde_up V Ty Sym Fk' Att' En2 Sk Att Obj).
  Local Abbreviation thA := (Spec.base_decide_free.kb_theory V Ty Empty_set Sym
     Empty_set Empty_set Empty_set TG Obj).
  Local Abbreviation thP := (Spec.base_decide_free.kb_theory V Ty En' Sym Fk' Att' GP KP Obj).
  Local Abbreviation GD := (Spec.eval_coeval_pres.ce_gen_eq_dec V_eq_dec En2_eq_dec).
  Local Abbreviation KD := (Spec.eval_coeval_pres.ce_sk_eq_dec V_eq_dec En2_eq_dec Sk_eq_dec Att_eq_dec).

  Definition su (s : Ty + Empty_set) : Ty + En' :=
    match s with inl ty => inl ty | inr e => match e with end end.

  Definition cu (c : dp_ctx V Ty Empty_set) : dp_ctx V Ty En' :=
    map (fun p => (fst p, su (snd p))) c.


  Lemma up_var x : up (t_var x) = t_var x.
  Proof. reflexivity. Qed.

  Lemma up_sym f args : up (t_sym f args) = t_sym f (map up args).
  Proof.
    unfold Spec.rel_delta_eq_eval.rde_up. simpl. f_equal.
  Qed.

  Lemma up_sk y : up (t_sk y) = t_sk (inr y).
  Proof. reflexivity. Qed.

  Lemma up_obj o ty : up (t_obj o ty) = t_obj o ty.
  Proof. reflexivity. Qed.

  Lemma ctx_lookup_cu x c s :
    Spec.base_decide_cong.ctx_lookup _ _ _ V_eq_dec x c = Some s ->
    Spec.base_decide_cong.ctx_lookup _ _ _ V_eq_dec x (cu c) = Some (su s).
  Proof.
    induction c as [|[y s0] c IH]; simpl; [discriminate|].
    destruct (V_eq_dec x y); [intro H; injection H as <-; reflexivity|exact IH].
  Qed.

  Lemma srt_eqb_su s s' :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec Spec.base_talg.empty_set_eq_dec s s' = true ->
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En'_eq_dec (su s) (su s') = true.
  Proof.
    destruct s as [a|e]; [|destruct e]. destruct s' as [b|e']; [|destruct e'].
    simpl. intro H. destruct (Ty_eq_dec a b); [reflexivity|discriminate].
  Qed.

  Definition aok {X S : Type} (eqs : S -> S -> bool) (sf : X -> option S) : list X -> list S -> bool :=
    fix args_ok (ts : list X) (ss : list S) {struct ts} : bool :=
    match ts with
    | [] => match ss with [] => true | _ :: _ => false end
    | u :: ts' => match ss with
        | [] => false
        | s :: ss' => match sf u with
            | Some s' => eqs s s' && args_ok ts' ss'
            | None => false end end
    end.

  Section Sorts.
    Variable A : thA.
    Variable P : thP.
    Local Abbreviation LA h := (Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
      Ty_eq_dec Sym_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      (talg_gen_eq_dec Att_eq_dec Sk_eq_dec) Obj_eq_dec h
      (Spec.base_decide_free.kb_syms A)).
    Local Abbreviation LP h := (Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _
      Ty_eq_dec Sym_eq_dec Fk'_eq_dec Att'_eq_dec GD KD Obj_eq_dec h
      (Spec.base_decide_free.kb_syms P)).
    Local Abbreviation SA c t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec A c t).
    Local Abbreviation SP c t := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk'_eq_dec Att'_eq_dec GD KD Obj_eq_dec En'_eq_dec P c t).

    Hypothesis HSym : forall f ss r, LA (h_sym f) = Some (ss, r) ->
      LP (h_sym f) = Some (map su ss, su r).
    Hypothesis HSk : forall y ss r, LA (h_sk y) = Some (ss, r) ->
      LP (h_sk (inr y)) = Some (map su ss, su r).
    Hypothesis HObj : forall o ty ss r, LA (h_obj o ty) = Some (ss, r) ->
      LP (h_obj o ty) = Some (map su ss, su r).

    Lemma aok_up args :
      Forall (fun t : tA => forall c s, SA c t = Some s -> SP (cu c) (up t) = Some (su s)) args ->
      forall c ss,
        aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec Spec.base_talg.empty_set_eq_dec)
            (fun t => SA c t) args ss = true ->
        aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec En'_eq_dec)
            (fun t => SP (cu c) t) (map up args) (map su ss) = true.
    Proof.
      intro HF. induction HF as [|t args Ht HF IH]; intros c ss; destruct ss as [|s ss];
        simpl; try discriminate; try reflexivity.
      destruct (SA c t) as [s'|] eqn:E; [|discriminate].
      rewrite (Ht c s' E). intro H. apply andb_prop in H as [H1 H2].
      rewrite (srt_eqb_su _ _ H1). simpl. apply IH. exact H2.
    Qed.

    Lemma sort_up : forall (t : tA) c s, SA c t = Some s -> SP (cu c) (up t) = Some (su s).
    Proof.
      refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set Empty_set TG Obj
        (fun t => forall c s, SA c t = Some s -> SP (cu c) (up t) = Some (su s))
        _ _ _ _ _ _ _).
      - intros x c s H. rewrite up_var. unfold Spec.base_decide_sound.sort_of in *.
        cbn [Spec.base_decide_cong.kb_sort] in *. apply ctx_lookup_cu. exact H.
      - intros f args IHa c s0 H. rewrite up_sym.
        unfold Spec.base_decide_sound.sort_of in H |- *.
        cbn [Spec.base_decide_cong.kb_sort] in H |- *.
        destruct (LA (h_sym f)) as [[ss r]|] eqn:E; [|discriminate].
        rewrite (HSym _ _ _ E).
        match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb; [|discriminate] end.
        injection H as <-.
        assert (Eb' : aok (Spec.base_decide_cong.srt_eqb Ty_eq_dec Spec.base_talg.empty_set_eq_dec)
            (fun t => SA c t) args ss = true) by exact Eb.
        pose proof (aok_up args IHa c ss Eb') as Ea.
        unfold aok, Spec.base_decide_sound.sort_of in Ea. cbv beta in Ea.
        rewrite Ea. reflexivity.
      - intros a. destruct a.
      - intros a. destruct a.
      - intros g. destruct g.
      - intros y c s H. rewrite up_sk.
        unfold Spec.base_decide_sound.sort_of in H |- *.
        cbn [Spec.base_decide_cong.kb_sort] in H |- *.
        destruct (LA (h_sk y)) as [[ss r]|] eqn:E; [|discriminate].
        pose proof (HSk _ _ _ E) as HH. destruct ss; [|discriminate].
        lazymatch goal with |- match ?x with _ => _ end = _ => replace x with (Some (map su [], su r)) by (symmetry; exact HH) end.
        injection H as <-. reflexivity.
      - intros o ty c s H. rewrite up_obj.
        unfold Spec.base_decide_sound.sort_of in H |- *.
        cbn [Spec.base_decide_cong.kb_sort] in H |- *.
        destruct (LA (h_obj o ty)) as [[ss r]|] eqn:E; [|discriminate].
        rewrite (HObj _ _ _ _ E). destruct ss; [|discriminate].
        injection H as <-. reflexivity.
    Qed.
  End Sorts.
End Gen.
