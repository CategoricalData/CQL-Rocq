(* Helper for pi-img-sorted: tf_apply keeps kb_sort (empty context) between two
   symbol tables that agree on sym, att and fk heads, when the generator
   images are sorted and the source term holds no labelled null. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide_cong Spec.base_transform.
From CqlCoq Require Proofs.base_term Proofs.sort_with_check_agree.

Local Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} _.
Local Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} _ _.
Local Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} _ _.
Local Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} _ _.
Local Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} _.
Local Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} _.
Local Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} _ _.

Local Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
Local Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
Local Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
Local Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
Local Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
Local Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Local Open Scope bool_scope.

Section Tfs.
  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Local Abbreviation tm1 := (term V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation ks1 := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation ks2 := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation lk1 := (sym_lookup Ty En Sym Fk Att Gen1 Sk1 Obj
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec).
  Local Abbreviation lk2 := (sym_lookup Ty En Sym Fk Att Gen2 Sk2 Obj
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec).
  Local Abbreviation app := (tf_apply Gen1_eq_dec Sk1_eq_dec T).

  Inductive tfc : tm1 -> Prop :=
  | tfc_sym f args : Forall tfc args -> tfc (t_sym f args)
  | tfc_att a u : tfc u -> tfc (t_att a u)
  | tfc_fk k u : tfc u -> tfc (t_fk k u)
  | tfc_gen g : tfc (t_gen g).

  Variable syms1 : list (head Ty Sym Fk Att Gen1 Sk1 Obj * (list srt * srt)).
  Variable syms2 : list (head Ty Sym Fk Att Gen2 Sk2 Obj * (list srt * srt)).
  Hypothesis Hsym : forall f, lk1 (h_sym f) syms1 = lk2 (h_sym f) syms2.
  Hypothesis Hatt : forall f, lk1 (h_att f) syms1 = lk2 (h_att f) syms2.
  Hypothesis Hfk : forall f, lk1 (h_fk f) syms1 = lk2 (h_fk f) syms2.
  Hypothesis Hgen : forall g r, lk1 (h_gen g) syms1 = Some ([], r) ->
      exists w, tf_gen_img Gen1_eq_dec T g = Some w /\ ks2 syms2 [] w = Some r.

  Lemma tfs_transport : forall t : tm1, tfc t -> forall s,
      ks1 syms1 [] t = Some s ->
      exists w, app t = inl w /\ ks2 syms2 [] w = Some s.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen1 Sk1 Obj
      (fun t => tfc t -> forall s, ks1 syms1 [] t = Some s ->
        exists w, app t = inl w /\ ks2 syms2 [] w = Some s)
      _ _ _ _ _ _ _).
    - intros x _ s H. simpl in H. discriminate.
    - intros f args IH Hc s H. inversion Hc; subst.
      match goal with Hf : Forall tfc args |- _ => rename Hf into HF end.
      simpl in H. rewrite Hsym in H.
      destruct (lk2 (h_sym f) syms2) as [[ss r]|] eqn:E; [|discriminate].
      assert (Hgo : forall (args : list tm1) ss, Forall (fun t => tfc t -> forall s,
          ks1 syms1 [] t = Some s -> exists w, app t = inl w /\ ks2 syms2 [] w = Some s) args ->
          Forall tfc args ->
          (fix args_ok (ts : list tm1) (ss : list srt) {struct ts} : bool :=
             match ts, ss with
             | [], [] => true
             | u :: ts', s :: ss' =>
                 match ks1 syms1 [] u with
                 | Some s' => srt_eqb Ty_eq_dec En_eq_dec s s' && args_ok ts' ss'
                 | None => false
                 end
             | _, _ => false
             end) args ss = true ->
          exists ys, Proofs.sort_with_check_agree.swc_go Gen1_eq_dec Sk1_eq_dec T args = inl ys /\
          (fix args_ok (ts : list (term V Ty Sym Fk Att Gen2 Sk2 Obj)) (ss : list srt) {struct ts} : bool :=
             match ts, ss with
             | [], [] => true
             | u :: ts', s :: ss' =>
                 match ks2 syms2 [] u with
                 | Some s' => srt_eqb Ty_eq_dec En_eq_dec s s' && args_ok ts' ss'
                 | None => false
                 end
             | _, _ => false
             end) ys ss = true).
      { clear. intros args ss IH. revert ss.
        induction IH as [|a args Ha _ IH']; intros ss Hc Hok;
          inversion Hc; subst.
        - destruct ss; [|discriminate]. exists []. split; reflexivity.
        - destruct ss as [|s0 ss']; [discriminate|].
          simpl in Hok.
          pose proof (Ha H1) as Ha'.
          destruct (ks1 syms1 [] a) as [sa|] eqn:Ea; [|discriminate].
          apply Bool.andb_true_iff in Hok. destruct Hok as [Hs Hr].
          destruct (Ha' sa eq_refl) as (y & Ey & Hy).
          destruct (IH' ss' ltac:(assumption) Hr) as (ys & Eys & Hys).
          exists (y :: ys). split; [simpl; rewrite Ey, Eys; reflexivity|].
          simpl. rewrite Hy, Hs. simpl. exact Hys. }
      match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb end;
        [|discriminate].
      injection H as <-.
      destruct (Hgo args ss IH HF Eb) as (ys & Eys & Hys).
      exists (t_sym f ys). split.
      + rewrite (Proofs.sort_with_check_agree.swc_apply_sym Gen1_eq_dec Sk1_eq_dec T f args), Eys. reflexivity.
      + simpl. rewrite E, Hys. reflexivity.
    - intros a arg IH Hc s H. inversion Hc; subst.
      simpl in H. rewrite Hatt in H.
      destruct (lk2 (h_att a) syms2) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (ks1 syms1 [] arg) as [sa|] eqn:Ea; [|discriminate].
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 sa) eqn:Es; [|discriminate].
      injection H as <-.
      destruct (IH H1 _ eq_refl) as (w & Ew & Hw).
      exists (t_att a w). split.
      + simpl. rewrite Ew. reflexivity.
      + simpl. rewrite E, Hw, Es. reflexivity.
    - intros a arg IH Hc s H. inversion Hc; subst.
      simpl in H. rewrite Hfk in H.
      destruct (lk2 (h_fk a) syms2) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss as [|s0 [|s1 ss]]; try discriminate.
      destruct (ks1 syms1 [] arg) as [sa|] eqn:Ea; [|discriminate].
      destruct (srt_eqb Ty_eq_dec En_eq_dec s0 sa) eqn:Es; [|discriminate].
      injection H as <-.
      destruct (IH H1 _ eq_refl) as (w & Ew & Hw).
      exists (t_fk a w). split.
      + simpl. rewrite Ew. reflexivity.
      + simpl. rewrite E, Hw, Es. reflexivity.
    - intros g Hc s H. simpl in H.
      destruct (lk1 (h_gen g) syms1) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. injection H as <-.
      destruct (Hgen g _ E) as (w & Ew & Hw).
      exists w. split; [|exact Hw].
      simpl. rewrite Ew. reflexivity.
    - intros k Hc; inversion Hc.
    - intros o ty Hc; inversion Hc.
  Qed.
End Tfs.
