(* sbc_step_iso_vals: two views that present one P through gr1, sn1 and
   gr2, sn2 satisfy the values clause of sbc_iso for the given f, g.
   Route: each cell or null z of v1 is read by one term U0 of P
   (t_att a (rep x), t_sk s); U0 reads in v1 as z and in v2 as the
   renamed z2; the reading lifts to terms; vvals on both sides. *)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.base_talg Spec.base_saturate
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface.
From CqlCoq Require Spec.base_saturate_correct Spec.sigma_pointwise.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section TermInd.
  Context {V Ty Sym Fk Att Gen Sk Obj : Type}.
  Variable P : term V Ty Sym Fk Att Gen Sk Obj -> Prop.
  Variable Hvar : forall x, P (t_var x).
  Variable Hsym : forall f args, (forall a, In a args -> P a) -> P (t_sym f args).
  Variable Hatt : forall a arg, P arg -> P (t_att a arg).
  Variable Hfk : forall k arg, P arg -> P (t_fk k arg).
  Variable Hgen : forall g, P (t_gen g).
  Variable Hsk : forall s, P (t_sk s).
  Variable Hobj : forall o ty, P (t_obj o ty).

  Fixpoint sbciv_term_ind (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t} : P t :=
    match t with
    | t_var x => Hvar x
    | t_sym f args => Hsym f args
        (proj1 (Forall_forall P args)
          ((fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj)) : Forall P l :=
              match l with
              | [] => Forall_nil P
              | x :: l' => Forall_cons x (sbciv_term_ind x) (go l')
              end) args))
    | t_att a arg => Hatt a arg (sbciv_term_ind arg)
    | t_fk k arg => Hfk k arg (sbciv_term_ind arg)
    | t_gen g => Hgen g
    | t_sk s => Hsk s
    | t_obj o ty => Hobj o ty
    end.
End TermInd.

Lemma sbciv_first_keys_sub {K X : Type}
    (K_eq_dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) p :
  In p (first_keys K_eq_dec l) -> In p l.
Proof.
  induction l as [|[k0 v0] l IH]; simpl; intro H.
  - exact H.
  - destruct H as [H | H].
    + left. exact H.
    + right. apply filter_In in H. destruct H as [H _]. apply IH. exact H.
Qed.

(* Unfolding of sbc_tr / sbc_sk_omap on t_sym, as a list statement. *)
Fixpoint sbciv_go_tr {V Ty Sym En Fk Att Gen Sk Obj N A : Type}
    (v : sbc_view V Ty Sym En Fk Att Obj N A) (gr : Gen -> option nat)
    (sn : Sk -> option N) (l : list (term V Ty Sym Fk Att Gen Sk Obj))
    : option (list (talg_term V Ty Sym N A Obj)) :=
  match l with
  | [] => Some []
  | a :: l' =>
      match sbc_tr v gr sn a, sbciv_go_tr v gr sn l' with
      | Some a', Some r => Some (a' :: r)
      | _, _ => None
      end
  end.

Lemma sbciv_tr_sym {V Ty Sym En Fk Att Gen Sk Obj N A : Type}
    (v : sbc_view V Ty Sym En Fk Att Obj N A) (gr : Gen -> option nat)
    (sn : Sk -> option N) f args :
  sbc_tr v gr sn (t_sym f args) = option_map (t_sym f) (sbciv_go_tr v gr sn args).
Proof.
  simpl. f_equal. induction args as [|a l IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Fixpoint sbciv_go_omap {V Ty Sym Fk Att Gen SkA SkB Obj : Type}
    (h : SkA -> option SkB) (l : list (term V Ty Sym Fk Att Gen SkA Obj))
    : option (list (term V Ty Sym Fk Att Gen SkB Obj)) :=
  match l with
  | [] => Some []
  | a :: l' =>
      match sbc_sk_omap h a, sbciv_go_omap h l' with
      | Some a', Some r => Some (a' :: r)
      | _, _ => None
      end
  end.

Lemma sbciv_omap_sym {V Ty Sym Fk Att Gen SkA SkB Obj : Type}
    (h : SkA -> option SkB) f args :
  sbc_sk_omap (V:=V) (Ty:=Ty) (Sym:=Sym) (Fk:=Fk) (Att:=Att) (Gen:=Gen)
    (Obj:=Obj) h (t_sym f args) = option_map (t_sym f) (sbciv_go_omap h args).
Proof.
  simpl. f_equal. induction args as [|a l IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Section Lift.
  Context {V Ty Sym En Fk Att Gen Sk Obj N1 N2 A1 A2 : Type}.
  Variable v1 : sbc_view V Ty Sym En Fk Att Obj N1 A1.
  Variable v2 : sbc_view V Ty Sym En Fk Att Obj N2 A2.
  Variable gr1 gr2 : Gen -> option nat.
  Variable sn1 : Sk -> option N1.
  Variable sn2 : Sk -> option N2.
  Variable ren : talg_gen N1 Att -> option (talg_gen N2 Att).
  Variable ok : talg_gen N1 Att -> Prop.
  Hypothesis gen_read : forall z, ok z ->
    exists U0 z2,
      ren z = Some z2 /\
      sbc_tr v1 gr1 sn1 U0 = Some (t_sk (sbc_cell_in v1 z)) /\
      sbc_tr v2 gr2 sn2 U0 = Some (t_sk (sbc_cell_in v2 z2)).

  Lemma sbciv_lift (u : talg_term V Ty Sym N1 Att Obj) :
    (forall z, In z (sbc_term_sks u) -> ok z) ->
    exists U u2,
      sbc_sk_omap ren u = Some u2 /\
      sbc_tr v1 gr1 sn1 U = Some (sbc_sk_map (sbc_cell_in v1) u) /\
      sbc_tr v2 gr2 sn2 U = Some (sbc_sk_map (sbc_cell_in v2) u2).
  Proof.
    induction u as [x | f args IH | a arg IH | k arg IH | g | s | o ty]
      using sbciv_term_ind; intro Hok.
    - exists (t_var x), (t_var x). simpl. repeat split.
    - assert (Hl : forall l : list (term V Ty Sym Empty_set Empty_set Empty_set
                                     (talg_gen N1 Att) Obj),
        (forall a, In a l ->
           (forall z, In z (sbc_term_sks a) -> ok z) ->
           exists U u2,
             sbc_sk_omap ren a = Some u2 /\
          sbc_tr v1 gr1 sn1 U = Some (sbc_sk_map (sbc_cell_in v1) a) /\
          sbc_tr v2 gr2 sn2 U = Some (sbc_sk_map (sbc_cell_in v2) u2)) ->
        (forall z, In z (flat_map sbc_term_sks l) -> ok z) ->
        exists Us us2,
          sbciv_go_omap ren l = Some us2 /\
          sbciv_go_tr v1 gr1 sn1 Us = Some (map (sbc_sk_map (sbc_cell_in v1)) l) /\
          sbciv_go_tr v2 gr2 sn2 Us = Some (map (sbc_sk_map (sbc_cell_in v2)) us2)).
      { intro l. induction l as [|a l IHl]; intros IH' Hok'; simpl in *.
        - exists [], []. repeat split.
        - destruct (IH' a (or_introl eq_refl)
                      (fun z Hz => Hok' z (in_or_app _ _ _ (or_introl Hz))))
            as [U [u2 [H1 [H2 H3]]]].
          destruct IHl as [Us [us2 [K1 [K2 K3]]]].
          { intros b Hb. apply IH'. right. exact Hb. }
          { intros z Hz. apply Hok'. apply in_or_app. right. exact Hz. }
          exists (U :: Us), (u2 :: us2). simpl. rewrite H1, H2, H3, K1, K2, K3.
          repeat split. }
      specialize (Hl args IH Hok).
      destruct Hl as [Us [us2 [H1 [H2 H3]]]].
      exists (t_sym f Us), (t_sym f us2).
      rewrite sbciv_omap_sym, sbciv_tr_sym, sbciv_tr_sym, H1, H2, H3.
      repeat split.
    - destruct a.
    - destruct k.
    - destruct g.
    - destruct s as [n | [x a]].
      + destruct (gen_read _ (Hok _ (or_introl eq_refl)))
          as [U0 [z2 [H1 [H2 H3]]]].
        exists U0, (t_sk z2). simpl. rewrite H1. simpl. repeat split; assumption.
      + destruct (gen_read _ (Hok _ (or_introl eq_refl)))
          as [U0 [z2 [H1 [H2 H3]]]].
        exists U0, (t_sk z2). simpl. rewrite H1. simpl. repeat split; assumption.
    - exists (t_obj o ty), (t_obj o ty). simpl. repeat split.
  Qed.
End Lift.

Theorem sbc_step_iso_vals_proof : sbc_step_iso_vals.
Proof.
  intros V Ty Sym En Fk Att Gen Sk Obj Cls N1 N2 A1 A2 java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec N1_eq_dec N2_eq_dec A1_eq_dec A2_eq_dec P v1 v2
    gr1 gr2 sn1 sn2 f g Hrows Hn1 Hn2 Hval1 Hval2 Hf Hg u w Hcells.
  destruct Hrows as (rep & _ & _ & Hrep & _).
  destruct Hn1 as [_ Hp1]. destruct Hn2 as [_ Hp2].
  assert (Hgen : forall z, sbc_cell_of Att_eq_dec (inst_sch P) v1 z ->
    exists U0 z2,
      sbc_cell_ren Att_eq_dec (inst_sch P) f g z = Some z2 /\
      sbc_tr v1 gr1 sn1 U0 = Some (t_sk (sbc_cell_in v1 z)) /\
      sbc_tr v2 gr2 sn2 U0 = Some (t_sk (sbc_cell_in v2 z2))).
  { intros [n | [x a]] Hz.
    - unfold sbc_cell_of in Hz. apply in_map_iff in Hz.
      destruct Hz as [[n' ty] [Hn' Hin]]. simpl in Hn'. subst n'.
      assert (Hin1 : In (Some n, ty)
                (map (fun p => (Some (fst p), snd p)) (sv_nulls v1))).
      { apply in_map_iff. exists (n, ty). split; [reflexivity | exact Hin]. }
      pose proof (Permutation_in _ (Permutation_sym Hp1) Hin1) as H1.
      apply in_map_iff in H1. destruct H1 as [[s ty'] [E1 Hs]].
      simpl in E1. injection E1 as E1a E1b. subst ty'.
      assert (Hs' : In s (map fst (inst_sks P))).
      { apply in_map_iff. exists (s, ty). split; [reflexivity|].
        exact (sbciv_first_keys_sub _ _ _ Hs). }
      assert (H2 : In (sn2 s, ty)
                (map (fun p => (sn2 (fst p), snd p))
                     (first_keys Sk_eq_dec (inst_sks P)))).
      { apply in_map_iff. exists (s, ty). split; [reflexivity | exact Hs]. }
      pose proof (Permutation_in _ Hp2 H2) as H3.
      apply in_map_iff in H3. destruct H3 as [[m2 ty2] [E2 _]].
      simpl in E2. injection E2 as E2a E2b.
      pose proof (Hg s n Hs' E1a) as Hgs.
      exists (t_sk s), (inl m2). simpl.
      rewrite <- E2a in Hgs. rewrite Hgs. simpl.
      rewrite E1a, <- E2a. simpl. repeat split.
    - unfold sbc_cell_of in Hz. destruct Hz as (e & ty & Hk & He & Hx).
      destruct (Hrep e x Hx) as (t & Hr & Hpt & Hev).
      exists (t_att a t), (inr (f e x, a)). unfold sbc_cell_ren. rewrite Hk.
      split; [reflexivity|].
      pose proof (Hf e t Hpt) as H. rewrite Hev in H. simpl in H.
      simpl. rewrite Hev. rewrite <- H. simpl. split; reflexivity. }
  assert (Hu := sbciv_lift v1 v2 gr1 gr2 sn1 sn2 _ _ Hgen u
    (fun z Hz => Hcells z (in_or_app _ _ _ (or_introl Hz)))).
  assert (Hw := sbciv_lift v1 v2 gr1 gr2 sn1 sn2 _ _ Hgen w
    (fun z Hz => Hcells z (in_or_app _ _ _ (or_intror Hz)))).
  destruct Hu as (U & u2 & Hu1 & Hu2 & Hu3).
  destruct Hw as (W & w2 & Hw1 & Hw2 & Hw3).
  exists u2, w2. split; [exact Hu1|]. split; [exact Hw1|].
  rewrite <- (Hval1 U W _ _ Hu2 Hw2).
  rewrite <- (Hval2 U W _ _ Hu3 Hw3).
  tauto.
Qed.

Print Assumptions sbc_step_iso_vals_proof.
