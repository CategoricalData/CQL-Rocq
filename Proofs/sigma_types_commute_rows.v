(* Piece sigma-types-commute: reading rows from correct tables
   (for the remaining row_fact of sigma_types_commute_reduce). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_saturate Spec.base_talg
  Spec.base_decide_sound Spec.base_saturate_correct.
Set Warnings "-register-all".

Section Rows.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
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

  (* The type algebra's reading of an entity term is saturation's (the
     two fixpoints have the same body). *)
  Lemma talg_nf_sat_nf (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
    forall t : tm, talg_nf Fk_eq_dec Gen_eq_dec T t = sat_nf Fk_eq_dec Gen_eq_dec T t.
  Proof. intro t. reflexivity. Qed.

  (* With row ids not repeated, a row's representative is what sat_repr
     gives. *)
  Lemma sat_repr_of_in (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) x en r :
    NoDup (map fst (sat_rows T)) -> In (x, (en, r)) (sat_rows T) ->
    sat_repr T x = Some r.
  Proof.
    unfold sat_repr. generalize (sat_rows T) as l.
    induction l as [|[y [en' r']] l IH]; intros Hnd Hin; [destruct Hin|].
    cbn [key_lookup]. inversion Hnd as [|y' l' Hny Hnd']; subst.
    destruct (Nat.eq_dec x y) as [<-|n].
    - destruct Hin as [E|Hin]; [injection E as -> ->; reflexivity|].
      exfalso. apply Hny. apply (in_map fst l (x, (en, r))). exact Hin.
    - destruct Hin as [E|Hin]; [injection E as E1 _ _; congruence|].
      apply IH; assumption.
  Qed.

  Local Abbreviation PV I := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I).
  Local Abbreviation ET I := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I).

  (* Correct tables: an entity term reads as a row, and its
     representative (sat_repr) is provably equal to it. *)
  Lemma row_of_presents I (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en t :
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec I T ->
    ET I en t ->
    exists x r, talg_nf Fk_eq_dec Gen_eq_dec T t = Some x /\ sat_repr T x = Some r
      /\ ET I en r /\ PV I t r.
  Proof.
    intros [Hnd [Hrep [Hall _]]] Ht.
    destruct (Hall en t Ht) as [x [r [Hnf [Hin Hpv]]]].
    exists x, r. rewrite talg_nf_sat_nf. split; [exact Hnf|].
    split; [exact (sat_repr_of_in T x en r Hnd Hin)|].
    split; [exact (Hrep x en r Hin)|exact Hpv].
  Qed.

  (* Correct tables: provably equal entity terms read as the same row. *)
  Lemma nf_eq_of_presents I (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) en en' t t' :
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec I T ->
    ET I en t -> ET I en' t' -> PV I t t' ->
    talg_nf Fk_eq_dec Gen_eq_dec T t = talg_nf Fk_eq_dec Gen_eq_dec T t'.
  Proof.
    intros HP Ht Ht' Hpv.
    destruct HP as [Hnd [Hrep [Hall [Hone _]]]].
    destruct (Hall en t Ht) as [x [r [Hnf [Hin Hp]]]].
    destruct (Hall en' t' Ht') as [x' [r' [Hnf' [Hin' Hp']]]].
    rewrite (talg_nf_sat_nf T t), (talg_nf_sat_nf T t'), Hnf, Hnf'. f_equal.
    apply (Hone x x' en en' r r' Hin Hin').
    unfold pres_provable in *.
    eapply pv_trans; [eapply pv_symm; exact Hp|].
    eapply pv_trans; [exact Hpv|exact Hp'].
  Qed.
End Rows.
