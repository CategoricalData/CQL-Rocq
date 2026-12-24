(* Step ecl_s_fk_commute of eval-comp-law, part num. The read-back tables follow eval's foreign keys: when the
   numbered row (j, s) has eval entry l and l sends k to y, then sat_fks
   sends (j, k) to y's number. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_saturate Spec.base_talg Spec.rel_query
  Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_s_read.
Module E := Spec.eval_inst.
Set Warnings "-register-all".

(* A traverse whose results keep the key: the entry of a key with a
   unique element is that element's result. *)
Lemma ecl_fkc_trav_lookup {P K B Er : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (key : P -> K) (f : P -> (K * B) + Er) :
  (forall p b, f p = inl b -> fst b = key p) ->
  forall l fks, ecl_traverse f l = inl fks ->
  forall p, In p l -> (forall p', In p' l -> key p' = key p -> p' = p) ->
  exists b, f p = inl b /\ key_lookup Kd (key p) fks = Some (snd b).
Proof.
  intros Hf l. induction l as [|p0 l IH]; intros fks Ht p Hp Hu; [destruct Hp|].
  cbn in Ht. destruct (f p0) as [b0|e0] eqn:E0; [|discriminate Ht].
  destruct (ecl_traverse f l) as [bs|e1] eqn:E1; [|discriminate Ht].
  injection Ht as <-. destruct b0 as [k0 v0]. cbn [key_lookup].
  pose proof (Hf _ _ E0) as Hk0. cbn in Hk0.
  destruct (Kd (key p) k0) as [Ek|Nk].
  - assert (p0 = p) as <- by (apply Hu; [left; reflexivity|congruence]).
    exists (k0, v0). split; [exact E0|reflexivity].
  - destruct Hp as [<-|Hp]; [exfalso; apply Nk; symmetry; exact Hk0|].
    apply (IH bs eq_refl p Hp). intros p' Hp' Ep'. apply Hu; [right; exact Hp'|exact Ep'].
Qed.

(* A key-keeping traverse over a key list: the first entry of k in the
   result is the result of the first entry of k. *)
Lemma ecl_fkc_trav_first {K X B Er : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (f : K * X -> (K * B) + Er) :
  (forall p b, f p = inl b -> fst b = fst p) ->
  forall l l', ecl_traverse f l = inl l' ->
  forall k y, key_lookup Kd k l = Some y ->
  exists b, f (k, y) = inl b /\ key_lookup Kd k l' = Some (snd b).
Proof.
  intros Hf l. induction l as [|[k0 y0] l IH]; intros l' Ht k y Hk; [discriminate Hk|].
  cbn in Ht. destruct (f (k0, y0)) as [b0|e0] eqn:E0; [|discriminate Ht].
  destruct (ecl_traverse f l) as [bs|e1] eqn:E1; [|discriminate Ht].
  injection Ht as <-. pose proof (Hf _ _ E0) as Hk0. cbn in Hk0.
  destruct b0 as [k1 v1]. cbn in Hk0. subst k1.
  cbn [key_lookup] in Hk |- *.
  destruct (Kd k k0) as [->|Nk].
  - injection Hk as <-. exists (k0, v1). split; [exact E0|reflexivity].
  - exact (IH bs eq_refl k y Hk).
Qed.

Section Num.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
Context (V_eq_dec : forall x y : V, {x = y} + {x <> y})
  (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
  (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
  (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
  (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
  (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
  (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
  (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
  (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}).

Local Abbreviation RD := (ecl_row_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
Local Abbreviation IDX := (ecl_index V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
  Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

Lemma ecl_fkc_num (o1 : E.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    fks j s l k y :
  ecl_fks V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 = inl fks ->
  In (j, s) (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) ->
  key_lookup RD s (E.evo_fks o1) = Some l ->
  key_lookup Fk2_eq_dec k l = Some y ->
  exists j' m,
    ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 y = Some j'
    /\ key_lookup Nat.eq_dec j fks = Some m
    /\ key_lookup Fk2_eq_dec k m = Some j'.
Proof.
  intros Hf Hj Hl Hk. unfold ecl_fks in Hf.
  match type of Hf with ecl_traverse ?F _ = _ =>
    assert (HF : forall p b, F p = inl b -> fst b = fst p) end.
  { intros p b H. cbn beta in H.
    destruct (key_lookup RD (snd p) (E.evo_fks o1)) as [l0|]; [|discriminate H].
    match type of H with match ?X with _ => _ end = _ =>
      destruct X as [l1|]; [|discriminate H] end.
    injection H as <-. reflexivity. }
  assert (HU : forall p', In p' (ecl_numbered V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) ->
      fst p' = fst (j, s) -> p' = (j, s)).
  { intros [j' s'] Hp' Ej. cbn in Ej. subst j'. f_equal.
    unfold ecl_numbered in Hj, Hp'.
    apply Proofs.eval_comp_law_s_read.ecl_read_s_number_iff in Hj as [i1 [_ [_ H1]]].
    apply Proofs.eval_comp_law_s_read.ecl_read_s_number_iff in Hp' as [i2 [_ [_ H2]]].
    exact (Proofs.eval_comp_law_s_read.ecl_read_s_index_inj V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      _ _ _ _ H2 H1). }
  destruct (ecl_fkc_trav_lookup Nat.eq_dec fst _ HF _ _ Hf (j, s) Hj HU)
    as [b [Eb Hb]].
  cbn beta in Eb. cbn [snd fst] in Eb, Hb. rewrite Hl in Eb.
  destruct (ecl_traverse (ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 s) l) as [l'|]
    eqn:El; [|discriminate Eb].
  injection Eb as <-. cbn [fst snd] in Hb.
  assert (HF2 : forall p b, ecl_fk_entry V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 s p = inl b ->
      fst b = fst p).
  { intros p b H. unfold ecl_fk_entry in H.
    destruct (ecl_row_id _ _ _ _ _ _ _ _ _ o1 (snd p)); [|discriminate H].
    injection H as <-. reflexivity. }
  destruct (ecl_fkc_trav_first Fk2_eq_dec _ HF2 _ _ El k y Hk) as [b' [Eb' Hb']].
  unfold ecl_fk_entry in Eb'. cbn [fst snd] in Eb'.
  destruct (ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec o1 y) as [j'|] eqn:Ey; [|discriminate Eb'].
  injection Eb' as <-. exists j', l'. split; [reflexivity|split; [exact Hb|exact Hb']].
Qed.

End Num.

Print Assumptions ecl_fkc_num.
