(* Proofs for piece pi-pres. Statements: Spec/pi_pres.v.
   Proved here: pi_pres_gens_proof, pi_pres_tables_rows_proof. *)

From Stdlib Require Import List PeanoNat Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_mapping Spec.base_saturate
  Spec.base_talg Spec.pi_inst Spec.pi_pres.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Helpers on lists.                                                   *)
(* ------------------------------------------------------------------ *)

(* The n-th element of ys is listed with its number a + n. *)
Lemma nth_combine_in {B : Type} (ys : list B) :
  forall a n (y : B), nth_error ys n = Some y ->
  In (a + n, y) (combine (seq a (length ys)) ys).
Proof.
  induction ys as [|y0 ys IH]; intros a n y Hn.
  - destruct n; cbn in Hn; discriminate Hn.
  - destruct n as [|m]; cbn in Hn.
    + injection Hn as <-. cbn [seq combine length]. left. f_equal. lia.
    + cbn [seq combine length]. right.
      replace (a + S m) with (S a + m) by lia.
      apply IH. exact Hn.
Qed.

(* Key lookup in a list keyed by the numbers a, a+1,...: the n-th entry. *)
Lemma key_seq {Y Z : Type} (G : Y -> Z) (ys : list Y) :
  forall a n (y : Y), nth_error ys n = Some y ->
  Spec.base_saturate.key_lookup Nat.eq_dec (a + n)
    (map (fun p => (fst p, G (snd p))) (combine (seq a (length ys)) ys))
  = Some (G y).
Proof.
  induction ys as [|y0 ys IH]; intros a n y Hn.
  - destruct n; cbn in Hn; discriminate Hn.
  - destruct n as [|m]; cbn in Hn.
    + injection Hn as <-.
      cbn [seq combine length map Spec.base_saturate.key_lookup fst snd].
      try rewrite Nat.add_0_r.
      destruct (Nat.eq_dec a a) as [_ | Hne].
      * reflexivity.
      * exfalso. apply Hne. reflexivity.
    + cbn [seq combine length map Spec.base_saturate.key_lookup fst snd].
      destruct (Nat.eq_dec (a + S m) a) as [Heq | Hne].
      * exfalso. lia.
      * simpl.
        replace (a + S m) with (S a + m) by lia.
        apply IH. exact Hn.
Qed.

Lemma ent_refl {V Ty Sym Fk Att Y Sk Obj : Type}
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Y_eq_dec : forall x y : Y, {x = y} + {x <> y}) (g : Y) :
  Spec.base_saturate.ent_term_eqb Fk_eq_dec Y_eq_dec
    (@Spec.base_term.t_gen V Ty Sym Fk Att Y Sk Obj g)
    (@Spec.base_term.t_gen V Ty Sym Fk Att Y Sk Obj g) = true.
Proof.
  cbn [Spec.base_saturate.ent_term_eqb].
  destruct (Y_eq_dec g g) as [_ | Hne].
  - reflexivity.
  - exfalso. apply Hne. reflexivity.
Qed.

Lemma ent_neq {V Ty Sym Fk Att Y Sk Obj : Type}
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Y_eq_dec : forall x y : Y, {x = y} + {x <> y}) (g h : Y) :
  g <> h ->
  Spec.base_saturate.ent_term_eqb Fk_eq_dec Y_eq_dec
    (@Spec.base_term.t_gen V Ty Sym Fk Att Y Sk Obj g)
    (@Spec.base_term.t_gen V Ty Sym Fk Att Y Sk Obj h) = false.
Proof.
  intro Hne.
  cbn [Spec.base_saturate.ent_term_eqb].
  destruct (Y_eq_dec g h) as [e | _].
  - exfalso. apply Hne. exact e.
  - reflexivity.
Qed.

(* In a NoDup list, the row lookup of the n-th generator is the number a+n. *)
Lemma nfs_seq {V Ty Sym Fk Att Y Sk Obj : Type}
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Y_eq_dec : forall x y : Y, {x = y} + {x <> y}) (ys : list Y) :
  NoDup ys ->
  forall a n (y : Y), nth_error ys n = Some y ->
  Spec.base_saturate.nfs_lookup Fk_eq_dec Y_eq_dec
    (@Spec.base_term.t_gen V Ty Sym Fk Att Y Sk Obj y)
    (map (fun p => (@Spec.base_term.t_gen V Ty Sym Fk Att Y Sk Obj (snd p),
                    fst p))
         (combine (seq a (length ys)) ys))
  = Some (a + n).
Proof.
  induction ys as [|y0 ys IH]; intros ND a n y Hn.
  - destruct n; cbn in Hn; discriminate Hn.
  - assert (Hni : ~ In y0 ys) by (inversion ND; assumption).
    assert (NDl : NoDup ys) by (inversion ND; assumption).
    destruct n as [|m]; cbn in Hn.
    + injection Hn as <-.
      cbn [seq combine length map Spec.base_saturate.nfs_lookup].
      rewrite (ent_refl Fk_eq_dec Y_eq_dec).
      try rewrite Nat.add_0_r.
      reflexivity.
    + assert (Hne : y <> y0).
      { intro Heq. subst y. apply Hni. exact (nth_error_In _ _ Hn). }
      cbn [seq combine length map Spec.base_saturate.nfs_lookup].
      rewrite (ent_neq Fk_eq_dec Y_eq_dec y y0 Hne).
      simpl.
      replace (a + S m) with (S a + m) by lia.
      apply (IH NDl (S a) m y Hn).
Qed.

(* ------------------------------------------------------------------ *)
(* Lemmas on the tables of a presentation.                            *)
(* ------------------------------------------------------------------ *)

(* A row of the tables, number n, of entity en, puts n in sat_en. *)
Lemma in_sat_en {V Ty Sym Fk Att Gen Sk Obj En : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
  (n : nat) (en : En) (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) :
  In (n, (en, t)) (Spec.base_saturate.sat_rows T) ->
  In n (Spec.base_saturate.sat_en En_eq_dec T en).
Proof.
  intro Hin.
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  apply in_map_iff. exists (n, t). split; [reflexivity |].
  apply in_map_iff. exists (n, (en, t)). split; [reflexivity |].
  apply filter_In. split; [exact Hin |].
  cbn.
  destruct (En_eq_dec en en) as [_ | Hne].
  - reflexivity.
  - exfalso. apply Hne. reflexivity.
Qed.

Lemma tb_en {V Ty Sym Fk Att Sk Obj En : Type}
  (En_eq_dec : forall x y : En, {x = y} + {x <> y})
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att (En * nat) Sk Obj)
  (rows : list (En * nat)) (n : nat) (r : En * nat) :
  Spec.base_saturate.sat_rows T
  = map (fun p => (fst p, (fst (snd p),
                   @Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj
                     (snd p))))
        (combine (seq 0 (length rows)) rows) ->
  nth_error rows n = Some r ->
  In n (Spec.base_saturate.sat_en En_eq_dec T (fst r)).
Proof.
  intros Hrows Hn.
  apply (in_sat_en En_eq_dec T n (fst r)
           (@Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj r)).
  rewrite Hrows.
  pose proof (nth_combine_in rows 0 n r Hn) as Hc.
  rewrite Nat.add_0_l in Hc.
  apply in_map_iff. exists (n, r). split; [reflexivity | exact Hc].
Qed.

Lemma tb_repr {V Ty Sym Fk Att Sk Obj En : Type}
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att (En * nat) Sk Obj)
  (rows : list (En * nat)) (n : nat) (r : En * nat) :
  Spec.base_saturate.sat_rows T
  = map (fun p => (fst p, (fst (snd p),
                   @Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj
                     (snd p))))
        (combine (seq 0 (length rows)) rows) ->
  nth_error rows n = Some r ->
  Spec.base_saturate.sat_repr T n
  = Some (@Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj r).
Proof.
  intros Hrows Hn.
  unfold Spec.base_saturate.sat_repr.
  rewrite Hrows.
  pose proof (key_seq (fun y => (fst y,
                @Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj y))
                rows 0 n r Hn) as Hk.
  cbn beta in Hk.
  rewrite Nat.add_0_l in Hk.
  rewrite Hk.
  reflexivity.
Qed.

Lemma tb_gen {V Ty Sym Fk Att Sk Obj En : Type}
  (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
  (Gen_eq_dec : forall x y : En * nat, {x = y} + {x <> y})
  (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att (En * nat) Sk Obj)
  (rows : list (En * nat)) (n : nat) (r : En * nat) :
  NoDup rows ->
  Spec.base_saturate.sat_nfs T
  = map (fun p => (@Spec.base_term.t_gen V Ty Sym Fk Att (En * nat) Sk Obj
                     (snd p), fst p))
        (combine (seq 0 (length rows)) rows) ->
  nth_error rows n = Some r ->
  Spec.base_saturate.sat_gen Fk_eq_dec Gen_eq_dec T r = Some n.
Proof.
  intros ND Hnfs Hn.
  unfold Spec.base_saturate.sat_gen, Spec.base_saturate.sat_row_of.
  rewrite Hnfs.
  pose proof (@nfs_seq V Ty Sym Fk Att (En * nat) Sk Obj Fk_eq_dec Gen_eq_dec rows ND 0 n r Hn) as Hl.
  rewrite Nat.add_0_l in Hl.
  exact Hl.
Qed.

(* ------------------------------------------------------------------ *)
(* The rows of a finished run are unique.                              *)
(* ------------------------------------------------------------------ *)

Lemma existsb_not_in {A : Type} (f : A -> bool) (l : list A) (x : A) :
  existsb f l = false -> In x l -> f x = false.
Proof.
  intros Hf Hin. destruct (f x) eqn:Efx; [| reflexivity].
  exfalso.
  assert (existsb f l = true) as Ht.
  { apply existsb_exists. exists x. split; [exact Hin | exact Efx]. }
  congruence.
Qed.

Lemma eqd_refl_true {A : Type} (d : forall x y : A, {x = y} + {x <> y}) (a : A) :
  (if d a a then true else false) = true.
Proof.
  destruct (d a a) as [_ | Hne].
  - reflexivity.
  - exfalso. apply Hne. reflexivity.
Qed.

Lemma ppc_nodup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
  {En2_eq_dec : forall x y : En2, {x = y} + {x <> y}}
  {M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  {rows seen : list (En2 * nat)} {u : unit} :
  NoDup seen ->
  Spec.pi_pres.pp_check_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    En2_eq_dec M seen rows
    = @Spec.pi_pres.ppr_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj unit u ->
  NoDup (rev seen ++ rows).
Proof.
  revert seen u.
  induction rows as [|r rows IH]; intros seen u Hs H.
  - rewrite app_nil_r. apply NoDup_rev. exact Hs.
  - cbn [Spec.pi_pres.pp_check_rows] in H.
    revert H.
    repeat (cbn beta iota;
            match goal with
            | |- context [if ?b then _ else _] =>
                let E := fresh "Ec" in destruct b eqn:E
            end).
    all: try (intro H; discriminate H).
    intro H.
    assert (Hnd : NoDup (r :: seen)).
    { apply NoDup_cons.
      - intro Hin.
        match goal with
        | Hf : existsb _ seen = false |- _ =>
            pose proof (existsb_not_in _ _ _ Hf Hin) as Hg
        end.
        cbn beta in Hg.
        rewrite eqd_refl_true in Hg.
        discriminate Hg.
      - exact Hs. }
    pose proof (IH (r :: seen) u Hnd H) as IH'.
    cbn [rev] in IH'.
    assert (E : rev seen ++ r :: rows = (rev seen ++ [r]) ++ rows)
      by exact (app_assoc (rev seen) [r] rows).
    rewrite E. exact IH'.
Qed.

(* ------------------------------------------------------------------ *)
(* Unfolding a finished run.                                           *)
(* ------------------------------------------------------------------ *)

Ltac brk :=
  repeat (cbn beta iota zeta in *; try discriminate;
          match goal with
          | H : context [match ?x with _ => _ end] |- _ =>
              let E := fresh "Hb" in
              revert H; destruct x eqn:E; intro H
          end).

(* ------------------------------------------------------------------ *)
(* The two propositions.                                               *)
(* ------------------------------------------------------------------ *)

Theorem pi_pres_gens_proof : Spec.pi_pres.pi_pres_gens.
Proof.
  unfold Spec.pi_pres.pi_pres_gens.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M IT AI o out _ _ H.
  unfold Spec.pi_pres.pi_pres, Spec.pi_pres.pp_bind in H.
  brk.
  injection H as <-.
  cbn [Spec.pi_pres.ppo_pres].
  repeat split; reflexivity.
Qed.

Theorem pi_pres_tables_rows_proof : Spec.pi_pres.pi_pres_tables_rows.
Proof.
  unfold Spec.pi_pres.pi_pres_tables_rows.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M IT AI o out n r _ _ H Hnth.
  unfold Spec.pi_pres.pi_pres, Spec.pi_pres.pp_bind in H.
  brk.
  pose proof (ppc_nodup (NoDup_nil _) Hb) as Hnd.
  cbn [rev app] in Hnd.
  injection H as <-.
  cbn [Spec.pi_pres.ppo_tables].
  split.
  - eapply tb_en; [reflexivity | exact Hnth].
  - split.
    + eapply tb_repr; [reflexivity | exact Hnth].
    + eapply tb_gen; [exact Hnd | reflexivity | exact Hnth].
Qed.
