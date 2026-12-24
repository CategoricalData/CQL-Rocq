(* Proofs for piece delta-empty-schema (statements in Spec/delta_empty_schema.v). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_instance
  Spec.base_mapping Spec.base_saturate Spec.base_schema Spec.base_collage
  Spec.base_decide Spec.delta_inst Spec.delta_empty_schema.

#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* term_eqb answers true on a labelled null with itself. *)
Lemma term_eqb_sk_refl {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (g : Sk) :
  Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec
    (Spec.base_term.t_sk g) (Spec.base_term.t_sk g) = true.
Proof.
  cbn [Spec.base_term.term_eqb].
  destruct (Sk_eq_dec g g) as [_ | H].
  - reflexivity.
  - contradiction H; reflexivity.
Qed.

Section Helpers.

Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

Local Abbreviation run A :=
  (Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A).
Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
Local Abbreviation tm1 :=
  (Spec.base_term.term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
     (Spec.base_talg.talg_gen Sk Att2) Obj).
Local Abbreviation DE :=
  (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Lemma dl_ok_inj {A : Type} (a b : A) :
  (Spec.delta_inst.dl_ok a : run A) = Spec.delta_inst.dl_ok b -> a = b.
Proof.
  intro H. injection H as H'. exact H'.
Qed.

Lemma bind_ok {A B : Type} (m : run A) (f : A -> run B) (b : B) :
  Spec.delta_inst.dl_bind m f = Spec.delta_inst.dl_ok b ->
  exists a, m = Spec.delta_inst.dl_ok a /\ f a = Spec.delta_inst.dl_ok b.
Proof.
  intro H.
  destruct m as [a | w].
  - exists a. split; [reflexivity | exact H].
  - cbn in H. discriminate H.
Qed.

Lemma dl_map_cons {A B : Type} (f : A -> run B) (x : A) (l : list A) :
  Spec.delta_inst.dl_map f (x :: l) =
  Spec.delta_inst.dl_bind (f x)
    (fun b => Spec.delta_inst.dl_bind (Spec.delta_inst.dl_map f l)
                (fun bs => Spec.delta_inst.dl_ok (b :: bs))).
Proof.
  cbn [Spec.delta_inst.dl_map].
  destruct (f x) as [b | w].
  - cbn [Spec.delta_inst.dl_bind].
    destruct (Spec.delta_inst.dl_map f l) as [bs | w'];
      cbn [Spec.delta_inst.dl_bind]; reflexivity.
  - reflexivity.
Qed.

(* The list version of delta_embed, written out at top level. *)
Fixpoint emb_list (ts : list ttm) : run (list tm1) :=
  match ts with
  | [] => Spec.delta_inst.dl_ok []
  | u :: us =>
      Spec.delta_inst.dl_bind (DE u) (fun u' =>
        Spec.delta_inst.dl_bind (emb_list us) (fun us' =>
          Spec.delta_inst.dl_ok (u' :: us')))
  end.

Lemma emb_nil : emb_list [] = Spec.delta_inst.dl_ok [].
Proof. reflexivity. Qed.

Lemma emb_cons (u : ttm) (us : list ttm) :
  emb_list (u :: us) =
  Spec.delta_inst.dl_bind (DE u) (fun u' =>
    Spec.delta_inst.dl_bind (emb_list us) (fun us' =>
      Spec.delta_inst.dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Lemma emb_sym (f : Sym) (ts : list ttm) :
  DE (Spec.base_term.t_sym f ts) =
  Spec.delta_inst.dl_bind (emb_list ts) (fun args' =>
    Spec.delta_inst.dl_ok (Spec.base_term.t_sym f args')).
Proof. reflexivity. Qed.

Lemma emb_sk (g : Spec.base_talg.talg_gen Sk Att2) :
  DE (Spec.base_term.t_sk g) = Spec.delta_inst.dl_ok (Spec.base_term.t_sk g).
Proof. reflexivity. Qed.

Lemma emb_obj (o : Obj) (ty : Ty) :
  DE (Spec.base_term.t_obj o ty) = Spec.delta_inst.dl_ok (Spec.base_term.t_obj o ty).
Proof. reflexivity. Qed.

Lemma emb_var (v : V) (r : tm1) : DE (Spec.base_term.t_var v) = Spec.delta_inst.dl_ok r -> False.
Proof.
  intro H. cbn in H. discriminate H.
Qed.

(* An embedded term that succeeded is the term read by talg_term_as_term.
   The list of arguments is a nested fixpoint inside the symbol case. *)
Fixpoint embed_ok (y : ttm) {struct y} : forall r : tm1,
    DE y = Spec.delta_inst.dl_ok r ->
    r = Spec.delta_empty_schema.talg_term_as_term y :=
  match y as y0 return forall r : tm1,
      DE y0 = Spec.delta_inst.dl_ok r ->
      r = Spec.delta_empty_schema.talg_term_as_term y0 with
  | Spec.base_term.t_var v => fun r H => False_rect _ (emb_var v r H)
  | Spec.base_term.t_sym f args => fun r H =>
      match bind_ok _ _ _ (eq_trans (eq_sym (emb_sym f args)) H) with
      | @ex_intro _ _ rs (conj Hrs Hr) =>
          eq_trans (eq_sym (dl_ok_inj _ _ Hr))
            (f_equal (fun l => Spec.base_term.t_sym f l)
               ((fix go (ts : list ttm) {struct ts} : forall rs0 : list tm1,
                   emb_list ts = Spec.delta_inst.dl_ok rs0 ->
                   rs0 = List.map (fun x => Spec.delta_empty_schema.talg_term_as_term x) ts :=
                  match ts as ts0 return forall rs0 : list tm1,
                      emb_list ts0 = Spec.delta_inst.dl_ok rs0 ->
                      rs0 = List.map (fun x => Spec.delta_empty_schema.talg_term_as_term x) ts0 with
                  | [] => fun rs0 H0 => eq_sym (dl_ok_inj _ _ (eq_trans emb_nil H0))
                  | u :: us => fun rs0 H0 =>
                      match bind_ok _ _ _ (eq_trans (emb_cons u us) H0) with
                      | @ex_intro _ _ u' (conj Hu Hr1) =>
                          match bind_ok _ _ _ Hr1 with
                          | @ex_intro _ _ us' (conj Hus Hr2) =>
                              eq_trans (eq_sym (dl_ok_inj _ _ Hr2))
                                (f_equal2 (fun a1 b => a1 :: b)
                                   (embed_ok u u' Hu) (go us us' Hus))
                          end
                      end
                  end) args rs Hrs))
      end
  | Spec.base_term.t_obj o ty => fun r H =>
      eq_sym (dl_ok_inj _ _ (eq_trans (emb_obj o ty) H))
  | Spec.base_term.t_sk s => fun r H =>
      eq_sym (dl_ok_inj _ _ (eq_trans (emb_sk s) H))
  | Spec.base_term.t_att a _ => fun r H => match a with end
  | Spec.base_term.t_fk k _ => fun r H => match k with end
  | Spec.base_term.t_gen g => fun r H => match g with end
  end.

End Helpers.

(* ------------------------------------------------------------------ *)
(* The law.                                                            *)
(* ------------------------------------------------------------------ *)

Lemma delta_empty_schema_proof : delta_empty_schema.
Proof.
  unfold delta_empty_schema.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M J A out Hsrc H.
  unfold Spec.delta_inst.delta_inst in H.
  apply bind_ok in H as [rows [Hrows H]].
  unfold Spec.delta_inst.delta_rows in Hrows.
  rewrite Hsrc in Hrows.
  cbn [Spec.delta_inst.dl_map Spec.delta_inst.dl_bind List.concat] in Hrows.
  apply dl_ok_inj in Hrows. subst rows.
  apply bind_ok in H as [data [Hdata H]].
  cbn [Spec.delta_inst.dl_map] in Hdata.
  apply dl_ok_inj in Hdata. subst data.
  apply bind_ok in H as [eqs1 [Heqs1 H]].
  apply bind_ok in H as [sks [Hsks H]].
  apply dl_ok_inj in H. subst out.
  (* the saturated-null equations are all empty *)
  assert (Hsk : List.concat sks = []).
  { revert sks Hsks.
    generalize (Spec.base_talg.talg_sks A) as l.
    induction l as [| p ps IH]; intros sks Hsks.
    - cbn [Spec.delta_inst.dl_map] in Hsks.
      apply dl_ok_inj in Hsks. subst sks. reflexivity.
    - rewrite dl_map_cons in Hsks.
      apply bind_ok in Hsks as [b [Hb Hsks']].
      apply bind_ok in Hsks' as [bs [Hbs Hr]].
      apply dl_ok_inj in Hr. subst sks.
      apply bind_ok in Hb as [a [Ha Hb2]].
      rewrite emb_sk in Ha.
      apply dl_ok_inj in Ha. subst a.
      apply dl_ok_inj in Hb2. subst b.
      unfold Spec.delta_inst.delta_eq_if, Spec.delta_inst.delta_term_eqb.
      rewrite term_eqb_sk_refl.
      cbn [List.concat].
      rewrite (IH bs Hbs).
      reflexivity. }
  (* the type algebra's equations *)
  assert (Hc1 : List.concat eqs1 =
    Spec.delta_empty_schema.talg_eqs_as_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec A).
  { unfold Spec.delta_empty_schema.talg_eqs_as_inst_eqs.
    revert eqs1 Heqs1.
    generalize (Spec.base_talg.talg_eqs A) as l.
    induction l as [| e es IH]; intros eqs1 Heqs1.
    - cbn [Spec.delta_inst.dl_map] in Heqs1.
      apply dl_ok_inj in Heqs1. subst eqs1. reflexivity.
    - rewrite dl_map_cons in Heqs1.
      apply bind_ok in Heqs1 as [b [Hb Heqs1']].
      apply bind_ok in Heqs1' as [bs [Hbs Hr]].
      apply dl_ok_inj in Hr. subst eqs1.
      destruct e as [x y].
      apply bind_ok in Hb as [a [Ha Hb2]].
      apply bind_ok in Hb2 as [a2 [Ha2 Hb3]].
      apply embed_ok in Ha.
      apply embed_ok in Ha2.
      subst a a2.
      apply dl_ok_inj in Hb3. subst b.
      cbn [List.concat List.flat_map fst snd].
      rewrite (IH bs Hbs).
      unfold Spec.delta_inst.delta_eq_if, Spec.delta_inst.delta_term_eqb.
      reflexivity. }
  rewrite Hsk, app_nil_r, Hc1.
  reflexivity.
Qed.

Lemma delta_empty_schema_of_inst_proof : delta_empty_schema_of_inst.
Proof.
  unfold delta_empty_schema_of_inst.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    M I d fuel JT A out Hsrc _ _ Hd.
  eapply delta_empty_schema_proof; eassumption.
Qed.
