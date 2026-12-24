(* dlt-h-ax-obs, bridge lemma.
   A term u of y(t) of a sort, all of whose variables are one variable v, read
   (dm_interp) under an environment with E v = inl n, matches trans_x / talg_nf /
   delta_embed of u with v replaced by a term r whose row is n.
   No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_talg Spec.base_saturate Spec.delta_inst Spec.base_collage.
From CqlCoq Require Spec.dlt_model Spec.pi_inst.
From CqlCoq Require Import Proofs.base_term Proofs.map_trans_respects_tables.
Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Bridge.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.
  Variable Vd : forall x y : V, {x = y} + {x <> y}.
  Variable Tyd : forall x y : Ty, {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk2d : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2d : forall x y : Att2, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable En2d : forall x y : En2, {x = y} + {x <> y}.
  Variable YT : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj.

  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Empty_set Att2) Obj).
  Local Abbreviation ttm := (talg_term V Ty Sym Empty_set Att2 Obj).
  Local Abbreviation FKm := (sat_fk Fk2d YT).
  Local Abbreviation GEm := (sat_gen Fk2d Spec.pi_inst.pi_unit_eq_dec YT).
  Local Abbreviation ksort :=
    (kb_sort Vd Tyd Symd Fk2d Att2d Spec.pi_inst.pi_unit_eq_dec empty_set_eq_dec Objd En2d).
  Local Abbreviation tx := (trans_x Fk2d Spec.pi_inst.pi_unit_eq_dec YT).
  Local Abbreviation nf := (talg_nf Fk2d Spec.pi_inst.pi_unit_eq_dec YT).
  Local Abbreviation emb :=
    (delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation runD := (delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation AT := (fun (a : Att2) (x : nat) => (t_sk (inr (x, a)) : tm1)).

  Local Abbreviation I := (Spec.dlt_model.dm_interp FKm GEm
      (fun e : Empty_set => match e with end : option (nat + tm1)) AT).

  Fixpoint dmis (E : V -> (nat + tm1)%type) (ts : list tm2) : option (list tm1) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match I E u, dmis E us with
        | Some (inr a), Some r => Some (a :: r)
        | _, _ => None
        end
    end.

  Lemma I_sym E f l :
    I E (t_sym f l) = match dmis E l with Some r => Some (inr (t_sym f r)) | None => None end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (I E a) as [[x|w]|]; [reflexivity| |reflexivity].
    destruct (dmis E l) as [ws|];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.

  Fixpoint tgo (ts : list tm2) : ta_run V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (list ttm) :=
    match ts with
    | [] => ta_ok []
    | u :: us =>
        match tx u with
        | ta_stop w => ta_stop w
        | ta_ok u' =>
            match tgo us with
            | ta_stop w => ta_stop w
            | ta_ok us' => ta_ok (u' :: us')
            end
        end
    end.

  Lemma tx_sym f l :
    tx (t_sym f l) = match tgo l with ta_stop w => ta_stop w | ta_ok l' => ta_ok (t_sym f l') end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (tx a) as [u'|w]; [|reflexivity].
    destruct (tgo l) as [ls|w];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.

  Fixpoint ego (ys : list ttm) : runD (list tm1) :=
    match ys with
    | [] => dl_ok []
    | u :: us => dl_bind (emb u) (fun u' => dl_bind (ego us) (fun us' => dl_ok (u' :: us')))
    end.

  Lemma emb_sym f l :
    emb (t_sym f l) = dl_bind (ego l) (fun l' => dl_ok (t_sym f l')).
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *. unfold dl_bind in IH |- *.
    destruct (emb a) as [u'|w]; [|reflexivity].
    destruct (ego l) as [ls|w];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.

  Lemma nf_not_tx (r : tm2) n : nf r = Some n -> forall l, tx r = ta_ok l -> False.
  Proof.
    intros H l. destruct r; cbn in H |- *; try discriminate; intro H2; discriminate.
  Qed.

  Section Fix.
    Variable v : V.
    Variable E : V -> (nat + tm1)%type.
    Variable n : nat.
    Variable r : tm2.
    Variable HE : E v = inl n.
    Variable Hr : nf r = Some n.
    Variable syms : list (head Ty Sym Fk2 Att2 unit Empty_set Obj * (list (Ty + En2) * (Ty + En2))).
    Variable c : list (V * (Ty + En2)).
    Variable Hc : forall x s', ctx_lookup V Ty En2 Vd x c = Some s' -> x = v.

    Definition Q (u : tm2) : Prop := forall s, ksort syms c u = Some s ->
      (forall m, nf (subst1 Vd v r u) = Some m -> I E u = Some (inl m)) /\
      (forall l a, tx (subst1 Vd v r u) = ta_ok l -> emb l = dl_ok a ->
         I E u = Some (inr a)).

    Lemma list_bridge : forall args ss,
      Forall Q args ->
      Forall2 (fun a x => ksort syms c a = Some x) args ss ->
      forall ls rs, tgo (map (subst1 Vd v r) args) = ta_ok ls -> ego ls = dl_ok rs ->
      dmis E args = Some rs.
    Proof.
      intros args ss HQ. revert ss.
      induction HQ as [|a args Ha Hargs IH]; intros ss H2 ls rs Ht He.
      - cbn in Ht. injection Ht as <-. cbn in He. injection He as <-. reflexivity.
      - inversion H2 as [|a0 x0 l0 ss0 H3 H4]; subst. cbn [map tgo] in Ht.
        destruct (tx (subst1 Vd v r a)) as [u'|w] eqn:Hu; try discriminate.
        destruct (tgo (map (subst1 Vd v r) args)) as [us'|w] eqn:Hus; try discriminate.
        injection Ht as <-. cbn [ego] in He. unfold dl_bind in He.
        destruct (emb u') as [x|w] eqn:Hx; try discriminate.
        destruct (ego us') as [r0|w] eqn:Hr0; try discriminate.
        injection He as <-.
        cbn [dmis]. rewrite (proj2 (Ha _ H3) u' x Hu Hx).
        rewrite (IH _ H4 us' r0 eq_refl Hr0). reflexivity.
    Qed.

    Lemma bridge : forall u, Q u.
    Proof.
      refine (term_induction_proof V Ty Sym Fk2 Att2 unit Empty_set Obj Q _ _ _ _ _ _ _).
      - intros y s Hs. cbn [kb_sort] in Hs.
        pose proof (Hc _ _ Hs) as ->.
        split.
        + intros m Hm. cbn [subst1] in Hm.
          destruct (Vd v v) as [_|C]; [|contradiction C; reflexivity].
          cbn [Spec.dlt_model.dm_interp]. rewrite HE. rewrite Hr in Hm.
          injection Hm as <-. reflexivity.
        + intros l a Hl _. cbn [subst1] in Hl.
          destruct (Vd v v) as [_|C]; [|contradiction C; reflexivity].
          exfalso. exact (nf_not_tx r n Hr l Hl).
      - intros f args IH s Hs.
        apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
        split.
        + intros m Hm. cbn [subst1] in Hm. cbn in Hm. discriminate.
        + intros l a Hl Ha. cbn [subst1] in Hl. rewrite tx_sym in Hl.
          destruct (tgo (map (subst1 Vd v r) args)) as [ls|w] eqn:Ht; try discriminate.
          injection Hl as <-. rewrite emb_sym in Ha. unfold dl_bind in Ha.
          destruct (ego ls) as [rs|w] eqn:He; try discriminate.
          injection Ha as <-.
          rewrite I_sym, (list_bridge args ss IH Hargs ls rs Ht He). reflexivity.
      - intros a u IHu s Hs.
        apply ksort_att_inv in Hs. destruct Hs as [s0 [_ Hu]].
        split.
        + intros m Hm. cbn [subst1 talg_nf] in Hm. discriminate.
        + intros l b Hl Hb. cbn [subst1 trans_x] in Hl.
          destruct (nf (subst1 Vd v r u)) as [x|] eqn:Hn; try discriminate.
          injection Hl as <-. cbn [delta_embed] in Hb. injection Hb as <-.
          cbn [Spec.dlt_model.dm_interp].
          rewrite (proj1 (IHu s0 Hu) x Hn). reflexivity.
      - intros k u IHu s Hs.
        apply ksort_fk_inv in Hs. destruct Hs as [s0 [_ Hu]].
        split.
        + intros m Hm. cbn [subst1 talg_nf] in Hm.
          destruct (nf (subst1 Vd v r u)) as [x|] eqn:Hn; try discriminate.
          cbn [Spec.dlt_model.dm_interp].
          rewrite (proj1 (IHu s0 Hu) x Hn). rewrite Hm. reflexivity.
        + intros l b Hl _. cbn [subst1 trans_x] in Hl. discriminate.
      - intros g s Hs. split.
        + intros m Hm. cbn [subst1 talg_nf] in Hm.
          cbn [Spec.dlt_model.dm_interp]. rewrite Hm. reflexivity.
        + intros l b Hl _. cbn [subst1 trans_x] in Hl. discriminate.
      - intros k s Hs. destruct k.
      - intros o ty s Hs. split.
        + intros m Hm. cbn [subst1 talg_nf] in Hm. discriminate.
        + intros l b Hl Hb. cbn [subst1 trans_x] in Hl. injection Hl as <-.
          cbn in Hb. injection Hb as <-. reflexivity.
    Qed.

    Definition QO (u : tm2) : Prop := forall s, ksort syms c u = Some s ->
      forall a, I E u = Some (inr a) ->
        forall p, In p (term_objs a) -> In p (term_objs u).

    Lemma list_objs : forall args ss,
      Forall QO args ->
      Forall2 (fun a x => ksort syms c a = Some x) args ss ->
      forall rs, dmis E args = Some rs ->
      forall p, In p (flat_map term_objs rs) -> In p (flat_map term_objs args).
    Proof.
      intros args ss HQ. revert ss.
      induction HQ as [|a args Ha Hargs IH]; intros ss H2 rs Hd p Hp.
      - cbn in Hd. injection Hd as <-. destruct Hp.
      - inversion H2 as [|a0 x0 l0 ss0 H3 H4]; subst. cbn [dmis] in Hd.
        destruct (I E a) as [[x|x]|] eqn:Ea; try discriminate.
        destruct (dmis E args) as [r0|] eqn:Eargs; try discriminate.
        injection Hd as <-. cbn [flat_map] in Hp |- *.
        apply in_app_or in Hp. apply in_or_app. destruct Hp as [Hp|Hp].
        + left. exact (Ha _ H3 x Ea p Hp).
        + right. exact (IH _ H4 r0 eq_refl p Hp).
    Qed.

    Lemma objs_bridge : forall u, QO u.
    Proof.
      refine (term_induction_proof V Ty Sym Fk2 Att2 unit Empty_set Obj QO _ _ _ _ _ _ _).
      - intros y s Hs a Ha. cbn [kb_sort] in Hs.
        pose proof (Hc _ _ Hs) as ->.
        cbn [Spec.dlt_model.dm_interp] in Ha. rewrite HE in Ha. discriminate.
      - intros f args IH s Hs.
        apply ksort_sym_inv in Hs. destruct Hs as [ss [_ Hargs]].
        intros a Ha p Hp. rewrite I_sym in Ha.
        destruct (dmis E args) as [rs|] eqn:Hd; try discriminate.
        injection Ha as <-. cbn [term_objs] in Hp |- *.
        exact (list_objs args ss IH Hargs rs Hd p Hp).
      - intros a u IHu s Hs b Hb p Hp. cbn [Spec.dlt_model.dm_interp] in Hb.
        destruct (I E u) as [[x|x]|]; try discriminate.
        injection Hb as <-. destruct Hp.
      - intros k u IHu s Hs b Hb. cbn [Spec.dlt_model.dm_interp] in Hb.
        destruct (I E u) as [[x|x]|]; try discriminate.
        destruct (FKm k x) in Hb; discriminate.
      - intros g s Hs b Hb. cbn [Spec.dlt_model.dm_interp] in Hb.
        destruct (GEm g) in Hb; discriminate.
      - intros k s Hs. destruct k.
      - intros o ty s Hs b Hb p Hp. cbn [Spec.dlt_model.dm_interp] in Hb.
        injection Hb as <-. exact Hp.
    Qed.
  End Fix.
End Bridge.
