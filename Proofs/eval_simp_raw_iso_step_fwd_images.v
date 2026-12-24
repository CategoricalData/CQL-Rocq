(* Step fwd_images of piece eval-simp-raw-iso (interface:
   Proofs/eval_simp_raw_iso_steps.v).
   F = esr_fwd sends reprT t to reprT (ts_simpl D t) (img_repr, for t
   whose reprT names only declared nulls).  Each equation of eval_inst_eqs o1
   is a foreign-key equation (identical in o2: fks_related and
   fk_targets_inl), an attribute equation (its right side is the reprT of
   the raw value, o2's is the reprT of the simplified value: att_rel) or a
   type-algebra equation (talg_simp_eqs_end). *)
From Stdlib Require Import List ZArith Bool.
Import ListNotations.
From CqlCoq Require Import Spec.eval_simp_raw_iso Proofs.eval_simp_raw_iso_steps
  Proofs.eval_simp_raw_iso_step_fks_related Proofs.eval_simp_raw_iso_step_fk_targets_inl
  Proofs.eval_simp_raw_iso_step_bwd_apply_id
  Proofs.eval_simp_raw_iso_talg Proofs.eval_simp_raw_iso_nv Proofs.base_talg_simplify.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_transform
  Spec.base_transform_check Spec.base_talg Spec.base_talg_simplify Spec.base_instance
  Spec.rel_query Spec.base_saturate Spec.eval_inst Spec.eval_inst_simp Spec.eval_trans Spec.base_decide
  Proofs.base_term.
Set Warnings "-register-all".

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---- generic list facts ---- *)

Lemma esm_in {V Ty Sym Att1 Sk Obj A B : Type}
    (f : A -> B + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) (l : list A) (xs : list B) :
  Spec.eval_trans.eval_sum_map f l = inl xs ->
  forall x, In x xs -> exists a, In a l /\ f a = inl x.
Proof.
  revert xs. induction l as [|a l IH]; intros xs H x Hx; cbn [Spec.eval_trans.eval_sum_map] in H.
  - injection H as <-. destruct Hx.
  - destruct (f a) as [y|b] eqn:Ea; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map f l) as [ys|b] eqn:El; [|discriminate].
    injection H as <-. destruct Hx as [<-|Hx].
    + exists a. split; [left; reflexivity | exact Ea].
    + destruct (IH ys eq_refl x Hx) as (a' & Ha' & E). exists a'. split; [right; exact Ha' | exact E].
Qed.

Lemma esm_mem {V Ty Sym Att1 Sk Obj A B : Type}
    (f : A -> B + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) (l : list A) (xs : list B) :
  Spec.eval_trans.eval_sum_map f l = inl xs ->
  forall a y, In a l -> f a = inl y -> In y xs.
Proof.
  revert xs. induction l as [|a0 l IH]; intros xs H a y Ha Hy; cbn [Spec.eval_trans.eval_sum_map] in H.
  - destruct Ha.
  - destruct (f a0) as [y0|b] eqn:Ea; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map f l) as [ys|b] eqn:El; [|discriminate].
    injection H as <-. destruct Ha as [<-|Ha].
    + rewrite Hy in Ea. injection Ea as <-. left. reflexivity.
    + right. exact (IH ys eq_refl a y Ha Hy).
Qed.

Lemma esm_ex {V Ty Sym Att1 Sk Obj A B : Type}
    (f : A -> B + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) (l : list A) (xs : list B) :
  Spec.eval_trans.eval_sum_map f l = inl xs ->
  forall a, In a l -> exists x, f a = inl x.
Proof.
  revert xs. induction l as [|a l IH]; intros xs H a0 Ha; [destruct Ha|].
  cbn [Spec.eval_trans.eval_sum_map] in H.
  destruct (f a) as [x|b] eqn:E1; [|discriminate].
  destruct (Spec.eval_trans.eval_sum_map f l) as [xs'|b] eqn:E2; [|discriminate].
  destruct Ha as [<-|Ha].
  - exists x. exact E1.
  - exact (IH xs' eq_refl a0 Ha).
Qed.

Lemma in_forall2_l {X Y : Type} (P : X -> Y -> Prop) l1 l2 :
  Forall2 P l1 l2 -> forall x, In x l1 -> exists y, In y l2 /\ P x y.
Proof.
  intro H. induction H as [|a b l1 l2 Hab Hl IH]; intros x Hx.
  - destruct Hx.
  - destruct Hx as [<-|Hx].
    + exists b. split; [left; reflexivity | exact Hab].
    + destruct (IH x Hx) as (y & Hy & Hxy). exists y. split; [right; exact Hy | exact Hxy].
Qed.

Lemma combine_rel {X1 X2 Y1 Y2 : Type} (RX : X1 -> X2 -> Prop) (RY : Y1 -> Y2 -> Prop)
    (l1 : list X1) (l2 : list X2) :
  Forall2 RX l1 l2 ->
  forall (m1 : list Y1) (m2 : list Y2), Forall2 RY m1 m2 ->
  forall p, In p (combine l1 m1) ->
    exists q, In q (combine l2 m2) /\ RX (fst p) (fst q) /\ RY (snd p) (snd q).
Proof.
  intro H. induction H as [|a b l1 l2 Hab Hl IH]; intros m1 m2 Hm p Hp.
  - cbn in Hp. destruct Hp.
  - inversion Hm as [|c d m1' m2' Hcd Hm' E1 E2]; subst.
    + cbn in Hp. destruct Hp.
    + cbn [combine] in Hp. destruct Hp as [<-|Hp].
      * exists (b, d). split; [left; reflexivity|]. cbn. split; assumption.
      * destruct (IH _ _ Hm' p Hp) as (q & Hq & H1 & H2).
        exists q. split; [right; exact Hq | split; assumption].
Qed.

Section Fw.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation row := (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att1).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation rtm := (Spec.base_term.term V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation qtm := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ieq := (Spec.base_instance.inst_eq V Ty Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation row_dec :=
    (Spec.eval_trans.et_row_eq_dec V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation ygen_dec := (Spec.base_talg.talg_gen_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Abbreviation tfa := (Spec.base_transform.tf_apply row_dec ygen_dec).
  Local Abbreviation keep :=
    (Spec.eval_trans.eval_keep V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation names_ok :=
    (esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation has_gen :=
    (esr_has_gen V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation sk_image := (@esr_sk_image V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att1_eq_dec Sk_eq_dec).
  Local Abbreviation sk_images := (@esr_sk_images V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att1_eq_dec Sk_eq_dec).
  Local Abbreviation simpl_ := (Spec.base_talg_simplify.ts_simpl Att1_eq_dec Sk_eq_dec).
  Local Abbreviation reprT := (Spec.eval_trans.eval_reprT).

  Lemma eval_keep_in (l r : rtm) (e : ieq) :
    In e (keep l r) -> e = Spec.base_instance.Build_inst_eq l r.
  Proof.
    unfold Spec.eval_trans.eval_keep.
    destruct (Spec.base_term.term_eqb _ _ _ _ _ _ _ _ l r); cbn.
    - intros [].
    - intros [<-|[]]. reflexivity.
  Qed.

  Lemma eval_keep_nil (l r : rtm) :
    keep l r = [] -> l = r.
  Proof.
    unfold Spec.eval_trans.eval_keep.
    destruct (Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
       row_dec ygen_dec Obj_eq_dec l r) eqn:E; cbn; [|discriminate].
    intros _.
    exact (proj1 (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk2 Att2 row ygen Obj
       V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec l r) E).
  Qed.

  (* the images of the nulls *)
  Lemma sk_images_lookup (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj) y :
    forall (l : list (ygen * Ty)) (ss : list (ygen * rtm)),
    sk_images R l = inl ss ->
    existsb (fun p : ygen * Ty => if ygen_dec y (fst p) then true else false) l = true ->
    exists u, Spec.base_term_type.assoc_lookup ygen_dec y ss = Some u /\
              sk_image R y = inl u.
  Proof.
    induction l as [|[y0 ty0] l IH]; intros ss H Hex.
    - discriminate Hex.
    - cbn [esr_sk_images] in H.
      destruct (sk_image R y0)
        as [u0|e] eqn:E0; [|discriminate].
      destruct (sk_images R l)
        as [ss'|e] eqn:E1; [|discriminate].
      injection H as <-.
      cbn [existsb fst] in Hex.
      destruct (ygen_dec y y0) as [->|Hne].
      + exists u0. split; [|exact E0].
        cbn [Spec.base_term_type.assoc_lookup].
        destruct (ygen_dec y0 y0) as [_|n]; [reflexivity | contradiction].
      + cbn [orb] in Hex.
        destruct (IH ss' eq_refl Hex) as (u & Hl & Hi).
        exists u. split; [|exact Hi].
        cbn [Spec.base_term_type.assoc_lookup].
        destruct (ygen_dec y y0) as [E|_]; [contradiction | exact Hl].
  Qed.

  Lemma ts_value_simpl (R : Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj) y v :
    Spec.base_talg_simplify.ts_value Att1_eq_dec Sk_eq_dec R y = Some v ->
    simpl_ (Spec.base_talg_simplify.ts_defs R) (Spec.base_term.t_sk y) = v.
  Proof.
    unfold Spec.base_talg_simplify.ts_value.
    destruct (Spec.base_talg_simplify.ts_lookup Att1_eq_dec Sk_eq_dec
                (Spec.base_talg_simplify.ts_defs R) y) as [t|] eqn:E.
    - intro H. injection H as <-. cbn [Spec.base_talg_simplify.ts_simpl]. rewrite E. reflexivity.
    - destruct (Spec.base_talg_simplify.ts_mem Att1_eq_dec Sk_eq_dec y
                  (Spec.base_talg.talg_sks (Spec.base_talg_simplify.ts_talg R))); [|discriminate].
      intro H. injection H as <-. cbn [Spec.base_talg_simplify.ts_simpl]. rewrite E. reflexivity.
  Qed.


  Local Abbreviation pres :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 row ygen Obj).
  Local Abbreviation tf :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 row ygen row ygen Obj).
  Local Abbreviation simp := (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation rgo_ := (@rgo V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation fwd := (@esr_fwd V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att1_eq_dec Sk_eq_dec).

  Lemma fwd_gen (R : simp) (P1 P2 : pres) (F : tf) :
    fwd R P1 P2 = inl F ->
    forall r, has_gen P1 r = true -> tfa F (Spec.base_term.t_gen r) = inl (Spec.base_term.t_gen r).
  Proof.
    intros HF r H. unfold esr_fwd in HF.
    destruct (sk_images R (Spec.base_instance.inst_sks P1)) as [ss|e] eqn:Hss; [|discriminate].
    injection HF as <-. unfold esr_has_gen in H.
    cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_gen_img.
    cbn [Spec.base_transform.tf_gens].
    rewrite (ebai_lookup row_dec (fun r : row => Spec.base_term.t_gen r)
               (Spec.base_instance.inst_gens P1) r H).
    reflexivity.
  Qed.

  Lemma fwd_sk (R : simp) (P1 P2 : pres) (F : tf) :
    fwd R P1 P2 = inl F ->
    forall y, esr_has_sk Att1_eq_dec Sk_eq_dec P1 y = true ->
      exists u, tfa F (Spec.base_term.t_sk y) = inl u /\ sk_image R y = inl u.
  Proof.
    intros HF y H. unfold esr_fwd in HF.
    destruct (sk_images R (Spec.base_instance.inst_sks P1)) as [ss|e] eqn:Hss; [|discriminate].
    injection HF as <-. unfold esr_has_sk in H.
    destruct (sk_images_lookup R y _ ss Hss H) as (u & Hl & Hi).
    exists u. split; [|exact Hi].
    cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_sk_img.
    cbn [Spec.base_transform.tf_sks].
    exact (match eq_sym Hl in (_ = o) return
             (match o with Some u0 => inl u0 | None => inr (Spec.base_transform.tfm_sk y) end
              = (inl u : rtm + Spec.base_transform.tf_missing row ygen))
           with eq_refl => eq_refl end).
  Qed.

  Lemma sk_image_simpl (R : simp) y (u : rtm) :
    sk_image R y = inl u ->
    (reprT (simpl_ (Spec.base_talg_simplify.ts_defs R) (Spec.base_term.t_sk y)) : rtm + ttm) = inl u.
  Proof.
    unfold esr_sk_image.
    destruct (Spec.base_talg_simplify.ts_value Att1_eq_dec Sk_eq_dec R y) as [v|] eqn:E; [|discriminate].
    destruct (reprT v : rtm + ttm) as [u0|b] eqn:E2; [|discriminate].
    intro H. injection H as <-. rewrite (ts_value_simpl R y v E). exact E2.
  Qed.

  Fixpoint ngo (P : pres) (ts : list rtm) : bool :=
    match ts with
    | [] => true
    | u :: us => names_ok P u && ngo P us
    end.

  Fixpoint tgo (F : tf) (xs : list rtm)
      : list rtm + Spec.base_transform.tf_missing row ygen :=
    match xs with
    | [] => inl []
    | x :: xs' =>
        match tfa F x with
        | inr e => inr e
        | inl y => match tgo F xs' with
                   | inl ys => inl (y :: ys)
                   | inr e => inr e
                   end
        end
    end.

  Lemma tfa_sym (F : tf) f xs :
    tfa F (Spec.base_term.t_sym f xs) =
    match tgo F xs with inl ys => inl (Spec.base_term.t_sym f ys) | inr e => inr e end.
  Proof.
    cbn [Spec.base_transform.tf_apply].
    enough (G : forall zs, (fix go (xs : list rtm) : list rtm + Spec.base_transform.tf_missing row ygen :=
        match xs with
        | [] => inl []
        | x :: xs' => match tfa F x with
                      | inr e => inr e
                      | inl y => match go xs' with inl ys => inl (y :: ys) | inr e => inr e end
                      end
        end) zs = tgo F zs).
    { rewrite <- (G xs). reflexivity. }
    induction zs as [|z zs IHz]; [reflexivity|].
    cbn [tgo]. rewrite <- IHz. reflexivity.
  Qed.

  Lemma names_sym (P : pres) f xs :
    names_ok P (Spec.base_term.t_sym f xs) = ngo P xs.
  Proof.
    induction xs as [|x xs IH]; [reflexivity|].
    cbn [ngo]. rewrite <- IH. reflexivity.
  Qed.

  Lemma go_img (R : simp) (P1 : pres) (F : tf) (args : list ttm) :
    Forall (fun t : ttm => forall (ut u' : rtm), names_ok P1 ut = true ->
              (reprT t : rtm + ttm) = inl ut ->
              (reprT (simpl_ (Spec.base_talg_simplify.ts_defs R) t) : rtm + ttm) = inl u' ->
              tfa F ut = inl u') args ->
    forall a a', rgo_ args = inl a ->
      rgo_ (map (simpl_ (Spec.base_talg_simplify.ts_defs R)) args) = inl a' ->
      ngo P1 a = true -> tgo F a = inl a'.
  Proof.
    induction args as [|x xs IH]; intros HF a a' H1 H2 Hn.
    - cbn [rgo map] in H1, H2. injection H1 as <-. injection H2 as <-. reflexivity.
    - inversion HF as [|? ? Hx HF']; subst.
      cbn [rgo map] in H1, H2.
      destruct (reprT x : rtm + ttm) as [ux|b] eqn:E1; [|discriminate].
      destruct (rgo_ xs) as [axs|b] eqn:E2; [|discriminate].
      injection H1 as <-.
      destruct (reprT (simpl_ (Spec.base_talg_simplify.ts_defs R) x) : rtm + ttm)
        as [ux'|b] eqn:E3; [|discriminate].
      destruct (rgo_ (map (simpl_ (Spec.base_talg_simplify.ts_defs R)) xs)) as [axs'|b] eqn:E4;
        [|discriminate].
      injection H2 as <-.
      cbn [ngo] in Hn. apply andb_prop in Hn as [Hn1 Hn2].
      cbn [tgo]. rewrite (Hx ux ux' Hn1 eq_refl eq_refl).
      rewrite (IH HF' axs axs' eq_refl eq_refl Hn2). reflexivity.
  Qed.

  Lemma img_repr (R : simp) (P1 P2 : pres) (F : tf) :
    fwd R P1 P2 = inl F ->
    forall (t : ttm) (ut u' : rtm), names_ok P1 ut = true ->
      (reprT t : rtm + ttm) = inl ut ->
      (reprT (simpl_ (Spec.base_talg_simplify.ts_defs R) t) : rtm + ttm) = inl u' ->
      tfa F ut = inl u'.
  Proof.
    intro HF.
    induction t as [x|f args IH|y|o ty] using tsp_ttm_ind; intros ut u' Hn H1 H2.
    - discriminate H1.
    - rewrite reprT_sym in H1.
      cbn [Spec.base_talg_simplify.ts_simpl] in H2. rewrite reprT_sym in H2.
      destruct (rgo_ args) as [a|b] eqn:E1; [|discriminate].
      destruct (rgo_ (map (simpl_ (Spec.base_talg_simplify.ts_defs R)) args)) as [a'|b] eqn:E2;
        [|discriminate].
      injection H1 as <-. injection H2 as <-.
      rewrite names_sym in Hn. rewrite tfa_sym.
      rewrite (go_img R P1 F args IH a a' E1 E2 Hn). reflexivity.
    - cbn [reprT Spec.eval_trans.eval_reprT] in H1. injection H1 as <-.
      cbn [esr_names_ok] in Hn.
      destruct (fwd_sk R P1 P2 F HF y Hn) as (u & Hu & Hi).
      rewrite Hu. f_equal.
      pose proof (sk_image_simpl R y u Hi) as E. rewrite E in H2. injection H2 as <-. reflexivity.
    - cbn [reprT Spec.eval_trans.eval_reprT] in H1. injection H1 as <-.
      cbn [Spec.base_talg_simplify.ts_simpl reprT Spec.eval_trans.eval_reprT] in H2.
      injection H2 as <-. reflexivity.
  Qed.

  (* ---- D, E, F: the attribute values of o2 are the simplified ones of o1 ---- *)
  Local Abbreviation run := (Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation tbl := (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att1 Obj).
  Local Abbreviation tsr := (Spec.base_talg_simplify.ts_result V Ty Sym Sk Att1 Obj).
  Local Abbreviation intoY :=
    (Spec.eval_inst.ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation sintoY :=
    (Spec.eval_inst_simp.eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec).

  Lemma of_option_ok {X : Type} (o : option X)
      (w : Spec.eval_inst.eval_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj) (v : X) :
    Spec.eval_inst.ev_of_option o w = Spec.eval_inst.ev_ok v -> o = Some v.
  Proof. destruct o; cbn; [intro H; injection H as ->; reflexivity | discriminate]. Qed.

  Lemma if_some {X : Type} (b : bool) (t v : X) : (if b then Some t else None) = Some v -> t = v.
  Proof. destruct b; [intro H; injection H as ->; reflexivity | discriminate]. Qed.

  Definition igo (T : tbl) (A : ta) : list qtm -> run (list ttm) :=
    fix go (ts : list qtm) : run (list ttm) :=
      match ts with
      | [] => Spec.eval_inst.ev_ok []
      | u :: us => Spec.eval_inst.ev_bind (intoY T A u) (fun u' =>
                     Spec.eval_inst.ev_bind (go us) (fun us' => Spec.eval_inst.ev_ok (u' :: us')))
      end.

  Definition sgo (T : tbl) (R : tsr) : list qtm -> run (list ttm) :=
    fix go (ts : list qtm) : run (list ttm) :=
      match ts with
      | [] => Spec.eval_inst.ev_ok []
      | u :: us => Spec.eval_inst.ev_bind (sintoY T R u) (fun u' =>
                     Spec.eval_inst.ev_bind (go us) (fun us' => Spec.eval_inst.ev_ok (u' :: us')))
      end.

  Lemma igo_cons T A (x : qtm) xs : igo T A (x :: xs) =
    Spec.eval_inst.ev_bind (intoY T A x) (fun u' =>
      Spec.eval_inst.ev_bind (igo T A xs) (fun us' => Spec.eval_inst.ev_ok (u' :: us'))).
  Proof. reflexivity. Qed.

  Lemma sgo_cons T R (x : qtm) xs : sgo T R (x :: xs) =
    Spec.eval_inst.ev_bind (sintoY T R x) (fun u' =>
      Spec.eval_inst.ev_bind (sgo T R xs) (fun us' => Spec.eval_inst.ev_ok (u' :: us'))).
  Proof. reflexivity. Qed.

  Lemma intoY_sym T A f (args : list qtm) :
    intoY T A (Spec.base_term.t_sym f args) =
    Spec.eval_inst.ev_bind (igo T A args) (fun a => Spec.eval_inst.ev_ok (Spec.base_term.t_sym f a)).
  Proof. reflexivity. Qed.

  Lemma sintoY_sym T R f (args : list qtm) :
    sintoY T R (Spec.base_term.t_sym f args) =
    Spec.eval_inst.ev_bind (sgo T R args) (fun a => Spec.eval_inst.ev_ok (Spec.base_term.t_sym f a)).
  Proof. reflexivity. Qed.

  Lemma igo_rel (T : tbl) (A : ta) (R : tsr) (args : list qtm) :
    Forall (fun t : qtm => forall v1 v2,
        intoY T A t = Spec.eval_inst.ev_ok v1 -> sintoY T R t = Spec.eval_inst.ev_ok v2 ->
        v2 = simpl_ (Spec.base_talg_simplify.ts_defs R) v1) args ->
    forall l1 l2, igo T A args = Spec.eval_inst.ev_ok l1 -> sgo T R args = Spec.eval_inst.ev_ok l2 ->
      l2 = map (simpl_ (Spec.base_talg_simplify.ts_defs R)) l1.
  Proof.
    induction args as [|x xs IH]; intros HF l1 l2 H1 H2.
    - cbn [igo sgo] in H1, H2. injection H1 as <-. injection H2 as <-. reflexivity.
    - inversion HF as [|? ? Hx HF']; subst.
      rewrite igo_cons in H1. rewrite sgo_cons in H2.
      destruct (bind_ok_inv' _ _ _ H1) as (u1 & Hu1 & H1a).
      destruct (bind_ok_inv' _ _ _ H2) as (u2 & Hu2 & H2a).
      cbn beta in H1a, H2a.
      destruct (bind_ok_inv' _ _ _ H1a) as (m1 & Hm1 & H1b).
      destruct (bind_ok_inv' _ _ _ H2a) as (m2 & Hm2 & H2b).
      cbn beta in H1b, H2b. injection H1b as <-. injection H2b as <-.
      cbn [map]. f_equal; [exact (Hx u1 u2 Hu1 Hu2) | exact (IH HF' m1 m2 Hm1 Hm2)].
  Qed.

  Lemma intoY_rel (T : tbl) (A : ta) (R : tsr) :
    forall t : qtm, forall v1 v2,
      intoY T A t = Spec.eval_inst.ev_ok v1 ->
      sintoY T R t = Spec.eval_inst.ev_ok v2 ->
      v2 = simpl_ (Spec.base_talg_simplify.ts_defs R) v1.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t : qtm => forall v1 v2,
         intoY T A t = Spec.eval_inst.ev_ok v1 -> sintoY T R t = Spec.eval_inst.ev_ok v2 ->
         v2 = simpl_ (Spec.base_talg_simplify.ts_defs R) v1) _ _ _ _ _ _ _).
    - intros x v1 v2 H1 H2. cbn [Spec.eval_inst.ev_intoY] in H1.
      cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      injection H1 as <-. injection H2 as <-. reflexivity.
    - intros f args IH v1 v2 H1 H2.
      rewrite intoY_sym in H1. rewrite sintoY_sym in H2.
      destruct (bind_ok_inv' _ _ _ H1) as (a1 & Ha1 & Hv1).
      destruct (bind_ok_inv' _ _ _ H2) as (a2 & Ha2 & Hv2).
      cbn beta in Hv1, Hv2. injection Hv1 as <-. injection Hv2 as <-.
      cbn [Spec.base_talg_simplify.ts_simpl]. f_equal.
      exact (igo_rel T A R args IH a1 a2 Ha1 Ha2).
    - intros a arg _ v1 v2 H1 H2.
      cbn [Spec.eval_inst.ev_intoY] in H1. cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      destruct (bind_ok_inv' _ _ _ H1) as (x1 & Hx1 & H1a).
      destruct (bind_ok_inv' _ _ _ H2) as (x2 & Hx2 & H2a).
      rewrite Hx1 in Hx2. injection Hx2 as <-.
      cbn beta in H1a, H2a.
      apply of_option_ok in H1a.
      unfold Spec.eval_inst_simp.eis_att_value in H2a. apply of_option_ok in H2a.
      unfold Spec.base_talg.talg_att_value in H1a. apply if_some in H1a.
      unfold Spec.base_talg_simplify.ts_att_value in H2a.
      rewrite <- H1a. symmetry. exact (ts_value_simpl R _ v2 H2a).
    - intros k arg _ v1 v2 H1 H2. cbn [Spec.eval_inst.ev_intoY] in H1. discriminate H1.
    - intros g v1 v2 H1 H2. cbn [Spec.eval_inst.ev_intoY] in H1. discriminate H1.
    - intros y v1 v2 H1 H2.
      cbn [Spec.eval_inst.ev_intoY] in H1. cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      unfold Spec.eval_inst_simp.eis_sk_value in H2. apply of_option_ok in H2.
      apply of_option_ok in H1.
      unfold Spec.base_talg.talg_sk_value in H1. apply if_some in H1.
      unfold Spec.base_talg_simplify.ts_sk_value in H2.
      rewrite <- H1. symmetry. exact (ts_value_simpl R _ v2 H2).
    - intros o ty v1 v2 H1 H2. cbn [Spec.eval_inst.ev_intoY] in H1.
      cbn [Spec.eval_inst_simp.eis_intoY] in H2.
      injection H1 as <-. injection H2 as <-. reflexivity.
  Qed.

  Lemma att_rel (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (T : tbl) (A : ta) (R : tsr) (a : Att2) (r : row) v1 v2 :
    Spec.eval_inst.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A a r
      = Spec.eval_inst.ev_ok v1 ->
    Spec.eval_inst_simp.eis_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R a r
      = Spec.eval_inst.ev_ok v2 ->
    v2 = simpl_ (Spec.base_talg_simplify.ts_defs R) v1.
  Proof.
    unfold Spec.eval_inst.eval_att, Spec.eval_inst_simp.eis_att. intros H1 H2.
    destruct (bind_ok_inv' _ _ _ H1) as (r1 & Hr1 & H1a).
    destruct (bind_ok_inv' _ _ _ H2) as (r2 & Hr2 & H2a).
    rewrite Hr1 in Hr2. injection Hr2 as <-. cbn beta in H1a, H2a.
    destruct (bind_ok_inv' _ _ _ H1a) as (s1 & Hs1 & H1b).
    destruct (bind_ok_inv' _ _ _ H2a) as (s2 & Hs2 & H2b).
    rewrite Hs1 in Hs2. injection Hs2 as <-. cbn beta in H1b, H2b.
    destruct (bind_ok_inv' _ _ _ H1b) as (l1 & Hl1 & H1c).
    destruct (bind_ok_inv' _ _ _ H2b) as (l2 & Hl2 & H2c).
    rewrite Hl1 in Hl2. injection Hl2 as <-. cbn beta in H1c, H2c.
    exact (intoY_rel T A R _ v1 v2 H1c H2c).
  Qed.


  (* ---- G: the pieces of the main proof ---- *)
  Local Abbreviation eo := (Spec.eval_inst.eval_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation row_eqs :=
    (Spec.eval_trans.eval_row_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation eqs_of :=
    (Spec.eval_trans.eval_inst_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Lemma tfa_fk (F : tf) k (x : rtm) :
    tfa F (Spec.base_term.t_fk k x) =
    match tfa F x with inl a => inl (Spec.base_term.t_fk k a) | inr e => inr e end.
  Proof. reflexivity. Qed.

  Lemma tfa_att (F : tf) k (x : rtm) :
    tfa F (Spec.base_term.t_att k x) =
    match tfa F x with inl a => inl (Spec.base_term.t_att k a) | inr e => inr e end.
  Proof. reflexivity. Qed.

  Lemma closed_names (P : pres) (e : ieq) :
    esr_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec P = true ->
    In e (Spec.base_instance.inst_eqs P) ->
    names_ok P (Spec.base_instance.ieq_lhs e) = true /\
    names_ok P (Spec.base_instance.ieq_rhs e) = true.
  Proof.
    unfold esr_closed. intros H He. rewrite forallb_forall in H.
    apply andb_prop. exact (H e He).
  Qed.

  Lemma keep_in_or_eq (l r : rtm) :
    l = r \/ In (Spec.base_instance.Build_inst_eq l r) (keep l r).
  Proof.
    unfold Spec.eval_trans.eval_keep.
    destruct (Spec.base_term.term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
       row_dec ygen_dec Obj_eq_dec l r) eqn:E; cbn.
    - left.
      exact (proj1 (Proofs.base_term.term_eqb_correct_proof V Ty Sym Fk2 Att2 row ygen Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec row_dec ygen_dec Obj_eq_dec l r) E).
    - right. left. reflexivity.
  Qed.

  Lemma row_eqs_split (pf : row * list (Fk2 * row)) (pa : row * list (Att2 * ttm)) (y : list ieq) :
    row_eqs pf pa = inl y -> forall x, In x y ->
      (exists kr, In kr (snd pf) /\
         In x (keep (Spec.base_term.t_fk (fst kr) (Spec.base_term.t_gen (fst pf)))
                    (Spec.base_term.t_gen (snd kr)))) \/
      (exists av v, In av (snd pa) /\ (reprT (snd av) : rtm + ttm) = inl v /\
         In x (keep (Spec.base_term.t_att (fst av) (Spec.base_term.t_gen (fst pa))) v)).
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. cbn zeta.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [att_eqs|b] eqn:E; [|discriminate].
    intro H. injection H as <-. intros x Hx. apply in_app_iff in Hx as [Hx|Hx].
    - left. apply in_concat in Hx as (l & Hl & Hxl).
      apply in_map_iff in Hl as (kr & <- & Hkr). exists kr. split; assumption.
    - right. apply in_concat in Hx as (l & Hl & Hxl).
      destruct (esm_in _ _ _ E l Hl) as (av & Hav & Hf).
      cbv beta in Hf.
      destruct (reprT (snd av) : rtm + ttm) as [v|b] eqn:Ev; [|discriminate].
      injection Hf as <-. exists av, v. split; [exact Hav | split; assumption].
  Qed.

  Lemma row_eqs_mem_fk (pf : row * list (Fk2 * row)) (pa : row * list (Att2 * ttm)) (y : list ieq) :
    row_eqs pf pa = inl y -> forall kr x, In kr (snd pf) ->
      In x (keep (Spec.base_term.t_fk (fst kr) (Spec.base_term.t_gen (fst pf)))
                 (Spec.base_term.t_gen (snd kr))) -> In x y.
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. cbn zeta.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [att_eqs|b] eqn:E; [|discriminate].
    intro H. injection H as <-. intros kr x Hkr Hx. apply in_app_iff. left.
    apply in_concat. eexists. split; [|exact Hx].
    apply in_map_iff. exists kr. split; [reflexivity | exact Hkr].
  Qed.

  Lemma row_eqs_mem_att (pf : row * list (Fk2 * row)) (pa : row * list (Att2 * ttm)) (y : list ieq) :
    row_eqs pf pa = inl y -> forall av v x, In av (snd pa) -> (reprT (snd av) : rtm + ttm) = inl v ->
      In x (keep (Spec.base_term.t_att (fst av) (Spec.base_term.t_gen (fst pa))) v) -> In x y.
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. cbn zeta.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [att_eqs|b] eqn:E; [|discriminate].
    intro H. injection H as <-. intros av v x Hav Hv Hx. apply in_app_iff. right.
    apply in_concat. exists (keep (Spec.base_term.t_att (fst av) (Spec.base_term.t_gen (fst pa))) v).
    split; [|exact Hx].
    refine (esm_mem _ _ _ E av _ Hav _).
    cbv beta. rewrite Hv. reflexivity.
  Qed.

  Lemma row_eqs_att_ex (pf : row * list (Fk2 * row)) (pa : row * list (Att2 * ttm)) (y : list ieq) :
    row_eqs pf pa = inl y -> forall av, In av (snd pa) -> exists v, (reprT (snd av) : rtm + ttm) = inl v.
  Proof.
    unfold Spec.eval_trans.eval_row_eqs. cbn zeta.
    destruct (Spec.eval_trans.eval_sum_map _ (snd pa)) as [att_eqs|b] eqn:E; [|discriminate].
    intros _ av Hav.
    destruct (esm_ex _ _ _ E av Hav) as (z & Hz). cbv beta in Hz.
    destruct (reprT (snd av) : rtm + ttm) as [v|b] eqn:Ev; [|discriminate].
    exists v. reflexivity.
  Qed.

  Lemma eqs_split (o : eo) (e : list ieq) :
    eqs_of o = inl e -> forall x, In x e ->
      (exists p y, In p (combine (Spec.eval_inst.evo_fks o) (Spec.eval_inst.evo_atts o)) /\
          row_eqs (fst p) (snd p) = inl y /\ In x y) \/
      (exists ab a' b', In ab (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o)) /\
          (reprT (fst ab) : rtm + ttm) = inl a' /\ (reprT (snd ab) : rtm + ttm) = inl b' /\
          In x (keep a' b')).
  Proof.
    unfold Spec.eval_trans.eval_inst_eqs.
    destruct (Spec.eval_trans.eval_sum_map _ _) as [g2|b] eqn:E2; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (Spec.base_talg.talg_eqs _)) as [g3|b] eqn:E3;
      [|discriminate].
    intro H. injection H as <-. intros x Hx. apply in_app_iff in Hx as [Hx|Hx].
    - left. apply in_concat in Hx as (l & Hl & Hxl).
      destruct (esm_in _ _ _ E2 l Hl) as (p & Hp & Hf). cbv beta in Hf.
      exists p, l. split; [exact Hp | split; [exact Hf | exact Hxl]].
    - right. apply in_concat in Hx as (l & Hl & Hxl).
      destruct (esm_in _ _ _ E3 l Hl) as (ab & Hab & Hf). cbv beta in Hf.
      destruct (reprT (fst ab) : rtm + ttm) as [a'|b] eqn:Ea; [|discriminate].
      destruct (reprT (snd ab) : rtm + ttm) as [b'|b] eqn:Eb; [|discriminate].
      injection Hf as <-. exists ab, a', b'. repeat split; assumption.
  Qed.

  Lemma eqs_mem (o : eo) (e : list ieq) :
    eqs_of o = inl e ->
    (forall p, In p (combine (Spec.eval_inst.evo_fks o) (Spec.eval_inst.evo_atts o)) ->
        exists y, row_eqs (fst p) (snd p) = inl y /\ forall x, In x y -> In x e) /\
    (forall ab, In ab (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o)) ->
        exists a' b', (reprT (fst ab) : rtm + ttm) = inl a' /\ (reprT (snd ab) : rtm + ttm) = inl b' /\
          forall x, In x (keep a' b') -> In x e).
  Proof.
    unfold Spec.eval_trans.eval_inst_eqs.
    destruct (Spec.eval_trans.eval_sum_map _ _) as [g2|b] eqn:E2; [|discriminate].
    destruct (Spec.eval_trans.eval_sum_map _ (Spec.base_talg.talg_eqs _)) as [g3|b] eqn:E3;
      [|discriminate].
    intro H. injection H as <-. split.
    - intros p Hp. destruct (esm_ex _ _ _ E2 p Hp) as (y & Hy). cbv beta in Hy.
      exists y. split; [exact Hy|]. intros x Hx. apply in_app_iff. left.
      apply in_concat. exists y. split; [|exact Hx]. exact (esm_mem _ _ _ E2 p y Hp Hy).
    - intros ab Hab. destruct (esm_ex _ _ _ E3 ab Hab) as (z & Hz). cbv beta in Hz.
      destruct (reprT (fst ab) : rtm + ttm) as [a'|b] eqn:Ea; [|discriminate].
      destruct (reprT (snd ab) : rtm + ttm) as [b'|b] eqn:Eb; [|discriminate].
      exists a', b'. split; [reflexivity | split; [reflexivity|]].
      intros x Hx. apply in_app_iff. right. apply in_concat.
      exists (keep a' b'). split; [|exact Hx].
      refine (esm_mem _ _ _ E3 ab _ Hab _).
      cbv beta. rewrite Ea, Eb. reflexivity.
  Qed.

  Lemma amap_rel (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (T : tbl) (A : ta) (R : tsr) (r : row) (als : list Att2) :
    forall l1 l2,
    Spec.eval_inst.ev_map
      (fun a => Spec.eval_inst.ev_bind
                  (Spec.eval_inst.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                     V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A a r)
                  (fun v => Spec.eval_inst.ev_ok (a, v))) als = Spec.eval_inst.ev_ok l1 ->
    Spec.eval_inst.ev_map
      (fun a => Spec.eval_inst.ev_bind
                  (Spec.eval_inst_simp.eis_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                     V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R a r)
                  (fun v => Spec.eval_inst.ev_ok (a, v))) als = Spec.eval_inst.ev_ok l2 ->
    Forall2 (fun av1 av2 => fst av1 = fst av2 /\
               snd av2 = simpl_ (Spec.base_talg_simplify.ts_defs R) (snd av1)) l1 l2.
  Proof.
    induction als as [|a als IH]; intros l1 l2 H1 H2.
    - cbn [Spec.eval_inst.ev_map] in H1, H2.
      injection H1 as <-. injection H2 as <-. constructor.
    - destruct (map_cons_inv H1) as (p1 & l1' & -> & E1 & R1).
      destruct (map_cons_inv H2) as (p2 & l2' & -> & E2 & R2).
      apply bind_ok_inv' in E1 as (y1 & Hy1 & E1).
      apply bind_ok_inv' in E2 as (y2 & Hy2 & E2).
      cbn beta in E1, E2.
      injection E1 as <-. injection E2 as <-.
      constructor.
      + cbn. split; [reflexivity | exact (att_rel Q T A R a r y1 y2 Hy1 Hy2)].
      + exact (IH _ _ R1 R2).
  Qed.

  Lemma atts_rows_rel (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (T : tbl) (A : ta) (R : tsr) (rs : list row) :
    forall a1 a2,
    Spec.eval_inst.ev_map
      (fun r => Spec.eval_inst.ev_map
                  (fun a => Spec.eval_inst.ev_bind
                              (Spec.eval_inst.eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                                 V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A a r)
                              (fun v => Spec.eval_inst.ev_ok (a, v)))
                  (Spec.eval_inst.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec
                     Q (Spec.eval_inst.er_en r))) rs = Spec.eval_inst.ev_ok a1 ->
    Spec.eval_inst.ev_map
      (fun r => Spec.eval_inst.ev_map
                  (fun a => Spec.eval_inst.ev_bind
                              (Spec.eval_inst_simp.eis_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                                 V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R a r)
                              (fun v => Spec.eval_inst.ev_ok (a, v)))
                  (Spec.eval_inst.ev_atts_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec
                     Q (Spec.eval_inst.er_en r))) rs = Spec.eval_inst.ev_ok a2 ->
    Forall2 (fun p1 p2 => fst p1 = fst p2 /\
               Forall2 (fun av1 av2 => fst av1 = fst av2 /\
                  snd av2 = simpl_ (Spec.base_talg_simplify.ts_defs R) (snd av1)) (snd p1) (snd p2))
            (combine rs a1) (combine rs a2).
  Proof.
    induction rs as [|r rs IH]; intros a1 a2 H1 H2.
    - cbn [Spec.eval_inst.ev_map] in H1, H2.
      injection H1 as <-. injection H2 as <-. cbn [combine]. constructor.
    - destruct (map_cons_inv H1) as (l1 & a1' & -> & E1 & R1).
      destruct (map_cons_inv H2) as (l2 & a2' & -> & E2 & R2).
      cbn [combine]. constructor.
      + split; [reflexivity |].
        exact (amap_rel Q T A R r _ _ _ E1 E2).
      + exact (IH _ _ R1 R2).
  Qed.


  Lemma runs_rel (Q : Spec.rel_query.query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj)
      (T : tbl) (A : ta) (q : Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (R : tsr) (o1 o2 : eo) :
    Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q = Spec.eval_inst.ev_ok o1 ->
    Spec.eval_inst_simp.eval_inst_simp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
      Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R q = Spec.eval_inst.ev_ok o2 ->
    Forall2 (fun p1 p2 => fst p1 = fst p2 /\
               Forall2 (fun av1 av2 => fst av1 = fst av2 /\
                  snd av2 = simpl_ (Spec.base_talg_simplify.ts_defs R) (snd av1)) (snd p1) (snd p2))
            (Spec.eval_inst.evo_atts o1) (Spec.eval_inst.evo_atts o2) /\
    Spec.eval_inst.evo_talg o1 = A /\
    Spec.eval_inst.evo_talg o2 = Spec.base_talg_simplify.ts_talg R.
  Proof.
    intros H1 H2.
    unfold Spec.eval_inst.eval_inst in H1.
    unfold Spec.eval_inst_simp.eval_inst_simp in H2.
    apply bind_ok_inv' in H1 as (ens1 & E1 & H1).
    apply bind_ok_inv' in H2 as (ens2 & E2 & H2).
    rewrite E2 in E1. injection E1 as <-.
    cbn beta zeta in H1, H2.
    apply bind_ok_inv' in H1 as (fks1 & Hf1 & H1).
    apply bind_ok_inv' in H2 as (fks2 & Hf2 & H2).
    cbn beta in H1, H2.
    apply bind_ok_inv' in H1 as (atts1 & Ha1 & H1).
    apply bind_ok_inv' in H2 as (atts2 & Ha2 & H2).
    cbn beta in H1, H2.
    injection H1 as <-. injection H2 as <-.
    cbn [Spec.eval_inst.evo_atts Spec.eval_inst.evo_talg].
    split; [|split; reflexivity].
    exact (atts_rows_rel Q T A R _ _ _ Ha1 Ha2).
  Qed.

  Lemma fwd_core (R : tsr) (P1 P2 : pres) (F : tf) (o1 o2 : eo) (e1 e2 : list ieq) :
    Spec.base_instance.inst_eqs P1 = e1 ->
    Spec.base_instance.inst_eqs P2 = e2 ->
    eqs_of o1 = inl e1 ->
    eqs_of o2 = inl e2 ->
    (forall e, In e e1 -> names_ok P1 (Spec.base_instance.ieq_lhs e) = true /\
                          names_ok P1 (Spec.base_instance.ieq_rhs e) = true) ->
    fwd R P1 P2 = inl F ->
    Forall2 (fun p1 p2 => fst p1 = fst p2 /\
        Forall2 (fun kr1 kr2 => fst kr1 = fst kr2 /\
            (esr_row_inl (snd kr1) -> snd kr1 = snd kr2)) (snd p1) (snd p2))
      (Spec.eval_inst.evo_fks o1) (Spec.eval_inst.evo_fks o2) ->
    (forall r kys k y, In (r, kys) (Spec.eval_inst.evo_fks o1) -> In (k, y) kys -> esr_row_inl y) ->
    Forall2 (fun p1 p2 => fst p1 = fst p2 /\
               Forall2 (fun av1 av2 => fst av1 = fst av2 /\
                  snd av2 = simpl_ (Spec.base_talg_simplify.ts_defs R) (snd av1)) (snd p1) (snd p2))
            (Spec.eval_inst.evo_atts o1) (Spec.eval_inst.evo_atts o2) ->
    (forall t u, (reprT t : rtm + ttm) = inl u ->
       exists u', (reprT (simpl_ (Spec.base_talg_simplify.ts_defs R) t) : rtm + ttm) = inl u') ->
    (forall a b, In (a, b) (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o1)) ->
       simpl_ (Spec.base_talg_simplify.ts_defs R) a = simpl_ (Spec.base_talg_simplify.ts_defs R) b \/
       In (simpl_ (Spec.base_talg_simplify.ts_defs R) a, simpl_ (Spec.base_talg_simplify.ts_defs R) b)
          (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o2))) ->
    forall e, In e e1 ->
      exists l r, tfa F (Spec.base_instance.ieq_lhs e) = inl l /\
                  tfa F (Spec.base_instance.ieq_rhs e) = inl r /\
        (In (Spec.base_instance.Build_inst_eq l r) e2 \/
         In (Spec.base_instance.Build_inst_eq r l) e2 \/ l = r).
  Proof.
    intros HP1 HP2 H1 H2 Hcl HF Hfks Hfkt Hatts HN HT e He.
    destruct (eqs_split o1 e1 H1 e He) as
      [(p & y & Hp & Hy & Hxy) | (ab & a' & b' & Hab & Ha & Hb & Hx)].
    - destruct p as [pf pa]. cbn [fst snd] in Hy.
      destruct (combine_rel _ _ _ _ Hfks _ _ Hatts _ Hp) as (q & Hq & [Hfq Hkrs] & [Haq Havs]).
      destruct q as [qf qa]. cbn [fst snd] in Hfq, Hkrs, Haq, Havs.
      destruct (eqs_mem o2 e2 H2) as [M2 _]. destruct (M2 _ Hq) as (y2 & Hy2 & Hy2e).
      cbn [fst snd] in Hy2.
      destruct (eqs_mem o1 e1 H1) as [M1 _]. destruct (M1 _ Hp) as (y' & Hy' & Hy'e).
      cbn [fst snd] in Hy'. rewrite Hy in Hy'. injection Hy' as E. subst y'.
      destruct (row_eqs_split pf pa y Hy e Hxy) as [(kr & Hkr & Hxk) | (av & v & Hav & Hv & Hxk)].
      + pose proof (Hy'e e Hxy) as Hx1.
        pose proof (eval_keep_in _ _ _ Hxk) as Hxe. subst e.
        destruct (Hcl _ Hx1) as [Nl Nr]. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Nl, Nr.
        cbn [esr_names_ok] in Nl, Nr.
        destruct pf as [r kys]. destruct kr as [k yy]. cbn [fst snd] in *.
        exists (Spec.base_term.t_fk k (Spec.base_term.t_gen r)), (Spec.base_term.t_gen yy).
        refine (conj _ (conj _ _)); cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
        * rewrite tfa_fk, (fwd_gen R P1 P2 F HF _ Nl). reflexivity.
        * exact (fwd_gen R P1 P2 F HF _ Nr).
        * left.
          destruct (in_forall2_l _ _ _ Hkrs (k, yy) Hkr) as (kr2 & Hkr2 & Hk1 & Hk2).
          destruct kr2 as [k2 y2']. cbn [fst snd] in Hk1, Hk2. subst k2.
          assert (Hinl : esr_row_inl yy)
            by exact (Hfkt r kys k yy (in_combine_l _ _ _ _ Hp) Hkr).
          pose proof (Hk2 Hinl) as Hyy. cbn [fst snd] in Hyy. subst y2'.
          destruct qf as [r2 kys2]. cbn [fst snd] in Hfq. subst r2.
          apply Hy2e.
          exact (row_eqs_mem_fk _ _ _ Hy2 (k, yy) _ Hkr2 Hxk).
      + pose proof (Hy'e e Hxy) as Hx1.
        pose proof (eval_keep_in _ _ _ Hxk) as Hxe. subst e.
        destruct (Hcl _ Hx1) as [Nl Nr]. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Nl, Nr.
        cbn [esr_names_ok] in Nl.
        destruct pa as [rp avs]. destruct av as [a t1]. cbn [fst snd] in *.
        destruct (in_forall2_l _ _ _ Havs (a, t1) Hav) as (av2 & Hav2 & Ha2 & Hs2).
        destruct av2 as [a2 t2]. cbn [fst snd] in Ha2, Hs2. subst a2.
        destruct (row_eqs_att_ex _ _ _ Hy2 _ Hav2) as (v2 & Hv2). cbn [fst snd] in Hv2.
        rewrite Hs2 in Hv2.
        exists (Spec.base_term.t_att a (Spec.base_term.t_gen rp)), v2.
        refine (conj _ (conj _ _)); cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
        * rewrite tfa_att, (fwd_gen R P1 P2 F HF _ Nl). reflexivity.
        * exact (img_repr R P1 P2 F HF t1 v v2 Nr Hv Hv2).
        * destruct (keep_in_or_eq (Spec.base_term.t_att a (Spec.base_term.t_gen rp)) v2) as [E|Hk].
          -- right; right. exact E.
          -- left. apply Hy2e. destruct qa as [r2' avs2]. cbn [fst snd] in Haq, Hy2, Hav2. subst r2'.
             rewrite <- Hs2 in Hv2.
             exact (row_eqs_mem_att _ _ _ Hy2 (a, t2) v2 _ Hav2 Hv2 Hk).
    - destruct ab as [a b]. cbn [fst snd] in Ha, Hb.
      pose proof (eval_keep_in _ _ _ Hx) as Hxe. subst e.
      pose proof (Hcl _ He) as [Nl Nr]. cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs] in Nl, Nr.
      destruct (HN _ _ Ha) as (a1 & Ha1).
      destruct (HN _ _ Hb) as (b1 & Hb1).
      exists a1, b1.
      refine (conj _ (conj _ _)); cbn [Spec.base_instance.ieq_lhs Spec.base_instance.ieq_rhs].
      + exact (img_repr R P1 P2 F HF a a' a1 Nl Ha Ha1).
      + exact (img_repr R P1 P2 F HF b b' b1 Nr Hb Hb1).
      + destruct (HT a b Hab) as [Heq|Hin].
        * right; right. rewrite Heq in Ha1. rewrite Ha1 in Hb1. injection Hb1 as E. exact E.
        * destruct (eqs_mem o2 e2 H2) as [_ M2].
          destruct (M2 _ Hin) as (a'' & b'' & Ha'' & Hb'' & Hk). cbn [fst snd] in Ha'', Hb''.
          rewrite Ha1 in Ha''. injection Ha'' as <-. rewrite Hb1 in Hb''. injection Hb'' as <-.
          destruct (keep_in_or_eq a1 b1) as [E|Hk'].
          -- right; right. exact E.
          -- left. rewrite <- HP2. rewrite HP2. exact (Hk _ Hk').
  Qed.

End Fw.

Lemma step_fwd_images_proof : step_fwd_images.
Proof.
  unfold step_fwd_images.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2 F.
  cbn zeta.
  intros H_simp H_raw H_srun H_eqs1 H_eqs2 H_closed H_fwd e He.
  pose proof (step_fks_related_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2) as Hfks.
  cbv zeta in Hfks. specialize (Hfks H_raw H_srun).
  pose proof (step_fk_targets_inl_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    Q T A q reduction R o1 o2 e1 e2) as Hfkt.
  cbv zeta in Hfkt. specialize (Hfkt H_raw H_eqs1 H_closed).
  destruct (runs_rel V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Q T A q R o1 o2 H_raw H_srun) as (Hatts & Ht1 & Ht2).
  pose proof (eqs_nv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    o1 e1 H_eqs1) as HNE.
  rewrite Ht1 in HNE.
  pose proof (nv_simplify V Ty Sym Sk Att1 Obj Att1_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
    Sym_eq_dec Obj_eq_dec A reduction R HNE H_simp) as HD.
  assert (HN : forall t u,
    (Spec.eval_trans.eval_reprT t : Spec.base_term.term V Ty Sym Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
        (Spec.base_talg.talg_gen Sk Att1) Obj + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) = inl u ->
    exists u', (Spec.eval_trans.eval_reprT
        (Spec.base_talg_simplify.ts_simpl Att1_eq_dec Sk_eq_dec
           (Spec.base_talg_simplify.ts_defs R) t)
        : Spec.base_term.term V Ty Sym Fk2 Att2
        (Spec.eval_inst.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
        (Spec.base_talg.talg_gen Sk Att1) Obj + Spec.base_talg.talg_term V Ty Sym Sk Att1 Obj) = inl u').
  { intros t u Hr.
    pose proof (reprT_inl_nv V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj t u Hr) as Hn.
    exact (nv_reprT_inl V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _
      (nv_simpl V Ty Sym Sk Att1 Obj Att1_eq_dec Sk_eq_dec _ t HD Hn)). }
  assert (HT : forall a b, In (a, b) (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o1)) ->
       Spec.base_talg_simplify.ts_simpl Att1_eq_dec Sk_eq_dec (Spec.base_talg_simplify.ts_defs R) a
       = Spec.base_talg_simplify.ts_simpl Att1_eq_dec Sk_eq_dec (Spec.base_talg_simplify.ts_defs R) b \/
       In (Spec.base_talg_simplify.ts_simpl Att1_eq_dec Sk_eq_dec (Spec.base_talg_simplify.ts_defs R) a,
           Spec.base_talg_simplify.ts_simpl Att1_eq_dec Sk_eq_dec (Spec.base_talg_simplify.ts_defs R) b)
          (Spec.base_talg.talg_eqs (Spec.eval_inst.evo_talg o2))).
  { intros a b Hab. rewrite Ht1 in Hab. rewrite Ht2.
    exact (talg_simp_eqs_end V Ty Sym Sk Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
      Sk_eq_dec Obj_eq_dec A reduction R H_simp a b Hab). }
  assert (Hcl : forall e0, In e0 e1 ->
     esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       (Spec.eval_trans.eval_inst_pres Q o1 e1) (Spec.base_instance.ieq_lhs e0) = true /\
     esr_names_ok V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       (Spec.eval_trans.eval_inst_pres Q o1 e1) (Spec.base_instance.ieq_rhs e0) = true).
  { intros e0 He0. unfold esr_closed in H_closed. rewrite forallb_forall in H_closed.
    apply andb_prop. exact (H_closed e0 He0). }
  pose proof (fwd_core V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    R (Spec.eval_trans.eval_inst_pres Q o1 e1) (Spec.eval_trans.eval_inst_pres Q o2 e2) F o1 o2 e1 e2 eq_refl eq_refl H_eqs1 H_eqs2 Hcl H_fwd Hfks Hfkt Hatts HN HT e He)
    as (l & r & Hl & Hr & Hd).
  exists l, r. split; [split; [exact Hl | exact Hr] | ].
  cbn [Spec.base_instance.inst_eqs Spec.eval_trans.eval_inst_pres]. exact Hd.
Qed.
