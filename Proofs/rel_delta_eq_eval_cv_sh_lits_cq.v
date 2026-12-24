(* rel-delta-eq-eval, sh lits: generic "literals only shrink"
   lemmas for the delta_inst and pi_coquery helpers. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_collage Spec.base_talg
  Spec.base_saturate Spec.base_instance Spec.base_schema Spec.base_mapping.
From CqlCoq Require Spec.delta_inst Spec.pi_coquery Spec.eval_coeval_pres.
From CqlCoq Require Import Proofs.base_term.
From CqlCoq Require Proofs.pi_coquery Spec.pi_repr Spec.base_decide Spec.rel_query Spec.base_term_type Spec.base_typeside Spec.base_sig.

Set Warnings "-register-all".

Ltac case_dl H E :=
  match type of H with
  | context [match ?X with Spec.delta_inst.dl_ok _ => _ | Spec.delta_inst.dl_stop _ => _ end] =>
      let R := fresh "R" in remember X as R eqn:E in H; destruct R
  end.

Ltac eqif Hq :=
  unfold Spec.delta_inst.delta_eq_if in Hq;
  match type of Hq with
  | context [if ?b then _ else _] => destruct b; [destruct Hq | destruct Hq as [<-|[]]]
  end.

Section DL.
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

  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm2 := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation ta := (talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation tables := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ok := (@Spec.delta_inst.dl_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _).
  Local Abbreviation att_y := (Spec.delta_inst.delta_att_y V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec Att2_eq_dec Sk_eq_dec).
  Local Abbreviation reprT := (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation intoY := (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
  Local Abbreviation embed := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  Lemma att_value_sk : forall (A : ta) x a (y : ttm),
    talg_att_value Att2_eq_dec Sk_eq_dec A x a = Some y -> term_objs y = [].
  Proof.
    intros A x a y H. unfold talg_att_value in H.
    destruct (talg_gen_mem _ _ _ _); [|discriminate H].
    injection H as <-. reflexivity.
  Qed.

  Lemma sk_value_sk : forall (A : ta) s (y : ttm),
    talg_sk_value Att2_eq_dec Sk_eq_dec A s = Some y -> term_objs y = [].
  Proof.
    intros A s y H. unfold talg_sk_value in H.
    destruct (talg_gen_mem _ _ _ _); [|discriminate H].
    injection H as <-. reflexivity.
  Qed.

  Lemma att_y_objs : forall (A : ta) (J : tables) x (t : stm2) y,
    att_y A J t x = ok y ->
    forall p, In p (term_objs y) -> In p (term_objs t).
  Proof.
    intros A J x.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall y, att_y A J t x = ok y ->
        forall p, In p (term_objs y) -> In p (term_objs t)) _ _ _ _ _ _ _).
    - intros v y H. cbn in H. discriminate H.
    - intros f args HF y H p Hp.
      cbn [Spec.delta_inst.delta_att_y] in H. unfold Spec.delta_inst.dl_bind at 1 in H.
      case_dl H E; [|discriminate H].
      injection H as <-.
      cbn [term_objs] in Hp |- *.
      revert a Hp E.
      induction HF as [|b l Hb HF' IH]; intros a Hp E.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E. unfold Spec.delta_inst.dl_bind at 1 in E.
        case_dl E E1; [|discriminate E].
        unfold Spec.delta_inst.dl_bind in E.
        case_dl E E2; [|discriminate E].
        injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ (eq_sym E1) p Hp) | exact (Hb _ E1 p Hp)].
        * right. first [exact (IH _ Hp E2) | exact (IH _ Hp (eq_sym E2))].
    - intros a arg IH y H p Hp. cbn [Spec.delta_inst.delta_att_y] in H.
      unfold Spec.delta_inst.dl_bind in H.
      destruct (Spec.delta_inst.delta_att_x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _); [|discriminate H].
      unfold Spec.delta_inst.dl_of_option in H.
      destruct (talg_att_value _ _ _ _ _) eqn:Ev; [|discriminate H].
      injection H as <-. rewrite (att_value_sk _ _ _ _ Ev) in Hp. destruct Hp.
    - intros k arg IH y H. cbn in H. discriminate H.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty y H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.

  Lemma embed_objs : forall (y : ttm) e,
    embed y = ok e ->
    forall p, In p (term_objs e) -> In p (term_objs y).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj
      (fun y => forall e, embed y = ok e ->
        forall p, In p (term_objs e) -> In p (term_objs y)) _ _ _ _ _ _ _).
    - intros v e H. cbn in H. discriminate H.
    - intros f args HF e H p Hp.
      cbn [Spec.delta_inst.delta_embed] in H. unfold Spec.delta_inst.dl_bind at 1 in H.
      case_dl H E; [|discriminate H].
      injection H as <-.
      cbn [term_objs] in Hp |- *.
      revert a Hp E.
      induction HF as [|b l Hb HF' IH]; intros a Hp E.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E. unfold Spec.delta_inst.dl_bind at 1 in E.
        case_dl E E1; [|discriminate E].
        unfold Spec.delta_inst.dl_bind at 1 in E.
        case_dl E E2; [|discriminate E].
        injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ (eq_sym E1) p Hp) | exact (Hb _ E1 p Hp)].
        * right. first [exact (IH _ Hp E2) | exact (IH _ Hp (eq_sym E2))].
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s e H p Hp. cbn in H. injection H as <-. destruct Hp.
    - intros o ty e H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.

  Lemma repr_into_objs : forall (A : ta) (J : tables) (y : ttm) t z,
    reprT J y = ok t -> intoY A J t = ok z ->
    forall p, In p (term_objs z) -> In p (term_objs y).
  Proof.
    intros A J.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk Att2) Obj
      (fun y => forall t z, reprT J y = ok t -> intoY A J t = ok z ->
        forall p, In p (term_objs z) -> In p (term_objs y)) _ _ _ _ _ _ _).
    - intros v t z H. cbn in H. discriminate H.
    - intros f args HF t z H H2 p Hp.
      cbn [Spec.delta_inst.delta_reprT] in H. unfold Spec.delta_inst.dl_bind at 1 in H.
      case_dl H E; [|discriminate H].
      injection H as <-.
      cbn [Spec.delta_inst.delta_intoY] in H2. unfold Spec.delta_inst.dl_bind at 1 in H2.
      case_dl H2 E'; [|discriminate H2].
      injection H2 as <-.
      cbn [term_objs] in Hp |- *.
      revert a a0 Hp E E'.
      induction HF as [|b l Hb HF' IH]; intros a a0 Hp E E'.
      + simpl in E. injection E as ->. simpl in E'. injection E' as ->. destruct Hp.
      + simpl in E. unfold Spec.delta_inst.dl_bind at 1 in E.
        case_dl E E1; [|discriminate E].
        unfold Spec.delta_inst.dl_bind at 1 in E.
        case_dl E E2; [|discriminate E].
        injection E as ->.
        simpl in E'. unfold Spec.delta_inst.dl_bind at 1 in E'.
        case_dl E' E3; [|discriminate E'].
        unfold Spec.delta_inst.dl_bind at 1 in E'.
        case_dl E' E4; [|discriminate E'].
        injection E' as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ _ (eq_sym E1) (eq_sym E3) p Hp) | exact (Hb _ _ E1 E3 p Hp)].
        * right. first [exact (IH _ _ Hp E2 E4) | exact (IH _ _ Hp (eq_sym E2) (eq_sym E4))].
    - intros a. destruct a.
    - intros k. destruct k.
    - intros g. destruct g.
    - intros s t z H H2 p Hp. destruct s as [s|[x a]].
      + cbn in H. injection H as <-. cbn [Spec.delta_inst.delta_intoY] in H2.
        unfold Spec.delta_inst.dl_of_option in H2.
        destruct (talg_sk_value _ _ _ _) eqn:Ev; [|discriminate H2].
        injection H2 as <-. rewrite (sk_value_sk _ _ _ Ev) in Hp. destruct Hp.
      + cbn [Spec.delta_inst.delta_reprT] in H. unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H.
        destruct (sat_repr _ _); [|discriminate H].
        injection H as <-. cbn [Spec.delta_inst.delta_intoY] in H2.
        unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H2.
        destruct (talg_nf _ _ _ _); [|discriminate H2].
        destruct (talg_att_value _ _ _ _ _) eqn:Ev; [|discriminate H2].
        injection H2 as <-. rewrite (att_value_sk _ _ _ _ Ev) in Hp. destruct Hp.
    - intros o ty t z H H2 p Hp. cbn in H. injection H as <-. cbn in H2. injection H2 as <-. exact Hp.
  Qed.

  Lemma bind_ok {X Y : Type} (r : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X)
      (f : X -> Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y) b :
    Spec.delta_inst.dl_bind r f = Spec.delta_inst.dl_ok b ->
    exists a, r = Spec.delta_inst.dl_ok a /\ f a = Spec.delta_inst.dl_ok b.
  Proof.
    unfold Spec.delta_inst.dl_bind. destruct r as [a|w]; intro H; [|discriminate H].
    exists a. split; [reflexivity|exact H].
  Qed.

  Lemma opt_ok {X : Type} (o : option X) w a :
    Spec.delta_inst.dl_of_option (V:=V) (Ty:=Ty) (Sym:=Sym) (En1:=En1) (Fk1:=Fk1) (Att1:=Att1)
      (En2:=En2) (Fk2:=Fk2) (Att2:=Att2) (Gen:=Gen) (Sk:=Sk) (Obj:=Obj) o w
      = Spec.delta_inst.dl_ok a -> o = Some a.
  Proof.
    unfold Spec.delta_inst.dl_of_option. destruct o; intro H; [|discriminate H].
    injection H as ->. reflexivity.
  Qed.

  Lemma dl_map_in {X Y : Type}
      (f : X -> Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Y) :
    forall l bs, Spec.delta_inst.dl_map f l = Spec.delta_inst.dl_ok bs ->
    forall b, In b bs -> exists a, In a l /\ f a = Spec.delta_inst.dl_ok b.
  Proof.
    induction l as [|a l IH]; intros bs H b Hb.
    - cbn in H. injection H as <-. destruct Hb.
    - cbn in H. destruct (f a) as [b0|w] eqn:Ef; [|discriminate H].
      destruct (Spec.delta_inst.dl_map f l) as [bs0|w] eqn:Em; [|discriminate H].
      injection H as <-. destruct Hb as [<-|Hb].
      + exists a. split; [left; reflexivity|exact Ef].
      + destruct (IH bs0 eq_refl b Hb) as [a' [Ha' Hf]].
        exists a'. split; [right; exact Ha'|exact Hf].
  Qed.

  Lemma delta_inst_objs (P : Obj * Ty -> Prop)
      (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj) (J : tables) (A : ta) DO :
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A = ok DO ->
    (forall att img, map_att_img Att1_eq_dec M att = Some img ->
       forall p, In p (term_objs (ai_term img)) -> P p) ->
    (forall e, In e (talg_eqs A) ->
       forall p, In p (term_objs (fst e)) \/ In p (term_objs (snd e)) -> P p) ->
    forall q, In q (inst_eqs (Spec.delta_inst.dlo_pres DO)) ->
    forall p, In p (term_objs (ieq_lhs q)) \/ In p (term_objs (ieq_rhs q)) -> P p.
  Proof.
    intros H HM HA q Hq p Hp.
    unfold Spec.delta_inst.delta_inst in H.
    apply bind_ok in H as [rows [Hr H]].
    apply bind_ok in H as [data [Hd H]].
    apply bind_ok in H as [te [Ht H]].
    apply bind_ok in H as [ske [Hs H]].
    injection H as <-. cbn [Spec.delta_inst.dlo_pres inst_eqs] in Hq.
    apply in_app_or in Hq as [Hq|Hq].
    { apply in_flat_map in Hq as [r [_ Hq]]. eqif Hq. cbn in Hp. destruct Hp as [[]|[]]. }
    apply in_app_or in Hq as [Hq|Hq].
    { apply in_flat_map in Hq as [d [Hdin Hq]].
      destruct (dl_map_in _ _ _ Hd d Hdin) as [[r en] [_ Hrd]].
      cbn [fst snd] in Hrd. unfold Spec.delta_inst.delta_row_data in Hrd.
      apply bind_ok in Hrd as [fks [_ Hrd]].
      apply bind_ok in Hrd as [atts [Hat Hrd]].
      injection Hrd as <-. cbn [snd] in Hq.
      apply in_app_or in Hq as [Hq|Hq].
      - apply in_flat_map in Hq as [k [_ Hq]]. eqif Hq. cbn in Hp. destruct Hp as [[]|[]].
      - apply in_flat_map in Hq as [k [Hk Hq]]. eqif Hq. cbn [ieq_lhs ieq_rhs term_objs] in Hp.
        destruct Hp as [[]|Hp].
        destruct (dl_map_in _ _ _ Hat k Hk) as [pa [_ Hpa]].
        apply bind_ok in Hpa as [v [Hv Hpa]].
        apply bind_ok in Hpa as [e [He Hpa]].
        injection Hpa as <-. cbn [snd] in Hp.
        apply (embed_objs _ _ He) in Hp.
        unfold Spec.delta_inst.delta_att in Hv.
        apply bind_ok in Hv as [img [Himg Hv]]. apply opt_ok in Himg.
        apply bind_ok in Hv as [ret [Hret Hv]].
        apply bind_ok in Hv as [t [Ht2 Hv]].
        apply (repr_into_objs _ _ _ _ _ Ht2 Hv) in Hp.
        apply (att_y_objs _ _ _ _ _ Hret) in Hp.
        exact (HM _ _ Himg p Hp). }
    apply in_app_or in Hq as [Hq|Hq].
    { apply in_concat in Hq as [l [Hl Hq]].
      destruct (dl_map_in _ _ _ Ht l Hl) as [e [He Hel]].
      apply bind_ok in Hel as [a [Ha Hel]].
      apply bind_ok in Hel as [b [Hb Hel]].
      injection Hel as <-. eqif Hq. cbn [ieq_lhs ieq_rhs] in Hp.
      apply (HA e He). destruct Hp as [Hp|Hp].
      - left. exact (embed_objs _ _ Ha p Hp).
      - right. exact (embed_objs _ _ Hb p Hp). }
    { apply in_concat in Hq as [l [Hl Hq]].
      destruct (dl_map_in _ _ _ Hs l Hl) as [e [He Hel]].
      apply bind_ok in Hel as [a [Ha Hel]].
      injection Hel as <-. eqif Hq. cbn [ieq_lhs ieq_rhs] in Hp.
      cbn in Ha. injection Ha as <-. cbn in Hp. destruct Hp as [[]|[]]. }
  Qed.

End DL.


Ltac case_cq H E :=
  match type of H with
  | context [match ?X with Spec.pi_coquery.cq_ok _ => _ | Spec.pi_coquery.cq_fail _ => _ end] =>
      let R := fresh "R" in remember X as R eqn:E in H; destruct R
  end.

Section CQ.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variables gen_name sk_name : nat -> V.

  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation stm := (term V Ty Sym Fk1 Att1 row Empty_set Obj).
  Local Abbreviation ygen := (talg_gen Empty_set Att2).
  Local Abbreviation jtm := (term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation qtm := (Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation srt := (Ty + En1)%type.
  Local Abbreviation cok := (@Spec.pi_coquery.cq_ok V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj _).

  Definition nob {X : Type} (l : list (stm * X)) : Prop :=
    forall x, In x l -> term_objs (fst x) = [].

  Lemma cq_opt_ok {X : Type} (o : option X) w a :
    Spec.pi_coquery.cq_of_option V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj o w = cok a ->
    o = Some a.
  Proof.
    unfold Spec.pi_coquery.cq_of_option. destruct o; intro H; [|discriminate H].
    injection H as ->. reflexivity.
  Qed.

  Lemma cq_delta_ok {X : Type} r f (a : X) :
    Spec.pi_coquery.cq_of_delta V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj r f = cok a ->
    r = Spec.delta_inst.dl_ok a.
  Proof.
    unfold Spec.pi_coquery.cq_of_delta. destruct r; intro H; [|discriminate H].
    injection H as ->. reflexivity.
  Qed.

  Lemma flat_map_nil {X Y : Type} (f : X -> list Y) : forall l,
    (forall a, In a l -> f a = []) -> flat_map f l = [].
  Proof.
    induction l as [|a l IH]; intros H; [reflexivity|].
    cbn. rewrite (H a (or_introl eq_refl)). apply IH. intros b Hb. apply H. right. exact Hb.
  Qed.

  Lemma add_in l x y :
    In y (Spec.pi_coquery.cq_add V Ty Sym En1 Fk1 Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
            En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec l x) -> In y l \/ y = x.
  Proof.
    unfold Spec.pi_coquery.cq_add. destruct (existsb _ _); intro H; [left; exact H|].
    apply in_app_or in H as [H|[H|[]]]; [left; exact H|right; symmetry; exact H].
  Qed.

  Lemma union_in : forall m l y,
    In y (Spec.pi_coquery.cq_union V Ty Sym En1 Fk1 Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
            En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec l m) -> In y l \/ In y m.
  Proof.
    unfold Spec.pi_coquery.cq_union.
    induction m as [|a m IH]; intros l y H; [left; exact H|].
    cbn [fold_left] in H. apply IH in H as [H|H].
    - apply add_in in H as [H|H]; [left; exact H|right; left; symmetry; exact H].
    - right. right. exact H.
  Qed.

  Lemma for_ty_in ty set s :
    In s (Spec.pi_coquery.cq_for_ty V Ty Sym En1 Fk1 Att1 Obj Ty_eq_dec En1_eq_dec ty set) ->
    exists so, In (s, so) set.
  Proof.
    unfold Spec.pi_coquery.cq_for_ty. intro H. apply in_map_iff in H as [[s0 so] [<- H]].
    apply filter_In in H as [H _]. exists so. exact H.
  Qed.

  Lemma args_ok (set : list (stm * srt)) : nob set ->
    forall tys args, In args (Spec.pi_coquery.cq_args V Ty Sym En1 Fk1 Att1 Obj Ty_eq_dec En1_eq_dec tys set) ->
    forall a, In a args -> term_objs a = [].
  Proof.
    intros Hs tys. unfold Spec.pi_coquery.cq_args.
    assert (G : forall ret, (forall r, In r ret -> forall a, In a r -> term_objs a = []) ->
      forall args, In args (fold_left (fun ret ty =>
                 flat_map (fun l => map (fun x => x ++ [l]) ret)
                          (Spec.pi_coquery.cq_for_ty V Ty Sym En1 Fk1 Att1 Obj Ty_eq_dec En1_eq_dec ty set))
              tys ret) -> forall a, In a args -> term_objs a = []).
    { induction tys as [|ty tys IH]; intros ret Hr args Ha.
      - exact (Hr args Ha).
      - cbn [fold_left] in Ha. refine (IH _ _ args Ha).
        intros r Hr2 a Hin. apply in_flat_map in Hr2 as [l [Hl Hr2]].
        apply in_map_iff in Hr2 as [x [<- Hx]].
        apply in_app_or in Hin as [Hin|[<-|[]]].
        + exact (Hr x Hx a Hin).
        + destruct (for_ty_in _ _ _ Hl) as [so Hso]. exact (Hs _ Hso). }
    apply G. intros r [<-|[]] a [].
  Qed.

  Lemma apply_all_ok sc rows (set : list (stm * srt)) : nob set ->
    nob (Spec.pi_coquery.cq_apply_all V Ty Sym En1 Fk1 Att1 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec sc rows set).
  Proof.
    intros Hs x Hx. unfold Spec.pi_coquery.cq_apply_all in Hx.
    apply union_in in Hx as [[]|Hx].
    apply in_app_or in Hx as [Hx|Hx].
    { apply in_map_iff in Hx as [r [<- _]]. reflexivity. }
    apply in_app_or in Hx as [Hx|Hx].
    { apply in_flat_map in Hx as [k [_ Hx]]. apply in_flat_map in Hx as [y [Hy Hx]].
      destruct (snd y) as [ty|en]; [destruct Hx|].
      destruct (En1_eq_dec _ _); [|destruct Hx].
      destruct Hx as [<-|[]]. cbn. exact (Hs y Hy). }
    apply in_app_or in Hx as [Hx|Hx].
    { apply in_flat_map in Hx as [k [_ Hx]]. apply in_flat_map in Hx as [y [Hy Hx]].
      destruct (snd y) as [ty|en]; [destruct Hx|].
      destruct (En1_eq_dec _ _); [|destruct Hx].
      destruct Hx as [<-|[]]. cbn. exact (Hs y Hy). }
    { apply in_flat_map in Hx as [f [_ Hx]]. apply in_map_iff in Hx as [args [<- Ha]].
      cbn. apply flat_map_nil. exact (args_ok set Hs _ args Ha). }
  Qed.

  Lemma find_in e q p ty : forall (l : list (stm * srt)) s,
    Spec.pi_coquery.cq_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Ty_eq_dec En1_eq_dec
      e q p ty l = cok (Some s) -> exists so, In (s, so) l.
  Proof.
    induction l as [|[s0 so0] l IH]; intros s H; cbn in H.
    - discriminate H.
    - destruct (Spec.pi_coquery.cq_srt_eqb _ _ _ _ _ _).
      + destruct (q [] _ _).
        * injection H as <-. exists so0. left. reflexivity.
        * destruct (IH _ H) as [so Hso]. exists so. right. exact Hso.
        * discriminate H.
      + destruct (IH _ H) as [so Hso]. exists so. right. exact Hso.
  Qed.

  Lemma rounds_ok e sc rows q p ty : forall n (set : list (stm * srt)) s, nob set ->
    Spec.pi_coquery.cq_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec e sc rows q p ty n set
      = cok (Some s) -> term_objs s = [].
  Proof.
    induction n as [|n IH]; intros set s Hs H; cbn in H; [discriminate H|].
    destruct (Spec.pi_coquery.cq_find _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[s0|]|w] eqn:Ef.
    - injection H as <-. destruct (find_in _ _ _ _ _ _ Ef) as [so Hso].
      exact (apply_all_ok sc rows set Hs _ Hso).
    - refine (IH _ _ _ H). intros x Hx. apply union_in in Hx as [Hx|Hx].
      + exact (Hs x Hx).
      + exact (apply_all_ok sc rows set Hs x Hx).
    - discriminate H.
  Qed.

  Lemma found_term_objs rows : forall (t : stm) u,
    Spec.pi_coquery.cq_found_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec gen_name
      rows t = cok u ->
    forall p, In p (term_objs u) -> In p (term_objs t).
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 row Empty_set Obj
      (fun t => forall u, Spec.pi_coquery.cq_found_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
          En1_eq_dec gen_name rows t = cok u ->
        forall p, In p (term_objs u) -> In p (term_objs t)) _ _ _ _ _ _ _).
    - intros v u H p Hp. cbn in H. injection H as <-. destruct Hp.
    - intros f args HF u H p Hp.
      cbn [Spec.pi_coquery.cq_found_term] in H. unfold Spec.pi_coquery.cq_bind at 1 in H.
      case_cq H E; [|discriminate H].
      injection H as <-.
      cbn [term_objs] in Hp |- *.
      revert a Hp E.
      induction HF as [|b l Hb HF' IH]; intros a Hp E.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E. unfold Spec.pi_coquery.cq_bind at 1 in E.
        case_cq E E1; [|discriminate E].
        unfold Spec.pi_coquery.cq_bind at 1 in E.
        case_cq E E2; [|discriminate E].
        injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ (eq_sym E1) p Hp) | exact (Hb _ E1 p Hp)].
        * right. first [exact (IH _ Hp E2) | exact (IH _ Hp (eq_sym E2))].
    - intros a x IH u H p Hp. cbn [Spec.pi_coquery.cq_found_term] in H.
      unfold Spec.pi_coquery.cq_bind in H. case_cq H E; [|discriminate H].
      injection H as <-. cbn [term_objs] in Hp |- *. exact (IH _ (eq_sym E) p Hp).
    - intros a x IH u H p Hp. cbn [Spec.pi_coquery.cq_found_term] in H.
      unfold Spec.pi_coquery.cq_bind in H. case_cq H E; [|discriminate H].
      injection H as <-. cbn [term_objs] in Hp |- *. exact (IH _ (eq_sym E) p Hp).
    - intros g u H p Hp. cbn [Spec.pi_coquery.cq_found_term] in H.
      unfold Spec.pi_coquery.cq_bind, Spec.pi_coquery.cq_of_option in H.
      destruct (Spec.pi_coquery.cq_row_number _ _ _ _); [|discriminate H].
      injection H as <-. destruct Hp.
    - intros s. destruct s.
    - intros o ty u H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.

  Lemma block_term_objs rows (surj : list (ygen * qtm)) :
    (forall x, In x surj -> term_objs (snd x) = []) ->
    forall (t : jtm) u,
    Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec Att2_eq_dec
      gen_name rows surj t = cok u ->
    forall p, In p (term_objs u) -> In p (term_objs t).
  Proof.
    intros Hsurj.
    refine (term_induction_proof V Ty Sym Fk1 Att1 row ygen Obj
      (fun t => forall u, Spec.pi_coquery.cq_block_term V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
          En1_eq_dec Att2_eq_dec gen_name rows surj t = cok u ->
        forall p, In p (term_objs u) -> In p (term_objs t)) _ _ _ _ _ _ _).
    - intros v u H p Hp. cbn in H. injection H as <-. destruct Hp.
    - intros f args HF u H p Hp.
      cbn [Spec.pi_coquery.cq_block_term] in H. unfold Spec.pi_coquery.cq_bind at 1 in H.
      case_cq H E; [|discriminate H].
      injection H as <-.
      cbn [term_objs] in Hp |- *.
      revert a Hp E.
      induction HF as [|b l Hb HF' IH]; intros a Hp E.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E. unfold Spec.pi_coquery.cq_bind at 1 in E.
        case_cq E E1; [|discriminate E].
        unfold Spec.pi_coquery.cq_bind at 1 in E.
        case_cq E E2; [|discriminate E].
        injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ (eq_sym E1) p Hp) | exact (Hb _ E1 p Hp)].
        * right. first [exact (IH _ Hp E2) | exact (IH _ Hp (eq_sym E2))].
    - intros a x IH u H p Hp. cbn [Spec.pi_coquery.cq_block_term] in H.
      unfold Spec.pi_coquery.cq_bind in H. case_cq H E; [|discriminate H].
      injection H as <-. cbn [term_objs] in Hp |- *. exact (IH _ (eq_sym E) p Hp).
    - intros a x IH u H p Hp. cbn [Spec.pi_coquery.cq_block_term] in H.
      unfold Spec.pi_coquery.cq_bind in H. case_cq H E; [|discriminate H].
      injection H as <-. cbn [term_objs] in Hp |- *. exact (IH _ (eq_sym E) p Hp).
    - intros g u H p Hp. cbn [Spec.pi_coquery.cq_block_term] in H.
      unfold Spec.pi_coquery.cq_bind, Spec.pi_coquery.cq_of_option in H.
      destruct (Spec.pi_coquery.cq_row_number _ _ _ _); [|discriminate H].
      injection H as <-. destruct Hp.
    - intros s u H p Hp. cbn [Spec.pi_coquery.cq_block_term] in H.
      apply cq_opt_ok in H. apply Proofs.pi_coquery.assoc_lookup_in in H.
      pose proof (Hsurj _ H) as Hn. cbn [snd] in Hn. rewrite Hn in Hp. destruct Hp.
    - intros o ty u H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.

  Lemma ent_of_in : forall cs e c,
    Spec.pi_coquery.cq_ent_of V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En2_eq_dec cs e = Some c ->
    In c cs.
  Proof.
    induction cs as [|c0 cs IH]; intros e c H; cbn in H; [discriminate H|].
    destruct (En2_eq_dec _ _).
    - injection H as <-. left. reflexivity.
    - right. exact (IH _ _ H).
  Qed.

  Lemma intoY_att_objs A J a arg y :
    Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec
      A J (t_att _ _ _ _ _ _ _ _ a arg) = Spec.delta_inst.dl_ok y ->
    term_objs y = [].
  Proof.
    intro H. cbn [Spec.delta_inst.delta_intoY] in H.
    unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in H.
    destruct (talg_nf _ _ _ _); [|discriminate H].
    unfold talg_att_value in H.
    destruct (talg_gen_mem _ _ _ _); [|discriminate H].
    injection H as <-. reflexivity.
  Qed.

  Lemma sk_rename_objs k c1 : forall (y : talg_term V Ty Sym Empty_set Att2 Obj) u,
    Spec.pi_coquery.cq_sk_rename V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Att2_eq_dec sk_name
      k c1 y = cok u ->
    forall p, In p (term_objs u) -> In p (term_objs y).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set ygen Obj
      (fun y => forall u, Spec.pi_coquery.cq_sk_rename V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
          Att2_eq_dec sk_name k c1 y = cok u ->
        forall p, In p (term_objs u) -> In p (term_objs y)) _ _ _ _ _ _ _).
    - intros v u H p Hp. cbn in H. injection H as <-. destruct Hp.
    - intros f args HF u H p Hp.
      cbn [Spec.pi_coquery.cq_sk_rename] in H. unfold Spec.pi_coquery.cq_bind at 1 in H.
      case_cq H E; [|discriminate H].
      injection H as <-.
      cbn [term_objs] in Hp |- *.
      revert a Hp E.
      induction HF as [|b l Hb HF' IH]; intros a Hp E.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E. unfold Spec.pi_coquery.cq_bind at 1 in E.
        case_cq E E1; [|discriminate E].
        unfold Spec.pi_coquery.cq_bind at 1 in E.
        case_cq E E2; [|discriminate E].
        injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ (eq_sym E1) p Hp) | exact (Hb _ E1 p Hp)].
        * right. first [exact (IH _ Hp E2) | exact (IH _ Hp (eq_sym E2))].
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros s u H p Hp. cbn [Spec.pi_coquery.cq_sk_rename] in H.
      unfold Spec.pi_coquery.cq_bind, Spec.pi_coquery.cq_of_option in H.
      destruct (Spec.pi_coquery.cq_index_null _ _ _ _ _ _); [|discriminate H].
      injection H as <-. destruct Hp.
    - intros o ty u H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.

  Lemma att_objs cs ad a u :
    Spec.pi_coquery.cq_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec gen_name cs ad = cok (a, u) ->
    (forall c, In c cs -> forall x, In x (Spec.pi_coquery.ce_surj _ _ _ _ _ _ _ _ _ _ c) ->
       term_objs (snd x) = []) ->
    term_objs u = [].
  Proof.
    intros H Hcs. destruct ad as [a0 [e ty]]. unfold Spec.pi_coquery.cq_att in H.
    apply Proofs.pi_coquery.bind_inv in H as [c [Hc H]].
    apply cq_opt_ok, ent_of_in in Hc.
    apply Proofs.pi_coquery.bind_inv in H as [t [Ht H]].
    apply cq_delta_ok, intoY_att_objs in Ht.
    apply Proofs.pi_coquery.bind_inv in H as [s0 [Hs H]].
    apply cq_delta_ok in Hs.
    apply Proofs.pi_coquery.bind_inv in H as [u0 [Hu H]].
    injection H as _ <-.
    destruct (term_objs u0) as [|p0 l] eqn:Eu; [reflexivity|].
    exfalso. assert (Hin : In p0 (term_objs u0)) by (rewrite Eu; left; reflexivity).
    apply (block_term_objs _ _ (Hcs c Hc) _ _ Hu) in Hin.
    apply (embed_objs _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hs) in Hin.
    rewrite Ht in Hin. destruct Hin.
  Qed.

  Lemma fk_objs cs kd k f :
    Spec.pi_coquery.cq_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj En1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec gen_name sk_name cs kd = cok (k, f) ->
    forall x, In x (Spec.rel_query.qk_sks f) -> term_objs (snd x) = [].
  Proof.
    intros H x Hx. destruct kd as [k0 [e1 e2]]. unfold Spec.pi_coquery.cq_fk in H.
    apply Proofs.pi_coquery.bind_inv in H as [c1 [_ H]].
    apply Proofs.pi_coquery.bind_inv in H as [c2 [_ H]].
    apply Proofs.pi_coquery.bind_inv in H as [gens [_ H]].
    apply Proofs.pi_coquery.bind_inv in H as [sks [Hsks H]].
    injection H as _ <-. cbn [Spec.rel_query.qk_sks] in Hx.
    destruct (Proofs.pi_coquery.cq_map_in _ _ _ _ Hsks Hx) as [np [_ Hf]].
    apply Proofs.pi_coquery.bind_inv in Hf as [t [Ht Hf]].
    injection Hf as <-. cbn [snd].
    unfold Spec.pi_coquery.cq_fk_sk in Ht.
    apply Proofs.pi_coquery.bind_inv in Ht as [a [Ha Ht]].
    apply cq_delta_ok in Ha.
    apply Proofs.pi_coquery.bind_inv in Ht as [y [Hy Ht]].
    apply cq_delta_ok in Hy.
    destruct (fst (snd np)) as [s|[x0 a0]]; [destruct s|].
    cbn [Spec.delta_inst.delta_reprT] in Ha.
    unfold Spec.delta_inst.dl_bind, Spec.delta_inst.dl_of_option in Ha.
    destruct (sat_repr _ _); [|discriminate Ha].
    injection Ha as <-. cbn [Spec.pi_coquery.cq_shift] in Hy.
    apply intoY_att_objs in Hy.
    destruct (term_objs t) as [|p0 l] eqn:Eu; [reflexivity|].
    exfalso. assert (Hin : In p0 (term_objs t)) by (rewrite Eu; left; reflexivity).
    apply (sk_rename_objs _ _ _ _ Ht) in Hin. rewrite Hy in Hin. destruct Hin.
  Qed.

  Section Ent.
  Variable size : nat.
  Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                  (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Variable fuel : nat.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Lemma prep_inv e YT YA DO qY :
    Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
      dY fuel M e = cok (YT, YA, DO, qY) ->
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_coquery.cq_unit_eq_dec dY fuel
      (map_dst M) tt e = Spec.pi_repr.rr_ok YT
    /\ talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec Obj_eq_dec
         (map_dst M)
         (inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                          (map_dst M) tt e)) YT = ta_ok YA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
         Fk2_eq_dec Att2_eq_dec Spec.pi_coquery.cq_unit_eq_dec empty_set_eq_dec
         Obj_eq_dec M YT YA = Spec.delta_inst.dl_ok DO.
  Proof.
    intro H. unfold Spec.pi_coquery.cq_prep in H. cbv zeta in H.
    destruct (Spec.pi_repr.repr_tables _ _ _ _ _ _ _ _) as [YT0|w] eqn:E1; [|discriminate H].
    destruct (talg_of _ _ _ _ _ _ _ _ _ _ _ _) as [YA0|w] eqn:E2; [|discriminate H].
    destruct (dY fuel _) as [qY0|w] eqn:E3; [|discriminate H].
    destruct (Spec.delta_inst.delta_inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      as [DO0|w] eqn:E4; [|discriminate H].
    injection H as H1 H2 H3 H4. subst YT YA DO qY.
    repeat split; first [reflexivity | assumption].
  Qed.
  Lemma entity_objs (P : Obj * Ty -> Prop) e sk0 c :
    Spec.pi_coquery.cq_entity V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec gen_name sk_name
      size dY fuel M e sk0 = cok c ->
    (forall att img, map_att_img Att1_eq_dec M att = Some img ->
       forall p, In p (term_objs (ai_term img)) -> P p) ->
    (forall YT YA DO qY,
       Spec.pi_coquery.cq_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
         dY fuel M e = cok (YT, YA, DO, qY) ->
       forall x, In x (talg_eqs YA) ->
       forall p, In p (term_objs (fst x)) \/ In p (term_objs (snd x)) -> P p) ->
    (forall x, In x (Spec.pi_coquery.ce_surj _ _ _ _ _ _ _ _ _ _ c) -> term_objs (snd x) = [])
    /\ (forall w, In w (Spec.rel_query.qb_where (Spec.pi_coquery.ce_block _ _ _ _ _ _ _ _ _ _ c)) ->
          forall p, In p (term_objs (ieq_lhs w)) \/ In p (term_objs (ieq_rhs w)) -> P p).
  Proof.
    intros H HM HY.
    unfold Spec.pi_coquery.cq_entity in H.
    apply Proofs.pi_coquery.bind_inv in H as [prep [Hprep H]].
    destruct prep as [[[YT YA] DO] qY]. cbn in H.
    apply Proofs.pi_coquery.bind_inv in H as [reads [Hreads H]]. cbn in H.
    apply Proofs.pi_coquery.bind_inv in H as [jeqs [Hjeqs H]]. cbn in H.
    injection H as <-.
    assert (Hrd : forall r, In r reads ->
      term_objs (snd (fst r)) = []
      /\ forall w, In w (snd r) -> term_objs (ieq_lhs w) = [] /\ term_objs (ieq_rhs w) = []).
    { intros r Hr.
      destruct (Proofs.pi_coquery.cq_map_in _ _ _ _ Hreads Hr) as [[m [p ty]] [_ Hf]].
      cbn in Hf.
      apply Proofs.pi_coquery.bind_inv in Hf as [found [Hfound Hf]].
      destruct found as [s|]; cbn in Hf.
      - apply Proofs.pi_coquery.bind_inv in Hf as [u [Hu Hf]]. cbn in Hf.
        injection Hf as <-.
        unfold Spec.pi_coquery.cq_search in Hfound.
        assert (Hs : term_objs s = []).
        { refine (rounds_ok _ _ _ _ _ _ _ [] s _ Hfound). intros x []. }
        assert (Hu0 : term_objs u = []).
        { destruct (term_objs u) as [|p0 l] eqn:Eu; [reflexivity|].
          exfalso. assert (Hin : In p0 (term_objs u)) by (rewrite Eu; left; reflexivity).
          pose proof (found_term_objs _ _ _ Hu p0 Hin) as Hc. rewrite Hs in Hc. destruct Hc. }
        cbn [fst snd]. split; [exact Hu0|].
        intros w [<-|[]]. cbn. split; [reflexivity|exact Hu0].
      - injection Hf as <-. cbn. split; [reflexivity|intros w []]. }
    assert (Hsurj : forall x, In x (map fst reads) -> term_objs (snd x) = []).
    { intros x Hx. apply in_map_iff in Hx as [r [<- Hr]]. exact (proj1 (Hrd r Hr)). }
    split; [exact Hsurj|].
    intros w Hw p Hp. cbn [Spec.pi_coquery.ce_block Spec.rel_query.qb_where] in Hw.
    apply in_app_or in Hw as [Hw|Hw].
    - apply in_flat_map in Hw as [r [Hr Hw]].
      destruct (proj2 (Hrd r Hr) w Hw) as [E1 E2].
      rewrite E1, E2 in Hp. destruct Hp as [[]|[]].
    - apply in_concat in Hw as [l [Hl Hw]].
      destruct (Proofs.pi_coquery.cq_map_in _ _ _ _ Hjeqs Hl) as [ie [Hie Hf]].
      unfold Spec.pi_coquery.cq_where_eq in Hf.
      apply Proofs.pi_coquery.bind_inv in Hf as [a [Ha Hf]].
      apply Proofs.pi_coquery.bind_inv in Hf as [b [Hb Hf]].
      injection Hf as <-.
      match type of Hw with In _ (if ?x then _ else _) => destruct x end; [destruct Hw|].
      destruct Hw as [<-|[]]. cbn [ieq_lhs ieq_rhs] in Hp.
      destruct (prep_inv _ _ _ _ _ Hprep) as [_ [_ Hdl]].
      refine (delta_inst_objs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        P M YT YA DO Hdl HM (HY _ _ _ _ Hprep) ie Hie p _).
      destruct Hp as [Hp|Hp].
      + left. exact (block_term_objs _ _ Hsurj _ _ Ha p Hp).
      + right. exact (block_term_objs _ _ Hsurj _ _ Hb p Hp).
  Qed.

  End Ent.

End CQ.
