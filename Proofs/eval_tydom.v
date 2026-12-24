(* Proofs for piece eval-tydom. Statement: Spec/eval_tydom.v. *)

From Stdlib Require Import List String.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_transform Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.pi_inst.
From CqlCoq Require Import Spec.eval_tydom.
From Stdlib Require Import PeanoNat Lia Bool.
From CqlCoq Require Import Spec.base_decide Proofs.base_term.
Set Warnings "-register-all,-notation-for-abbreviation".
Local Open Scope list_scope.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Helpers.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable cls_enum : Cls -> option (list Obj).
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.
  Variable Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation TJ := (Spec.eval_tydom.td_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls cls_enum).
  Local Notation PIB := (Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

  (* A class that cannot be listed makes the listing of all java types fail. *)
  Lemma tj_fail : forall (js : list (Ty * Cls)) ty c,
    In (ty, c) js -> cls_enum c = None ->
    exists w, TJ js = pi_fail w.
  Proof.
    induction js as [|[ty' c'] js IH]; intros ty c Hin Hc.
    - destruct Hin.
    - cbn [Spec.eval_tydom.td_java_all].
      destruct (cls_enum c') as [os|] eqn:E.
      + destruct Hin as [H|H].
        * injection H as <- <-. congruence.
        * destruct (IH ty c H Hc) as [w Hw].
          exists w. unfold Spec.pi_inst.pi_bind. rewrite Hw. reflexivity.
      + exists (pis_cannot_list ty' c'). reflexivity.
  Qed.

  Local Notation TV := (Spec.eval_tydom.td_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation TL := (Spec.eval_tydom.td_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation TE := (Spec.eval_tydom.td_ens_from V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation EV := (Spec.eval_tydom.eval_tydom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  (* The bind of the run monad: a success comes from a success of r. *)
  Lemma tb_ok {A B : Type} (r : Spec.eval_tydom.td_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A)
    (f : A -> Spec.eval_tydom.td_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls B) (b : B) :
    Spec.eval_tydom.td_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls r f = td_ok b ->
    exists a, r = td_ok a /\ f a = td_ok b.
  Proof.
    unfold Spec.eval_tydom.td_bind. destruct r as [a|w].
    - intro H. exists a. split; [reflexivity | exact H].
    - intro H. discriminate H.
  Qed.

  Lemma values_fail fuel Q T A q ty c :
    In (ty, c) java_tys -> cls_enum c = None ->
    exists w, TV fuel Q T A q = pi_fail w.
  Proof.
    intros H Hc. destruct (tj_fail java_tys ty c H Hc) as [w Hw].
    exists w. unfold Spec.eval_tydom.td_values, Spec.eval_tydom.td_seeded,
      Spec.eval_tydom.td_seed_terms. rewrite Hw. reflexivity.
  Qed.

  (* With no listing made, a run that answers never makes one (the listing
     of an unlistable class fails). *)
  Lemma loop_none (fuel : nat) Q T A q ty c :
    In (ty, c) java_tys -> cls_enum c = None ->
    forall plan done st tuples st' ts b,
    st = None ->
    TL fuel Q T A q b plan done st tuples = td_ok (st', ts) -> st' = None.
  Proof.
    intros Hin Hc.
    induction plan as [|[v [en|tyv]] plan IH]; intros done st tuples st' ts b Hst H.
    - cbn [Spec.eval_tydom.td_loop] in H.
      injection H as <- _. exact Hst.
    - cbn [Spec.eval_tydom.td_loop] in H.
      apply tb_ok in H as [a [_ H2]].
      exact (IH _ _ _ _ _ _ Hst H2).
    - destruct tuples as [|r rs].
      + cbn [Spec.eval_tydom.td_loop] in H.
        exact (IH _ _ _ _ _ _ Hst H).
      + cbn [Spec.eval_tydom.td_loop] in H.
        subst st.
        apply tb_ok in H as [a [H1 _]].
        destruct (values_fail fuel Q T A q ty c Hin Hc) as [w Hw].
        unfold Spec.eval_tydom.td_get_values in H1.
        rewrite Hw in H1. cbn in H1. discriminate H1.
  Qed.

  Lemma ens_none fuel Q T A q ty c :
    In (ty, c) java_tys -> cls_enum c = None ->
    forall es x st', TE fuel Q T A q es None = td_ok (st', x) -> st' = None.
  Proof.
    intros Hin Hc. induction es as [|e es IH]; intros x st' H.
    - cbn [Spec.eval_tydom.td_ens_from] in H.
      injection H as <- _. reflexivity.
    - cbn [Spec.eval_tydom.td_ens_from] in H.
      apply tb_ok in H as [a [_ H]].
      apply tb_ok in H as [p [Hp H]].
      unfold Spec.eval_tydom.td_block in Hp.
      apply tb_ok in Hp as [p0 [Hp0 Hp']].
      destruct p0 as [st0 tup0].
      assert (Hst0 : st0 = None)
        by exact (loop_none fuel Q T A q ty c Hin Hc _ _ _ _ _ _ _ eq_refl Hp0).
      cbn [fst snd] in Hp'. injection Hp' as <-.
      subst st0. cbn [fst snd] in H.
      apply tb_ok in H as [p' [Hp2 H]].
      destruct p' as [st1 xs].
      cbn [fst snd] in H.
      injection H as <- _.
      exact (IH _ _ Hp2).
  Qed.

  Lemma eval_none fuel Q T A q ty c out :
    In (ty, c) java_tys -> cls_enum c = None ->
    EV fuel Q T A q = td_ok out -> tdo_values out = None.
  Proof.
    intros Hin Hc H. unfold Spec.eval_tydom.eval_tydom in H.
    apply tb_ok in H as [p [Hp H]].
    destruct p as [st' x].
    pose proof (ens_none fuel Q T A q ty c Hin Hc _ _ _ Hp) as Hs.
    subst st'.
    cbn [fst snd] in H.
    apply tb_ok in H as [fks [_ H]].
    cbn beta in H.
    apply tb_ok in H as [atts [_ H]].
    cbn beta in H.
    injection H as <-. reflexivity.
  Qed.

  (* ---- the listing returned is td_values ---- *)
  Lemma gv_listing fuel Q T A q st vs :
    (forall vs0, st = Some vs0 -> TV fuel Q T A q = pi_ok vs0) ->
    Spec.eval_tydom.td_get_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      fuel Q T A q st = td_ok vs ->
    TV fuel Q T A q = pi_ok vs.
  Proof.
    intros P H. unfold Spec.eval_tydom.td_get_values in H.
    destruct st as [v0|].
    - injection H as <-. exact (P _ eq_refl).
    - unfold Spec.eval_tydom.td_of_pi in H.
      destruct (TV fuel Q T A q) as [a|w] eqn:E; [|discriminate H].
      injection H as <-. reflexivity.
  Qed.

  Lemma loop_listing (fuel : nat) Q T A q b :
    forall plan done st tuples st' ts,
    (forall vs, st = Some vs -> TV fuel Q T A q = pi_ok vs) ->
    TL fuel Q T A q b plan done st tuples = td_ok (st', ts) ->
    forall vs, st' = Some vs -> TV fuel Q T A q = pi_ok vs.
  Proof.
    induction plan as [|[v [en|tyv]] plan IH]; intros done st tuples st' ts P H.
    - cbn [Spec.eval_tydom.td_loop] in H.
      injection H as <- _. exact P.
    - cbn [Spec.eval_tydom.td_loop] in H.
      apply tb_ok in H as [a [_ H2]].
      exact (IH _ _ _ _ _ P H2).
    - destruct tuples as [|r rs].
      + cbn [Spec.eval_tydom.td_loop] in H.
        exact (IH _ _ _ _ _ P H).
      + cbn [Spec.eval_tydom.td_loop] in H.
        apply tb_ok in H as [vs0 [H1 H2]].
        apply tb_ok in H2 as [us [_ H3]].
        apply tb_ok in H3 as [ts0 [_ H4]].
        refine (IH _ _ _ _ _ _ H4).
        intros vs1 E. injection E as E'. subst vs1.
        exact (gv_listing fuel Q T A q st vs0 P H1).
  Qed.

  Lemma ens_listing fuel Q T A q :
    forall es st x st',
    (forall vs, st = Some vs -> TV fuel Q T A q = pi_ok vs) ->
    TE fuel Q T A q es st = td_ok (st', x) ->
    forall vs, st' = Some vs -> TV fuel Q T A q = pi_ok vs.
  Proof.
    induction es as [|e es IH]; intros st x st' P H.
    - cbn [Spec.eval_tydom.td_ens_from] in H.
      injection H as <- _. exact P.
    - cbn [Spec.eval_tydom.td_ens_from] in H.
      apply tb_ok in H as [a [_ H]].
      apply tb_ok in H as [p [Hp H]].
      unfold Spec.eval_tydom.td_block in Hp.
      apply tb_ok in Hp as [p0 [Hp0 Hp']].
      destruct p0 as [st0 tup0].
      cbn [fst snd] in Hp'. injection Hp' as <-.
      cbn [fst snd] in H.
      apply tb_ok in H as [p' [Hp2 H]].
      destruct p' as [st1 xs].
      cbn [fst snd] in H.
      injection H as <- _.
      refine (IH _ _ _ _ Hp2).
      exact (loop_listing fuel Q T A q _ _ _ _ _ _ _ P Hp0).
  Qed.

  Lemma eval_listing fuel Q T A q out vs :
    EV fuel Q T A q = td_ok out -> tdo_values out = Some vs ->
    TV fuel Q T A q = pi_ok vs.
  Proof.
    intros H Hv. unfold Spec.eval_tydom.eval_tydom in H.
    apply tb_ok in H as [p [Hp H]].
    destruct p as [st' x].
    cbn [fst snd] in H.
    apply tb_ok in H as [fks [_ H]].
    cbn beta in H.
    apply tb_ok in H as [atts [_ H]].
    cbn beta in H.
    injection H as <-. cbn in Hv.
    refine (ens_listing fuel Q T A q _ None _ _ _ Hp _ Hv).
    intros vs0 E. discriminate E.
  Qed.

  (* ---- fuel: a run that has not run out of steps is stable ---- *)
  Local Notation TRUN := (Spec.eval_tydom.td_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation PRUN := (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation PR := (Spec.pi_inst.pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec).
  Local Notation PB := (Spec.pi_inst.pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation TB := (Spec.eval_tydom.td_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

  Definition le_pi {A : Type} (r r' : PRUN A) : Prop :=
    match r with
    | pi_ok a => r' = pi_ok a
    | pi_fail w => w = pis_list_out_of_steps \/ r' = pi_fail w
    end.

  Definition le_run {A : Type} (r r' : TRUN A) : Prop :=
    match r with
    | td_ok a => r' = td_ok a
    | td_stop w => w = td_list pis_list_out_of_steps \/ r' = td_stop w
    end.

  Lemma le_run_refl {A : Type} (r : TRUN A) : le_run r r.
  Proof. destruct r; cbn; [reflexivity | right; reflexivity]. Qed.

  Lemma le_pi_refl {A : Type} (r : PRUN A) : le_pi r r.
  Proof. destruct r; cbn; [reflexivity | right; reflexivity]. Qed.

  Lemma le_bind {A B : Type} (r r' : TRUN A) (f f' : A -> TRUN B) :
    le_run r r' -> (forall a, le_run (f a) (f' a)) -> le_run (TB r f) (TB r' f').
  Proof.
    intros H Hf. destruct r as [a|w]; cbn in H.
    - subst r'. exact (Hf a).
    - destruct H as [E|E]; subst; cbn; [left; reflexivity | right; reflexivity].
  Qed.

  Lemma le_pi_bind {A B : Type} (r r' : PRUN A) (f f' : A -> PRUN B) :
    le_pi r r' -> (forall a, le_pi (f a) (f' a)) -> le_pi (PB r f) (PB r' f').
  Proof.
    intros H Hf. destruct r as [a|w]; cbn in H.
    - subst r'. exact (Hf a).
    - destruct H as [E|E]; subst; cbn; [left; reflexivity | right; reflexivity].
  Qed.

  Lemma le_of_pi {A : Type} (r r' : PRUN A) : le_pi r r' ->
    le_run (Spec.eval_tydom.td_of_pi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls r)
           (Spec.eval_tydom.td_of_pi V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls r').
  Proof.
    destruct r as [a|w]; cbn; intro H.
    - subst r'. reflexivity.
    - destruct H as [E|E]; subst; cbn; [left; reflexivity | right; reflexivity].
  Qed.

  Lemma rounds_le dp syms : forall n m vs, n <= m -> le_pi (PR dp syms n vs) (PR dp syms m vs).
  Proof.
    induction n as [|n IH]; intros m vs Hnm.
    - cbn. left. reflexivity.
    - destruct m as [|m]; [exfalso; inversion Hnm|].
      cbn [Spec.pi_inst.pi_rounds].
      apply le_pi_bind; [apply le_pi_refl|].
      intros [vs1 c1]. cbn. destruct c1.
      + apply IH. apply le_S_n. exact Hnm.
      + reflexivity.
  Qed.

  Lemma values_le fuel1 fuel2 Q T A q : fuel1 <= fuel2 -> le_pi (TV fuel1 Q T A q) (TV fuel2 Q T A q).
  Proof.
    intro H. unfold Spec.eval_tydom.td_values.
    apply le_pi_bind; [apply le_pi_refl|].
    intro vs. apply rounds_le. exact H.
  Qed.

  Lemma gv_le fuel1 fuel2 Q T A q st : fuel1 <= fuel2 ->
    le_run (Spec.eval_tydom.td_get_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel1 Q T A q st)
      (Spec.eval_tydom.td_get_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel2 Q T A q st).
  Proof.
    intro H. unfold Spec.eval_tydom.td_get_values. destruct st.
    - cbn. reflexivity.
    - apply le_of_pi. apply values_le. exact H.
  Qed.

  Lemma loop_le fuel1 fuel2 Q T A q b : fuel1 <= fuel2 ->
    forall plan done st tuples, le_run (TL fuel1 Q T A q b plan done st tuples) (TL fuel2 Q T A q b plan done st tuples).
  Proof.
    intro Hf.
    induction plan as [|[v [en|tyv]] plan IH]; intros done st tuples.
    - cbn [Spec.eval_tydom.td_loop]. reflexivity.
    - cbn [Spec.eval_tydom.td_loop].
      apply le_bind; [apply le_run_refl|]. intro ts. apply IH.
    - destruct tuples as [|r rs].
      + cbn [Spec.eval_tydom.td_loop]. apply IH.
      + cbn [Spec.eval_tydom.td_loop].
        apply le_bind; [apply gv_le; exact Hf|]. intro vs.
        apply le_bind; [apply le_run_refl|]. intro us.
        apply le_bind; [apply le_run_refl|]. intro ts.
        apply IH.
  Qed.

  Lemma ens_le fuel1 fuel2 Q T A q : fuel1 <= fuel2 ->
    forall es st, le_run (TE fuel1 Q T A q es st) (TE fuel2 Q T A q es st).
  Proof.
    intro Hf. induction es as [|e es IH]; intro st.
    - cbn [Spec.eval_tydom.td_ens_from]. reflexivity.
    - cbn [Spec.eval_tydom.td_ens_from].
      apply le_bind; [apply le_run_refl|]. intro b.
      apply le_bind.
      + unfold Spec.eval_tydom.td_block.
        apply le_bind; [apply loop_le; exact Hf|]. intro p. apply le_run_refl.
      + intro p. apply le_bind; [apply IH|]. intro p'. apply le_run_refl.
  Qed.

  Lemma eval_le fuel1 fuel2 Q T A q : fuel1 <= fuel2 -> le_run (EV fuel1 Q T A q) (EV fuel2 Q T A q).
  Proof.
    intro Hf. unfold Spec.eval_tydom.eval_tydom.
    apply le_bind; [apply ens_le; exact Hf|]. intro p. apply le_run_refl.
  Qed.

  (* ================= the listing: invariants of the passes ================= *)
  Local Notation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Notation valsT := (list (Ty * list tmI)).
  Local Notation LK := (Spec.base_saturate.key_lookup Ty_eq_dec).
  Local Notation QF := (Spec.base_decide.question_fn V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation SEEN q := (Spec.pi_inst.pi_seen V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls (Spec.base_decide.built_ok q)).
  Local Notation ADDALL q := (Spec.pi_inst.pi_add_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls (Spec.base_decide.built_ok q)).
  Local Notation ADDTO q := (Spec.pi_inst.pi_add_to V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec (Spec.base_decide.built_ok q)).
  Local Notation ROUND q := (Spec.pi_inst.pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec (Spec.base_decide.built_ok q)).
  Local Notation ROUNDS q := (Spec.pi_inst.pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec (Spec.base_decide.built_ok q)).
  Local Notation VSET := (Spec.pi_inst.pi_vals_set V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec).
  Local Notation PMAP := (Spec.pi_inst.pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

  Lemma pb_ok {A B : Type} (r : PRUN A) (f : A -> PRUN B) (b : B) :
    PB r f = pi_ok b -> exists a, r = pi_ok a /\ f a = pi_ok b.
  Proof.
    unfold Spec.pi_inst.pi_bind. destruct r as [a|w].
    - intro H. exists a. split; [reflexivity | exact H].
    - intro H. discriminate H.
  Qed.

  Lemma pmap_in {A B : Type} (f : A -> PRUN B) (l : list A) (bs : list B) :
    PMAP f l = pi_ok bs -> forall a, In a l -> exists b, f a = pi_ok b /\ In b bs.
  Proof.
    revert bs. induction l as [|x l IH]; intros bs H a Ha.
    - destruct Ha.
    - cbn [Spec.pi_inst.pi_map] in H.
      destruct (f x) as [b|w] eqn:Ex; [|discriminate H].
      destruct (PMAP f l) as [bs'|w] eqn:El; [|discriminate H].
      injection H as <-.
      destruct Ha as [<-|Ha].
      + exists b. split; [exact Ex | left; reflexivity].
      + destruct (IH _ eq_refl a Ha) as [b' [Hb Hin]].
        exists b'. split; [exact Hb | right; exact Hin].
  Qed.

  Definition NE (q : QF) (L e : list tmI) : Prop :=
    forall k u, nth_error e k = Some u ->
      forall v, In v (L ++ firstn k e) -> q [] u v = d_not_equal.

  Lemma ne_nil q L : NE q L [].
  Proof. intros k u H. destruct k; discriminate H. Qed.

  Lemma firstn_app_len (A : Type) (a b : list A) : firstn (List.length a) ((a ++ b)%list) = a.
  Proof.
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r.
  Qed.

  Lemma ne_app q L e1 e2 : NE q L e1 -> NE q (L ++ e1) e2 -> NE q L (e1 ++ e2).
  Proof.
    intros H1 H2 k u Hk v Hv.
    destruct (Nat.lt_ge_cases k (List.length e1)) as [Hl|Hl].
    - rewrite nth_error_app1 in Hk by exact Hl.
      rewrite firstn_app in Hv.
      replace (k - List.length e1) with 0 in Hv by lia.
      cbn [firstn] in Hv. rewrite app_nil_r in Hv.
      exact (H1 k u Hk v Hv).
    - rewrite nth_error_app2 in Hk by exact Hl.
      rewrite firstn_app, (firstn_all2 (n := k)) in Hv by exact Hl.
      apply (H2 (k - List.length e1) u Hk v).
      rewrite <- app_assoc. exact Hv.
  Qed.

  Lemma seen_true q u : forall l, SEEN q u l = pi_ok true -> exists v, In v l /\ q [] u v = d_equal.
  Proof.
    induction l as [|a l IH]; intro H.
    - cbn in H. discriminate H.
    - cbn [Spec.pi_inst.pi_seen Spec.base_decide.ask] in H.
      destruct (q [] u a) eqn:E; try discriminate H.
      + exists a. split; [left; reflexivity | exact E].
      + destruct (IH H) as [v [Hv Ev]]. exists v. split; [right; exact Hv | exact Ev].
  Qed.

  Lemma seen_false q u : forall l, SEEN q u l = pi_ok false -> forall v, In v l -> q [] u v = d_not_equal.
  Proof.
    induction l as [|a l IH]; intros H v Hv.
    - destruct Hv.
    - cbn [Spec.pi_inst.pi_seen Spec.base_decide.ask] in H.
      destruct (q [] u a) eqn:E; try discriminate H.
      destruct Hv as [<-|Hv]; [exact E | exact (IH H _ Hv)].
  Qed.

  Lemma add_all_spec q us : forall l c l' c',
    ADDALL q us l c = pi_ok (l', c') ->
    exists e, l' = l ++ e /\ NE q l e /\
      (c' = false -> c = false /\ e = [] /\
         forall u, In u us -> exists v, In v l /\ q [] u v = d_equal).
  Proof.
    induction us as [|u us IH]; intros l c l' c' H.
    - cbn in H. injection H as <- <-. exists []. split; [symmetry; apply app_nil_r|].
      split; [apply ne_nil|]. intro. repeat split; auto. intros u Hu. destruct Hu.
    - cbn [Spec.pi_inst.pi_add_all] in H.
      apply pb_ok in H as [seen [Hs H]]. cbv beta in H.
      destruct seen.
      + destruct (IH _ _ _ _ H) as [e [E [N C]]].
        exists e. split; [exact E|]. split; [exact N|].
        intro Hc. destruct (C Hc) as [Hc0 [He Hall]]. repeat split; auto.
        intros u0 [<-|Hu0].
        * exact (seen_true q _ _ Hs).
        * exact (Hall _ Hu0).
      + destruct (IH _ _ _ _ H) as [e [E [N C]]].
        exists (u :: e). split; [rewrite E, <- app_assoc; reflexivity|].
        split.
        * intros k u0 Hk v Hv. destruct k as [|k].
          -- cbn in Hk. injection Hk as <-. cbn in Hv. rewrite app_nil_r in Hv.
             exact (seen_false q _ _ Hs _ Hv).
          -- cbn in Hk. cbn [firstn] in Hv.
             apply (N k u0 Hk v). rewrite <- app_assoc. exact Hv.
        * intro Hc. destruct (C Hc) as [Hc0 _]. discriminate Hc0.
  Qed.

  Lemma lk_vset k ty l (vs : valsT) :
    LK k (VSET ty l vs) = match LK k vs with None => None | Some x => Some (if Ty_eq_dec k ty then l else x) end.
  Proof.
    induction vs as [|[k0 x0] vs IH].
    - reflexivity.
    - unfold Spec.pi_inst.pi_vals_set in *. cbn [map fst snd Spec.base_saturate.key_lookup].
      destruct (Ty_eq_dec k0 ty) as [E0|N0]; cbn [fst snd Spec.base_saturate.key_lookup];
        destruct (Ty_eq_dec k k0) as [Ek|Nk]; cbn [fst snd]; try reflexivity.
      + subst. destruct (Ty_eq_dec ty ty); [reflexivity | contradiction].
      + exact IH.
      + subst. destruct (Ty_eq_dec k0 ty); [contradiction | reflexivity].
      + exact IH.
  Qed.

  Lemma add_to_spec q ty us vs vs' c' :
    ADDTO q ty us vs = pi_ok (vs', c') ->
    exists l e, LK ty vs = Some l /\ vs' = VSET ty (l ++ e) vs /\ NE q l e /\
      (c' = false -> e = [] /\ forall u, In u us -> exists v, In v l /\ q [] u v = d_equal).
  Proof.
    intro H. unfold Spec.pi_inst.pi_add_to in H.
    apply pb_ok in H as [l [Hl H]]. cbv beta in H.
    apply pb_ok in H as [[l2 c2] [Hc H]]. cbv beta in H.
    injection H as <- <-.
    unfold Spec.pi_inst.pi_vals_get in Hl.
    destruct (LK ty vs) as [l0|] eqn:K; [|discriminate Hl].
    injection Hl as E0. subst l.
    destruct (add_all_spec q _ _ _ _ _ Hc) as [e [E [N C]]].
    exists l0, e. split; [reflexivity|]. split; [rewrite E; reflexivity|]. split; [exact N|].
    intro Hc'. destruct (C Hc') as [_ [He Hall]]. split; assumption.
  Qed.

  Definition Ext (q : QF) (vs vs' : valsT) : Prop :=
    forall k, (forall L, LK k vs = Some L -> exists e, LK k vs' = Some (L ++ e) /\ NE q L e)
      /\ (LK k vs = None -> LK k vs' = None).

  Lemma ext_refl q vs : Ext q vs vs.
  Proof.
    intro k. split; [|auto].
    intros L H. exists []. split; [rewrite app_nil_r; exact H | apply ne_nil].
  Qed.

  Lemma ext_trans q a b c : Ext q a b -> Ext q b c -> Ext q a c.
  Proof.
    intros H1 H2 k. split.
    - intros L HL. destruct (proj1 (H1 k) L HL) as [e1 [Hb N1]].
      destruct (proj1 (H2 k) _ Hb) as [e2 [Hc N2]].
      exists (e1 ++ e2). split.
      + rewrite app_assoc. exact Hc.
      + exact (ne_app _ _ _ _ N1 N2).
    - intro H. exact (proj2 (H2 k) (proj2 (H1 k) H)).
  Qed.

  Lemma ext_add_to q ty us vs vs' c' : ADDTO q ty us vs = pi_ok (vs', c') -> Ext q vs vs'.
  Proof.
    intro H. destruct (add_to_spec _ _ _ _ _ _ H) as [l [e [K [-> [N _]]]]].
    intro k. split.
    - intros L HL. rewrite lk_vset, HL.
      destruct (Ty_eq_dec k ty) as [->|Nk].
      + rewrite K in HL. injection HL as <-. exists e. split; [reflexivity | exact N].
      + exists []. split; [rewrite app_nil_r; reflexivity | apply ne_nil].
    - intro HL. rewrite lk_vset, HL. reflexivity.
  Qed.

  Lemma round_ext q syms : forall vs ch vs' c', ROUND q syms vs ch = pi_ok (vs', c') -> Ext q vs vs'.
  Proof.
    induction syms as [|[f [args ty]] syms IH]; intros vs ch vs' c' H.
    - cbn in H. injection H as <- _. apply ext_refl.
    - cbn [Spec.pi_inst.pi_round] in H.
      apply pb_ok in H as [ls [_ H]]. cbv beta in H.
      apply pb_ok in H as [[vs1 c1] [Ha H]]. cbv beta in H.
      exact (ext_trans _ _ _ _ (ext_add_to _ _ _ _ _ _ Ha) (IH _ _ _ _ H)).
  Qed.

  Lemma rounds_ext q syms : forall n vs vs', ROUNDS q syms n vs = pi_ok vs' -> Ext q vs vs'.
  Proof.
    induction n as [|n IH]; intros vs vs' H.
    - cbn in H. discriminate H.
    - cbn [Spec.pi_inst.pi_rounds] in H.
      apply pb_ok in H as [[vs1 c1] [Ha H]]. cbv beta in H.
      pose proof (round_ext _ _ _ _ _ _ Ha) as E1.
      destruct c1; cbn in H.
      + exact (ext_trans _ _ _ _ E1 (IH _ _ H)).
      + injection H as <-. exact E1.
  Qed.

  (* ---- closure ---- *)
  Definition Clos (q : QF) (syms : list (Sym * (list Ty * Ty))) (vs : valsT) : Prop :=
    forall f args ty, In (f, (args, ty)) syms ->
    forall us, Forall2 (fun a u => exists l, LK a vs = Some l /\ In u l) args us ->
    exists l, LK ty vs = Some l /\ exists v, In v l /\ q [] (t_sym f us) v = d_equal.

  Lemma clos_transport q syms vs vs' :
    (forall k, LK k vs' = LK k vs) -> Clos q syms vs -> Clos q syms vs'.
  Proof.
    intros E C f args ty Hin us HF.
    assert (HF' : Forall2 (fun a u => exists l, LK a vs = Some l /\ In u l) args us).
    { eapply Forall2_impl; [|exact HF]. intros a u [l [Hl Hu]]. exists l. rewrite <- E. split; assumption. }
    destruct (C _ _ _ Hin _ HF') as [l [Hl Hr]]. exists l. rewrite E. split; assumption.
  Qed.

  Lemma lk_vset_same ty l (vs : valsT) :
    LK ty vs = Some l -> forall k, LK k (VSET ty l vs) = LK k vs.
  Proof.
    intros K k. rewrite lk_vset. destruct (LK k vs) as [x|] eqn:Kx; [|reflexivity].
    destruct (Ty_eq_dec k ty) as [->|N]; [|reflexivity].
    rewrite K in Kx. injection Kx as <-. reflexivity.
  Qed.

  Lemma map_get_forall2 (vs : valsT) : forall args ls,
    PMAP (fun a => Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec a vs) args = pi_ok ls ->
    Forall2 (fun a l => LK a vs = Some l) args ls.
  Proof.
    induction args as [|a args IH]; intros ls H.
    - cbn in H. injection H as <-. constructor.
    - cbn [Spec.pi_inst.pi_map] in H.
      destruct (Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec a vs) as [b|w] eqn:Eb; [|discriminate H].
      destruct (PMAP (fun a => Spec.pi_inst.pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec a vs) args) as [bs|w] eqn:El; [|discriminate H].
      injection H as <-. constructor.
      + unfold Spec.pi_inst.pi_vals_get in Eb. destruct (LK a vs) as [x|]; [|discriminate Eb].
        injection Eb as <-. reflexivity.
      + exact (IH _ eq_refl).
  Qed.

  Lemma prod_in (vs : valsT) : forall args ls us,
    Forall2 (fun a l => LK a vs = Some l) args ls ->
    Forall2 (fun a u => exists l, LK a vs = Some l /\ In u l) args us ->
    In us (Spec.pi_inst.pi_prod V Ty Sym Fk1 Att1 Gen Sk Obj ls).
  Proof.
    induction args as [|a args IH]; intros ls us H1 H2.
    - inversion H1; inversion H2; subst. cbn. left. reflexivity.
    - inversion H1 as [|a' l ar ls' Hl H1' E1 E2]; subst.
      inversion H2 as [|a' u ar us' [l' [Hl' Hu]] H2' E3 E4]; subst.
      rewrite Hl in Hl'. injection Hl' as <-.
      cbn [Spec.pi_inst.pi_prod]. apply in_flat_map. exists u. split; [exact Hu|].
      apply in_map_iff. exists us'. split; [reflexivity | exact (IH _ _ H1' H2')].
  Qed.

  Lemma round_clos q syms : forall vs ch vs' c',
    ROUND q syms vs ch = pi_ok (vs', c') -> c' = false ->
    ch = false /\ (forall k, LK k vs' = LK k vs) /\ Clos q syms vs.
  Proof.
    induction syms as [|[f [args ty]] syms IH]; intros vs ch vs' c' H Hc.
    - cbn in H. injection H as E1 E2. subst.
      split; [first [reflexivity | assumption]|]. split; [intro; reflexivity|].
      intros f args ty Hin. destruct Hin.
    - cbn [Spec.pi_inst.pi_round] in H.
      apply pb_ok in H as [ls [Hls H]]. cbv beta in H.
      apply pb_ok in H as [[vs1 c1] [Ha H]]. cbv beta in H.
      destruct (IH _ _ _ _ H Hc) as [Hch [E1 C1]].
      apply Bool.orb_false_iff in Hch as [Hch Hc1].
      cbn [fst snd] in *.
      destruct (add_to_spec _ _ _ _ _ _ Ha) as [l [e [K [-> [N Cl]]]]].
      destruct (Cl Hc1) as [He Hall]. subst e. rewrite app_nil_r in *.
      pose proof (lk_vset_same _ _ _ K) as Es.
      repeat split.
      + exact Hch.
      + intro k. rewrite E1. apply Es.
      + intros f0 args0 ty0 Hin us HF. destruct Hin as [Hin|Hin].
        * injection Hin as <- <- <-.
          pose proof (prod_in vs _ _ _ (map_get_forall2 _ _ _ Hls) HF) as Hp.
          exists l. split; [exact K|].
          apply Hall. apply in_map_iff. exists us. split; [reflexivity | exact Hp].
        * exact (clos_transport _ _ _ _ (fun k => eq_sym (Es k)) C1 _ _ _ Hin _ HF).
  Qed.

  Lemma rounds_clos q syms : forall n vs vs',
    ROUNDS q syms n vs = pi_ok vs' -> Clos q syms vs'.
  Proof.
    induction n as [|n IH]; intros vs vs' H.
    - cbn in H. discriminate H.
    - cbn [Spec.pi_inst.pi_rounds] in H.
      apply pb_ok in H as [[vs1 c1] [Ha H]]. cbv beta in H.
      destruct c1; cbn in H.
      + exact (IH _ _ H).
      + injection H as <-.
        destruct (round_clos _ _ _ _ _ _ Ha eq_refl) as [_ [E C]].
        exact (clos_transport _ _ _ _ (fun k => E k) C ).
  Qed.

  (* ---- the seeds ---- *)
  Local Notation SO := (Spec.eval_tydom.td_seed_one V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation SA := (Spec.eval_tydom.td_seed_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation TSEEDED := (Spec.eval_tydom.td_seeded V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Definition Nd (vs : valsT) : Prop := forall k L, LK k vs = Some L -> NoDup L.
  Definition Mem (vs vs' : valsT) : Prop :=
    forall k L, LK k vs = Some L -> exists L', LK k vs' = Some L' /\ incl L L'.

  Lemma mem_refl vs : Mem vs vs.
  Proof. intros k L H. exists L. split; [exact H | apply incl_refl]. Qed.

  Lemma mem_trans a b c : Mem a b -> Mem b c -> Mem a c.
  Proof.
    intros H1 H2 k L HL. destruct (H1 _ _ HL) as [L1 [K1 I1]].
    destruct (H2 _ _ K1) as [L2 [K2 I2]]. exists L2. split; [exact K2|].
    intros x Hx. apply I2, I1, Hx.
  Qed.

  Lemma ext_mem q a b : Ext q a b -> Mem a b.
  Proof.
    intros H k L HL. destruct (proj1 (H k) _ HL) as [e [K _]].
    exists (L ++ e). split; [exact K|]. intros x Hx. apply in_or_app. left. exact Hx.
  Qed.

  Lemma nodup_snoc (l : list tmI) u : NoDup l -> ~ In u l -> NoDup (l ++ [u]).
  Proof.
    induction l as [|a l IH]; intros H N.
    - cbn. constructor; [intro X; destruct X | constructor].
    - inversion H as [|a' l' Ha Hl]; subst. cbn. constructor.
      + intro X. apply in_app_iff in X. destruct X as [X|[X|X]].
        * exact (Ha X).
        * apply N. left. symmetry. exact X.
        * destruct X.
      + apply IH; [exact Hl|]. intro X. apply N. right. exact X.
  Qed.

  Lemma seed_one_spec ty u vs vs' :
    SO ty u vs = pi_ok vs' -> Nd vs ->
    Nd vs' /\ Mem vs vs' /\ exists L, LK ty vs' = Some L /\ In u L.
  Proof.
    intros H Hn. unfold Spec.eval_tydom.td_seed_one in H.
    apply pb_ok in H as [l [Hl H]]. cbv beta in H.
    unfold Spec.pi_inst.pi_vals_get in Hl.
    destruct (LK ty vs) as [l0|] eqn:K; [|discriminate Hl].
    injection Hl as E0. subst l.
    pose proof (term_eqb_correct_proof V Ty Sym Fk1 Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec) as Hc.
    destruct (existsb _ l0) eqn:Ex.
    - injection H as <-. apply existsb_exists in Ex as [v [Hv Ht]].
      apply Hc in Ht. subst v.
      repeat split.
      + exact Hn.
      + apply mem_refl.
      + exists l0. split; [exact K | exact Hv].
    - injection H as <-.
      assert (Hnin : ~ In u l0).
      { intro X. assert (existsb (fun v => term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec u v) l0 = true) as Y.
        { apply existsb_exists. exists u. split; [exact X|]. apply Hc. reflexivity. }
        congruence. }
      change (Spec.eval_tydom.td_vals_set V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec ty (l0 ++ [u]) vs)
        with (VSET ty (l0 ++ [u]) vs).
      repeat split.
      + intros k L HL. rewrite lk_vset in HL.
        destruct (LK k vs) as [x|] eqn:Kx; [|discriminate HL].
        destruct (Ty_eq_dec k ty) as [->|N]; injection HL as <-.
        * rewrite K in Kx. injection Kx as <-. apply nodup_snoc; [exact (Hn _ _ K) | exact Hnin].
        * exact (Hn _ _ Kx).
      + intros k L HL. rewrite lk_vset. rewrite HL.
        destruct (Ty_eq_dec k ty) as [->|N].
        * rewrite K in HL. injection HL as <-. exists (l0 ++ [u]). split; [reflexivity|].
          intros x Hx. apply in_or_app. left. exact Hx.
        * exists L. split; [reflexivity | apply incl_refl].
      + rewrite lk_vset, K. destruct (Ty_eq_dec ty ty) as [_|N]; [|contradiction].
        exists (l0 ++ [u]). split; [reflexivity|]. apply in_or_app. right. left. reflexivity.
  Qed.

  Lemma seed_all_spec : forall us vs vs',
    SA us vs = pi_ok vs' -> Nd vs ->
    Nd vs' /\ Mem vs vs' /\ forall ty u, In (ty, u) us -> exists L, LK ty vs' = Some L /\ In u L.
  Proof.
    induction us as [|[ty0 u0] us IH]; intros vs vs' H Hn.
    - cbn in H. injection H as <-. repeat split; [exact Hn | apply mem_refl | intros ty u X; destruct X].
    - cbn [Spec.eval_tydom.td_seed_all] in H.
      apply pb_ok in H as [vs1 [H1 H2]]. cbv beta in H2.
      destruct (seed_one_spec _ _ _ _ H1 Hn) as [N1 [M1 [L1 [K1 I1]]]].
      destruct (IH _ _ H2 N1) as [N2 [M2 P2]].
      repeat split.
      + exact N2.
      + exact (mem_trans _ _ _ M1 M2).
      + intros ty u [E|X].
        * injection E as <- <-.
          destruct (M2 _ _ K1) as [L2 [K2 I2]]. exists L2. split; [exact K2 | apply I2; exact I1].
        * exact (P2 _ _ X).
  Qed.

  Lemma java_all_in : forall js l,
    Spec.eval_tydom.td_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls cls_enum js = pi_ok l ->
    forall ty c os o, In (ty, c) js -> cls_enum c = Some os -> In o os -> In (o, ty) l.
  Proof.
    induction js as [|[ty' c'] js IH]; intros l H ty c os o Hin Hc Ho.
    - destruct Hin.
    - cbn [Spec.eval_tydom.td_java_all] in H.
      destruct (cls_enum c') as [os'|] eqn:E; [|discriminate H].
      apply pb_ok in H as [rest [Hr H]]. cbv beta in H. injection H as <-.
      apply in_or_app. destruct Hin as [Hin|Hin].
      + injection Hin as <- <-. rewrite E in Hc. injection Hc as <-. left.
        apply in_map_iff. exists o. split; [reflexivity | exact Ho].
      + right. exact (IH _ Hr ty c os o Hin Hc Ho).
  Qed.


  Lemma seed_terms_in T A us :
    Spec.eval_tydom.td_seed_terms V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum T A = pi_ok us ->
    (forall ty c os o, In (ty, c) java_tys -> cls_enum c = Some os -> In o os -> In (ty, t_obj o ty) us)
    /\ (forall s ty, In (inl s, ty) (talg_sks A) -> In (ty, t_sk s) us)
    /\ (forall x a ty u, In (inr (x, a), ty) (talg_sks A) -> Spec.base_saturate.sat_repr T x = Some u ->
          In (ty, t_att a u) us).
  Proof.
    intro H. unfold Spec.eval_tydom.td_seed_terms in H.
    apply pb_ok in H as [js [Hj H]]. cbv beta in H.
    apply pb_ok in H as [gs [Hg H]]. cbv beta in H. injection H as <-.
    repeat split.
    - intros ty c os o Hin Hc Ho. apply in_or_app. left.
      apply in_map_iff. exists (o, ty). split; [reflexivity|].
      exact (java_all_in _ _ Hj ty c os o Hin Hc Ho).
    - intros s ty Hin. apply in_or_app. right.
      destruct (pmap_in _ _ _ Hg (inl s, ty) Hin) as [b [Hb Hbin]].
      cbn [fst snd] in Hb. cbn [Spec.pi_inst.pi_talg_value Spec.pi_inst.pi_bind] in Hb.
      injection Hb as <-. exact Hbin.
    - intros x a ty u Hin Hr. apply in_or_app. right.
      destruct (pmap_in _ _ _ Hg (inr (x, a), ty) Hin) as [b [Hb Hbin]].
      cbn [fst snd] in Hb. cbn [Spec.pi_inst.pi_talg_value] in Hb.
      rewrite Hr in Hb. cbn [Spec.pi_inst.pi_bind] in Hb.
      injection Hb as <-. exact Hbin.
  Qed.

  Lemma init_nd (tys : list Ty) : Nd (map (fun ty => (ty, @nil tmI)) tys).
  Proof.
    induction tys as [|t tys IH]; intros k L H.
    - cbn in H. discriminate H.
    - cbn [map Spec.base_saturate.key_lookup] in H.
      destruct (Ty_eq_dec k t) as [_|N].
      + injection H as <-. constructor.
      + exact (IH _ _ H).
  Qed.

  Lemma seeded_props Q T A ss :
    TSEEDED Q T A = pi_ok ss ->
    Nd ss /\
    (forall ty c os o, In (ty, c) java_tys -> cls_enum c = Some os -> In o os ->
       exists L, LK ty ss = Some L /\ In (t_obj o ty) L)
    /\ (forall s ty, In (inl s, ty) (talg_sks A) -> exists L, LK ty ss = Some L /\ In (t_sk s) L)
    /\ (forall x a ty u, In (inr (x, a), ty) (talg_sks A) -> Spec.base_saturate.sat_repr T x = Some u ->
          exists L, LK ty ss = Some L /\ In (t_att a u) L).
  Proof.
    intro H. unfold Spec.eval_tydom.td_seeded in H.
    apply pb_ok in H as [us [Hus H]]. cbv beta in H.
    destruct (seed_all_spec _ _ _ H (init_nd _)) as [N [_ P]].
    destruct (seed_terms_in _ _ _ Hus) as [J [S R]].
    repeat split.
    - exact N.
    - intros ty c os o Hin Hc Ho. exact (P _ _ (J ty c os o Hin Hc Ho)).
    - intros s ty Hin. exact (P _ _ (S s ty Hin)).
    - intros x a ty u Hin Hr. exact (P _ _ (R x a ty u Hin Hr)).
  Qed.

  Lemma eval_decomp fuel Q T A q out vs :
    EV fuel Q T A q = td_ok out -> tdo_values out = Some vs ->
    exists ss, TSEEDED Q T A = pi_ok ss /\
      ROUNDS q (Spec.eval_tydom.td_syms _ _ _ _ _ _ _ _ _ _ Sym_eq_dec Q) fuel ss = pi_ok vs.
  Proof.
    intros H Hv. pose proof (eval_listing _ _ _ _ _ _ _ H Hv) as HT.
    unfold Spec.eval_tydom.td_values in HT.
    apply pb_ok in HT as [ss [Hs HR]]. exists ss. split; assumption.
  Qed.

  Lemma values_closed_h fuel Q T A q out vs (f : Sym) (args : list Ty) (ty : Ty) (us : list tmI) :
    EV fuel Q T A q = td_ok out -> tdo_values out = Some vs ->
    In (f, (args, ty)) (Spec.base_saturate.first_keys Sym_eq_dec
          (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts (q_src Q))))) ->
    Forall2 (fun a u => exists l, LK a vs = Some l /\ In u l) args us ->
    (exists l, LK ty vs = Some l
          /\ (In (t_sym f us) l \/ exists v, In v l /\ q [] (t_sym f us) v = d_equal)).
  Proof.
    intros H Hv Hin HF. destruct (eval_decomp _ _ _ _ _ _ _ H Hv) as [ss [_ HR]].
    pose proof (rounds_clos _ _ _ _ _ HR) as C.
    destruct (C f args ty Hin us HF) as [l [K [v [Hv1 Hv2]]]].
    exists l. split; [exact K|]. right. exists v. split; assumption.
  Qed.

  Lemma values_seeded_h fuel Q T A q out vs :
    EV fuel Q T A q = td_ok out -> tdo_values out = Some vs ->
    (forall ty c os o, In (ty, c) java_tys -> cls_enum c = Some os -> In o os ->
       (exists l, LK ty vs = Some l /\ In (t_obj o ty) l))
    /\ (forall s ty, In (inl s, ty) (talg_sks A) -> (exists l, LK ty vs = Some l /\ In (t_sk s) l))
    /\ (forall x a ty u, In (inr (x, a), ty) (talg_sks A) -> Spec.base_saturate.sat_repr T x = Some u ->
       (exists l, LK ty vs = Some l /\ In (t_att a u) l)).
  Proof.
    intros H Hv. destruct (eval_decomp _ _ _ _ _ _ _ H Hv) as [ss [Hs HR]].
    pose proof (ext_mem _ _ _ (rounds_ext _ _ _ _ _ HR)) as M.
    destruct (seeded_props _ _ _ _ Hs) as [_ [J [S R]]].
    repeat split.
    - intros ty c os o Hin Hc Ho. destruct (J _ _ _ _ Hin Hc Ho) as [L [K I]].
      destruct (M _ _ K) as [L' [K' I']]. exists L'. split; [exact K' | apply I'; exact I].
    - intros s ty Hin. destruct (S _ _ Hin) as [L [K I]].
      destruct (M _ _ K) as [L' [K' I']]. exists L'. split; [exact K' | apply I'; exact I].
    - intros x a ty u Hin Hr. destruct (R _ _ _ _ Hin Hr) as [L [K I]].
      destruct (M _ _ K) as [L' [K' I']]. exists L'. split; [exact K' | apply I'; exact I].
  Qed.

  Lemma values_distinct_h fuel Q T A q out vs ty (l : list tmI) :
    EV fuel Q T A q = td_ok out -> tdo_values out = Some vs -> LK ty vs = Some l ->
    exists ss seeds added,
      TSEEDED Q T A = pi_ok ss
      /\ LK ty ss = Some seeds
      /\ l = seeds ++ added
      /\ NoDup seeds
      /\ (forall pre u post v, added = pre ++ u :: post -> In v (seeds ++ pre) ->
            q [] u v = d_not_equal).
  Proof.
    intros H Hv Hl. destruct (eval_decomp _ _ _ _ _ _ _ H Hv) as [ss [Hs HR]].
    pose proof (rounds_ext _ _ _ _ _ HR) as E.
    destruct (seeded_props _ _ _ _ Hs) as [Nds _].
    destruct (LK ty ss) as [seeds|] eqn:K.
    - destruct (proj1 (E ty) _ K) as [e [K2 N]].
      rewrite Hl in K2. injection K2 as E0. subst l.
      exists ss, seeds, e. repeat split.
      + exact Hs.
      + exact K.
      + exact (Nds _ _ K).
      + intros pre u post v He Hin. subst e.
        apply (N (List.length pre) u).
        * rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
        * rewrite firstn_app_len. exact Hin.
    - exfalso. pose proof (proj2 (E ty) K) as K2. rewrite Hl in K2. discriminate K2.
  Qed.

  (* ================= agreement with eval_inst ================= *)
  Local Notation EVRUN := (eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Notation OFEV := (Spec.eval_tydom.td_of_ev V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation TMAP := (Spec.eval_tydom.td_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).
  Local Notation TT2 := (Spec.eval_tydom.td_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Notation ET2 := (Spec.eval_inst.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec).
  Local Notation EL := (Spec.eval_inst.ev_loop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec).
  Local Notation EB := (Spec.eval_inst.ev_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec).
  Local Notation TBLK := (Spec.eval_tydom.td_block V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation TFK := (Spec.eval_tydom.td_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec).
  Local Notation EFK := (Spec.eval_inst.eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec).

  Lemma ofev_bind {A B : Type} (r : EVRUN A) (f : A -> EVRUN B) :
    OFEV (ev_bind r f) = TB (OFEV r) (fun a => OFEV (f a)).
  Proof. destruct r; reflexivity. Qed.

  Lemma tb_assoc {A B C : Type} (r : TRUN A) (f : A -> TRUN B) (g : B -> TRUN C) :
    TB (TB r f) g = TB r (fun a => TB (f a) g).
  Proof. destruct r; reflexivity. Qed.

  Lemma tb_ret {A B : Type} (a : A) (f : A -> TRUN B) : TB (td_ok a) f = f a.
  Proof. reflexivity. Qed.

  Lemma tb_cong {A B : Type} (r r' : TRUN A) (f g : A -> TRUN B) :
    r = r' -> (forall a, f a = g a) -> TB r f = TB r' g.
  Proof. intros <- H. destruct r; cbn; [apply H | reflexivity]. Qed.

  Lemma tmap_ext {A B : Type} (f g : A -> TRUN B) (l : list A) :
    (forall a, In a l -> f a = g a) -> TMAP f l = TMAP g l.
  Proof.
    induction l as [|a l IH]; intro H; [reflexivity|].
    cbn [Spec.eval_tydom.td_map]. rewrite (H a (or_introl eq_refl)).
    rewrite IH by (intros x Hx; apply H; right; exact Hx). reflexivity.
  Qed.

  Lemma ofev_map {A B : Type} (f : A -> EVRUN B) (l : list A) :
    OFEV (ev_map f l) = TMAP (fun a => OFEV (f a)) l.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    cbn [ev_map Spec.eval_tydom.td_map]. rewrite <- IH.
    destruct (f a) as [b|w]; [|reflexivity].
    destruct (ev_map f l); reflexivity.
  Qed.

  Lemma trans2_none Q T A q r : forall t, TT2 Q T A q None r t = OFEV (ET2 T A r t).
  Proof.
    refine (term_induction_proof _ _ _ _ _ _ _ _
              (fun t => TT2 Q T A q None r t = OFEV (ET2 T A r t)) _ _ _ _ _ _ _).
    - intro x. reflexivity.
    - intros f args HF. cbn [Spec.eval_tydom.td_trans2 Spec.eval_inst.ev_trans2].
      match goal with
      | |- TB (?G args) _ = OFEV (ev_bind (?H args) _) =>
          assert (E : forall l, Forall (fun t => TT2 Q T A q None r t = OFEV (ET2 T A r t)) l ->
                        G l = OFEV (H l));
          [ intros l Hl; induction Hl as [|x l Hx Hl IH]; [reflexivity|];
            cbn [Spec.eval_tydom.td_trans2 Spec.eval_inst.ev_trans2];
            rewrite Hx; destruct (ET2 T A r x) as [[n|u']|w]; cbn [Spec.eval_tydom.td_of_ev ev_bind Spec.eval_tydom.td_bind];
            [reflexivity | rewrite IH; destruct (H l); reflexivity | reflexivity]
          | rewrite (E args HF); destruct (H args); reflexivity ]
      end.
    - intros a arg IH. cbn [Spec.eval_tydom.td_trans2 Spec.eval_inst.ev_trans2].
      rewrite IH. destruct (ET2 T A r arg) as [[n|u]|w]; reflexivity.
    - intros k arg IH. cbn [Spec.eval_tydom.td_trans2 Spec.eval_inst.ev_trans2].
      rewrite IH. destruct (ET2 T A r arg) as [[n|u]|w]; reflexivity.
    - intro g. reflexivity.
    - intro s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  Lemma loop_agree fuel Q T A q b : forall plan done tuples,
    qb_sks_of plan = [] ->
    TL fuel Q T A q b plan done None tuples
    = TB (OFEV (EL T q b plan done tuples)) (fun ts => td_ok (None, ts)).
  Proof.
    induction plan as [|[v [en|ty]] plan IH]; intros done tuples Hs.
    - reflexivity.
    - cbn [Spec.eval_tydom.td_loop Spec.eval_inst.ev_loop]. cbn [qb_sks_of] in Hs.
      rewrite ofev_bind, tb_assoc. apply tb_cong; [reflexivity|].
      intro ts. exact (IH _ _ Hs).
    - cbn [qb_sks_of] in Hs. discriminate Hs.
  Qed.

  Lemma block_agree fuel Q T A q e b : qb_sks_of (qb_from b) = [] ->
    TBLK fuel Q T A q e b None = TB (OFEV (EB T q e b)) (fun pr => td_ok (None, pr)).
  Proof.
    intro Hs. unfold Spec.eval_tydom.td_block, Spec.eval_inst.ev_block,
      Spec.eval_inst.ev_first_type_var.
    rewrite Hs. rewrite loop_agree by exact Hs.
    rewrite ofev_bind, !tb_assoc. apply tb_cong; [reflexivity|]. intro rs. reflexivity.
  Qed.

  Lemma ens_agree fuel Q T A q :
    (forall e b, q_block_of En2_eq_dec Q e = Some b -> qb_sks_of (qb_from b) = []) ->
    forall es, TE fuel Q T A q es None =
      TB (OFEV (ev_map (fun e =>
        ev_bind (ev_of_option (q_block_of En2_eq_dec Q e) (es_no_block e)) (fun b =>
          ev_bind (EB T q e b) (fun pr => ev_ok (e, pr)))) es))
        (fun l => td_ok (None, l)).
  Proof.
    intros Hb. induction es as [|e es IH]; [reflexivity|].
    cbn [Spec.eval_tydom.td_ens_from ev_map].
    destruct (q_block_of En2_eq_dec Q e) as [b|] eqn:Eb; [|reflexivity].
    cbn [ev_of_option ev_bind Spec.eval_tydom.td_of_ev].
    rewrite tb_ret.
    rewrite (block_agree fuel Q T A q e b (Hb e b Eb)).
    destruct (EB T q e b) as [pr|w]; [|reflexivity].
    cbn [ev_bind Spec.eval_tydom.td_of_ev]. rewrite !tb_ret. cbn [fst snd].
    rewrite IH. destruct (ev_map _ es); reflexivity.
  Qed.

  Lemma fk_agree Q T A q k r : TFK Q T A q None k r = OFEV (EFK Q T A k r).
  Proof.
    unfold Spec.eval_tydom.td_fk, Spec.eval_inst.eval_fk.
    destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [t|m]; [|reflexivity].
    rewrite ofev_bind. apply tb_cong; [reflexivity|]. intro ends.
    rewrite ofev_bind. apply tb_cong; [reflexivity|]. intro b2.
    rewrite ofev_bind, ofev_map. apply tb_cong; [|intro cells; reflexivity].
    apply tmap_ext. intros v _.
    rewrite ofev_bind. apply tb_cong; [reflexivity|]. intro u.
    rewrite ofev_bind, trans2_none. apply tb_cong; [reflexivity|]. intro c. reflexivity.
  Qed.

  Lemma agrees_h fuel Q T A q :
    (forall e b, q_block_of En2_eq_dec Q e = Some b -> qb_sks_of (qb_from b) = []) ->
    EV fuel Q T A q
    = match Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q with
      | ev_ok o => td_ok (mk_tydom_out o None)
      | ev_stop w => td_stop (td_eval w)
      end.
  Proof.
    intro Hb.
    transitivity (TB (OFEV (Spec.eval_inst.eval_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
              V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A q)) (fun o => td_ok (mk_tydom_out o None)));
      [|destruct (Spec.eval_inst.eval_inst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q T A q); reflexivity].
    unfold Spec.eval_tydom.eval_tydom, Spec.eval_inst.eval_inst.
    rewrite (ens_agree fuel Q T A q Hb). unfold Spec.eval_inst.ev_ens.
    rewrite ofev_bind, !tb_assoc. apply tb_cong; [reflexivity|]. intro ens.
    rewrite tb_ret. cbn [fst snd].
    rewrite ofev_bind, tb_assoc, ofev_map. apply tb_cong.
    - apply tmap_ext. intros r _. rewrite ofev_map. apply tmap_ext. intros k _.
      rewrite ofev_bind, fk_agree. apply tb_cong; [reflexivity|]. intro y. reflexivity.
    - intro fks. rewrite ofev_bind, tb_assoc, ofev_map. apply tb_cong.
      + apply tmap_ext. intros r _. rewrite ofev_map. apply tmap_ext. intros a _.
        rewrite ofev_bind. apply tb_cong; [reflexivity|]. intro v. reflexivity.
      + intro atts. reflexivity.
  Qed.

  (* ================= the cells of the answer ================= *)
  Local Notation ROW := (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj).
  Local Notation CELL := (eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj).

  (* The property of one cell, the listing being F. *)
  Definition CP (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (F : option valsT)
      (d : V * (En1 + Ty)) (c : V * CELL) : Prop :=
    fst c = fst d /\
    match snd d with
    | inl en => exists n, snd c = inl n /\ In n (sat_en En1_eq_dec T en)
    | inr ty => exists vs l u, F = Some vs /\ LK ty vs = Some l /\ snd c = inr u /\ In u l
    end.

  (* Once made, the listing does not change. *)
  Definition Mono (st st' : option valsT) : Prop := forall vs, st = Some vs -> st' = Some vs.

  Lemma cp_mono T st st' d c : Mono st st' -> CP T st d c -> CP T st' d c.
  Proof.
    intros M [H1 H2]. split; [exact H1|]. destruct (snd d) as [en|ty]; [exact H2|].
    destruct H2 as [vs [l [u [E R]]]]. exists vs, l, u. split; [exact (M _ E) | exact R].
  Qed.

  Lemma evmap_in_r {A B : Type} (f : A -> EVRUN B) : forall l bs,
    ev_map f l = ev_ok bs -> forall b, In b bs -> exists a, In a l /\ f a = ev_ok b.
  Proof.
    induction l as [|a l IH]; intros bs H b Hb.
    - cbn in H. injection H as <-. destruct Hb.
    - cbn [ev_map] in H. destruct (f a) as [b0|w] eqn:Ea; [|discriminate H].
      destruct (ev_map f l) as [bs'|w] eqn:El; [|discriminate H].
      injection H as <-. destruct Hb as [<-|Hb].
      + exists a. split; [left; reflexivity | exact Ea].
      + destruct (IH _ eq_refl b Hb) as [a' [Ha' E']].
        exists a'. split; [right; exact Ha' | exact E'].
  Qed.

  Lemma evb_ok {A B : Type} (r : EVRUN A) (f : A -> EVRUN B) b :
    ev_bind r f = ev_ok b -> exists a, r = ev_ok a /\ f a = ev_ok b.
  Proof.
    destruct r as [a|w]; cbn; intro H; [exists a; split; [reflexivity | exact H] | discriminate H].
  Qed.

  (* The shape of ev_extend and td_extend_vals: every new row is an old row
     with one new cell in front. *)
  Lemma ext_shape {X : Type} (mk : ROW -> X -> ROW) (chk : ROW -> EVRUN bool) (xs : list X)
      (tuples ts0 : list ROW) :
    ev_bind (ev_map (fun tuple =>
       ev_bind (ev_map (fun x => ev_bind (chk (mk tuple x)) (fun keep =>
                   ev_ok (if keep then [mk tuple x] else []))) xs)
         (fun ls => ev_ok (List.concat ls))) tuples)
      (fun ls => ev_ok (List.concat ls)) = ev_ok ts0 ->
    forall t', In t' ts0 -> exists t x, In t tuples /\ In x xs /\ t' = mk t x.
  Proof.
    intros H t' Ht'. apply evb_ok in H as [ls [Hm E]]. injection E as <-.
    apply in_concat in Ht' as [l1 [Hl1 Ht']].
    destruct (evmap_in_r _ _ _ Hm _ Hl1) as [t [Ht Ft]].
    apply evb_ok in Ft as [ls2 [Hm2 E2]]. injection E2 as <-.
    apply in_concat in Ht' as [l2 [Hl2 Ht']].
    destruct (evmap_in_r _ _ _ Hm2 _ Hl2) as [x [Hx Fx]].
    apply evb_ok in Fx as [keep [_ E3]]. injection E3 as <-.
    exists t, x. split; [exact Ht|]. split; [exact Hx|].
    destruct keep; [destruct Ht' as [<-|[]]; reflexivity | destruct Ht'].
  Qed.

  Lemma loop_cells fuel Q T A q b e : forall plan done st tuples st' ts pre,
    TL fuel Q T A q b plan done st tuples = td_ok (st', ts) ->
    (forall t, In t tuples -> er_en t = e /\ Forall2 (CP T st) pre (rev (er_cells t))) ->
    Mono st st' /\
    forall t, In t ts -> er_en t = e /\ Forall2 (CP T st') (pre ++ plan) (rev (er_cells t)).
  Proof.
    induction plan as [|[v [en|ty]] plan IH]; intros done st tuples st' ts pre H Inv.
    - cbn [Spec.eval_tydom.td_loop] in H. injection H as <- <-.
      split; [intros vs E; exact E|]. intros t Ht. rewrite app_nil_r. exact (Inv t Ht).
    - cbn [Spec.eval_tydom.td_loop] in H.
      apply tb_ok in H as [ts0 [H1 H2]].
      unfold Spec.eval_tydom.td_of_ev in H1.
      destruct (Spec.eval_inst.ev_extend V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                  V_eq_dec En1_eq_dec T q b (v :: done) v en tuples) as [ts1|w] eqn:Ex;
        [|discriminate H1].
      injection H1 as <-.
      pose proof (ext_shape (fun t x => mk_eval_row (er_en t) ((v, inl x) :: er_cells t))
          (fun r => Spec.eval_inst.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                      V_eq_dec T q r (v :: done) (qb_where b))
          (sat_en En1_eq_dec T en) tuples ts1 Ex) as S.
      destruct (IH _ _ _ _ _ (pre ++ [(v, inl en)]) H2) as [M R].
      + intros t' Ht'. destruct (S t' Ht') as [t [x [Ht [Hx ->]]]].
        destruct (Inv t Ht) as [Ee F]. cbn [er_en er_cells rev]. split; [exact Ee|].
        apply Forall2_app; [exact F|]. constructor; [|constructor].
        split; [reflexivity|]. exists x. split; [reflexivity | exact Hx].
      + split; [exact M|]. intros t Ht. rewrite <- app_assoc in R. exact (R t Ht).
    - destruct tuples as [|t0 rest].
      + cbn [Spec.eval_tydom.td_loop] in H.
        destruct (IH _ _ _ _ _ (pre ++ [(v, inr ty)]) H) as [M R]; [intros t []|].
        split; [exact M|]. intros t Ht. rewrite <- app_assoc in R. exact (R t Ht).
      + cbn [Spec.eval_tydom.td_loop] in H.
        apply tb_ok in H as [vs [Hg H]].
        apply tb_ok in H as [us [Hu H]].
        apply tb_ok in H as [ts1 [Hx H]].
        assert (Mv : Mono st (Some vs)).
        { intros vs0 E. subst st. cbn in Hg. injection Hg as <-. reflexivity. }
        assert (Lu : LK ty vs = Some us).
        { unfold Spec.eval_tydom.td_of_pi, Spec.pi_inst.pi_vals_get in Hu.
          destruct (LK ty vs); [injection Hu as <-; reflexivity | discriminate Hu]. }
        unfold Spec.eval_tydom.td_of_ev in Hx.
        destruct (Spec.eval_tydom.td_extend_vals V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    V_eq_dec T q b (v :: done) v us (t0 :: rest)) as [ts2|w] eqn:Ex;
          [|discriminate Hx].
        injection Hx as <-.
        pose proof (ext_shape (fun t x => mk_eval_row (er_en t) ((v, inr x) :: er_cells t))
          (fun r => Spec.eval_inst.ev_where V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                      V_eq_dec T q r (v :: done) (qb_where b))
          us (t0 :: rest) ts2 Ex) as S.
        destruct (IH _ _ _ _ _ (pre ++ [(v, inr ty)]) H) as [M R].
        * intros t' Ht'. destruct (S t' Ht') as [t [x [Ht [Hx ->]]]].
          destruct (Inv t Ht) as [Ee F]. cbn [er_en er_cells rev]. split; [exact Ee|].
          apply Forall2_app.
          -- exact (Forall2_impl _ (fun d c => cp_mono T _ _ d c Mv) F).
          -- constructor; [|constructor]. split; [reflexivity|].
             exists vs, us, x. exact (conj eq_refl (conj Lu (conj eq_refl Hx))).
        * split; [intros vs0 E; exact (M _ (Mv _ E))|].
          intros t Ht. rewrite <- app_assoc in R. exact (R t Ht).
  Qed.

  Lemma ens_cells fuel Q T A q : forall es st x st',
    TE fuel Q T A q es st = td_ok (st', x) ->
    Mono st st' /\
    forall e plan rows b r, In (e, (plan, rows)) x -> q_block_of En2_eq_dec Q e = Some b ->
      In r rows -> er_en r = e /\ Forall2 (CP T st') (qb_from b) (rev (er_cells r)).
  Proof.
    induction es as [|e0 es IH]; intros st x st' H.
    - cbn [Spec.eval_tydom.td_ens_from] in H. injection H as <- <-.
      split; [intros vs E; exact E | intros e plan rows b r []].
    - cbn [Spec.eval_tydom.td_ens_from] in H.
      apply tb_ok in H as [b0 [Hb0 H]].
      apply tb_ok in H as [p [Hp H]].
      apply tb_ok in H as [p' [Hp' H]].
      injection H as Est Ex.
      unfold Spec.eval_tydom.td_of_ev, ev_of_option in Hb0.
      destruct (q_block_of En2_eq_dec Q e0) as [b1|] eqn:Eb; [|discriminate Hb0].
      injection Hb0 as <-.
      unfold Spec.eval_tydom.td_block in Hp.
      apply tb_ok in Hp as [[st0 ts] [Hl Ep]]. cbn [fst snd] in Ep. injection Ep as <-.
      cbn [fst snd] in Hp'.
      destruct p' as [st1 x1]. cbn [fst snd] in Est, Ex. subst st' x.
      destruct (loop_cells fuel Q T A q b1 e0 _ _ _ _ _ _ [] Hl) as [M0 R0].
      { intros t [<-|[]]. split; [reflexivity | constructor]. }
      destruct (IH _ _ _ Hp') as [M1 R1].
      split; [intros vs E; exact (M1 _ (M0 _ E))|].
      intros e plan rows b r [E|Hin] Hb Hr.
      + injection E as <- <- <-. rewrite Eb in Hb. injection Hb as <-.
        destruct (R0 r Hr) as [Ee F]. split; [exact Ee|].
        exact (Forall2_impl _ (fun d c => cp_mono T _ _ d c M1) F).
      + exact (R1 _ _ _ _ _ Hin Hb Hr).
  Qed.

  Lemma cells_h fuel Q T A q out e plan rows b r :
    EV fuel Q T A q = td_ok out ->
    In (e, (plan, rows)) (evo_ens (tdo_eval out)) ->
    q_block_of En2_eq_dec Q e = Some b -> In r rows ->
    er_en r = e /\ Forall2 (CP T (tdo_values out)) (qb_from b) (rev (er_cells r)).
  Proof.
    intros H Hin Hb Hr. unfold Spec.eval_tydom.eval_tydom in H.
    apply tb_ok in H as [[st x] [Hp H]]. cbn [fst snd] in H.
    apply tb_ok in H as [fks [_ H]]. cbn beta in H.
    apply tb_ok in H as [atts [_ H]]. cbn beta in H.
    injection H as <-. cbn [tdo_eval tdo_values evo_ens] in *.
    exact (proj2 (ens_cells _ _ _ _ _ _ _ _ _ Hp) _ _ _ _ _ Hin Hb Hr).
  Qed.
End Helpers.

Theorem tydom_cannot_list_no_values_proof : Spec.eval_tydom.tydom_cannot_list_no_values.
Proof.
  unfold Spec.eval_tydom.tydom_cannot_list_no_values.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel out ty c.
  intros Hin Hc H.
  eapply eval_none; [exact Hin | exact Hc | exact H].
Qed.

Theorem tydom_values_are_listing_proof : Spec.eval_tydom.tydom_values_are_listing.
Proof.
  unfold Spec.eval_tydom.tydom_values_are_listing.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel out vs H Hv.
  eapply eval_listing; eassumption.
Qed.

Theorem tydom_fuel_answer_stable_proof : Spec.eval_tydom.tydom_fuel_answer_stable.
Proof.
  unfold Spec.eval_tydom.tydom_fuel_answer_stable.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q n m out Hnm H.
  pose proof (eval_le V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec n m Q T A q Hnm) as L.
  rewrite H in L. exact L.
Qed.

Theorem tydom_fuel_stop_stable_proof : Spec.eval_tydom.tydom_fuel_stop_stable.
Proof.
  unfold Spec.eval_tydom.tydom_fuel_stop_stable.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q n m w Hnm Hw H.
  pose proof (eval_le V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec n m Q T A q Hnm) as L.
  rewrite H in L. cbn in L. destruct L as [L|L]; [contradiction | exact L].
Qed.

Theorem tydom_values_closed_proof : Spec.eval_tydom.tydom_values_closed.
Proof.
  unfold Spec.eval_tydom.tydom_values_closed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel out vs f args ty us H Hv Hin HF.
  eapply values_closed_h; eassumption.
Qed.

Theorem tydom_values_seeded_proof : Spec.eval_tydom.tydom_values_seeded.
Proof.
  unfold Spec.eval_tydom.tydom_values_seeded.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel out vs H Hv.
  eapply values_seeded_h; eassumption.
Qed.

Theorem tydom_values_distinct_proof : Spec.eval_tydom.tydom_values_distinct.
Proof.
  unfold Spec.eval_tydom.tydom_values_distinct.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel out vs ty l H Hv Hl.
  eapply values_distinct_h; eassumption.
Qed.

Theorem tydom_agrees_eval_inst_proof : Spec.eval_tydom.tydom_agrees_eval_inst.
Proof.
  unfold Spec.eval_tydom.tydom_agrees_eval_inst.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel Hb.
  exact (agrees_h V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel Q T A q Hb).
Qed.

Theorem tydom_cells_listed_proof : Spec.eval_tydom.tydom_cells_listed.
Proof.
  unfold Spec.eval_tydom.tydom_cells_listed.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Q T A q fuel out e plan rows b r
    H Hin Hb Hr.
  exact (cells_h V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fuel Q T A q out e plan rows b r
    H Hin Hb Hr).
Qed.

Print Assumptions tydom_cells_listed_proof.
Print Assumptions tydom_agrees_eval_inst_proof.
Print Assumptions tydom_values_closed_proof.
Print Assumptions tydom_values_seeded_proof.
Print Assumptions tydom_values_distinct_proof.
Print Assumptions tydom_cannot_list_no_values_proof.
Print Assumptions tydom_fuel_answer_stable_proof.
Print Assumptions tydom_fuel_stop_stable_proof.
Print Assumptions tydom_values_are_listing_proof.
