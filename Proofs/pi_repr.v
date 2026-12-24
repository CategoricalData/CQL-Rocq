(* Proofs for piece pi-repr. Statements: Spec/pi_repr.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper lemmas sit above the proofs. The saturation facts used come from
   the proofs of base-saturate (Proofs/base_saturate.v). *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.pi_repr
  Proofs.base_saturate.

Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* ------------------------------------------------------------------ *)
(* Helpers.                                                             *)
(* ------------------------------------------------------------------ *)

Lemma pr_kl_cons (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (k k0 : K) (v0 : X) (l : list (K * X)) :
  key_lookup dec k ((k0, v0) :: l)
  = if dec k k0 then Some v0 else key_lookup dec k l.
Proof. reflexivity. Qed.

(* The first entry of a key is in the first-keys list. *)
Lemma pr_lookup_first (K X : Type) (dec : forall x y : K, {x = y} + {x <> y}) :
  forall (l : list (K * X)) (k : K) (v : X),
    key_lookup dec k l = Some v -> In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k0 v0] l IH]; intros k v H.
  - discriminate H.
  - rewrite pr_kl_cons in H. cbn [first_keys].
    destruct (dec k k0) as [E|N] eqn:Ed.
    + cbn in H. injection H as <-.
      subst k0. left. reflexivity.
    + cbn in H. right. apply filter_In. split.
      * apply IH. exact H.
      * cbn [fst]. rewrite Ed. reflexivity.
Qed.

(* The generator of repr_pres S g en is a generator of its collage, of
   entity en. *)
Lemma pr_gen_mem {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj) (g : Gen) (en : En) :
  In (g, en) (first_keys Gen_eq_dec
                (@col_gens V Ty En Sym Fk Att Gen Sk Obj
                   (inst_collage (@repr_pres V Ty En Sym Fk Att Gen Sk Obj S g en)))).
Proof.
  cbn [inst_collage sch_collage col_gens repr_pres inst_gens inst_sch
       first_keys].
  left. reflexivity.
Qed.

(* Repr result when it is rr_ok: the entity is in S and saturation
   finished with T. *)
Lemma pr_ok_sat {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
    (g : Gen) (en : En) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok T ->
  In en (sch_ens S) /\
  saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (repr_pres S g en)
  = run_ok T.
Proof.
  intro H. unfold repr_tables in H.
  destruct (in_dec En_eq_dec en (sch_ens S)) as [Hin|Hn] eqn:Ein.
  - split; [exact Hin|].
    destruct (saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel
                (repr_pres S g en)) as [T'|w] eqn:Es.
    + cbn in H. injection H as <-. reflexivity.
    + cbn in H. discriminate H.
  - cbn in H. discriminate H.
Qed.

(* Walking a path of foreign keys in the tables: from a row of entity en'
   the path p ends at entity e in some row of e. *)
Lemma pr_walk {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (d : decider V Ty En Sym Fk Att Gen Sk Obj
                 (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
    (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S C = run_ok T ->
  forall (p : list Fk) (x : nat) (en' : En) (tx : term V Ty Sym Fk Att Gen Sk Obj)
         (e : En),
    In (x, (en', tx)) (sat_rows T) ->
    fk_path_end En_eq_dec Fk_eq_dec S en' p = Some e ->
    exists y ty, follow_fks Fk_eq_dec T x p = Some y /\
                 In (y, (e, ty)) (sat_rows T).
Proof.
  intros HT p.
  induction p as [|k p IH]; intros x en' tx e Hx Hp.
  - cbn [fk_path_end] in Hp. injection Hp as <-.
    exists x, tx. split; [reflexivity | exact Hx].
  - cbn [fk_path_end] in Hp.
    destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[src tgt]|] eqn:Ek.
    + cbn in Hp.
      destruct (En_eq_dec src en') as [Es|Nn] eqn:Ee.
      * cbn in Hp.
        rewrite <- Es in Hx.
        assert (Hfk : In (k, (src, tgt)) (first_keys Fk_eq_dec (sch_fks S))).
        { apply pr_lookup_first. exact Ek. }
        destruct (saturate_fk_total_proof V Ty En Sym Fk Att Gen Sk Obj
                    En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S C T x src tgt tx k
                    HT Hx Hfk) as [y [ty [Hy Hyr]]].
        destruct (IH y tgt ty e Hyr Hp) as [y2 [ty2 [Hf Hr]]].
        exists y2, ty2. split; [|exact Hr].
        cbn [follow_fks]. rewrite Hy. exact Hf.
      * cbn in Hp. discriminate Hp.
    + cbn in Hp. discriminate Hp.
Qed.

(* Terms of a path: p followed by k is the path extended. *)
Lemma pr_fk_path_snoc {V Ty Sym Fk Att Gen Sk Obj : Type}
    (p : list Fk) (k : Fk) (t : term V Ty Sym Fk Att Gen Sk Obj) :
  fk_path (p ++ [k]) t = t_fk k (fk_path p t).
Proof.
  unfold fk_path. rewrite fold_left_app. reflexivity.
Qed.


(* ------------------------------------------------------------------ *)
(* Rows are paths: an invariant over the saturation loop.              *)
(* ------------------------------------------------------------------ *)

Section PathInv.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).
Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation RUN A := (sat_run V Ty En Sym Fk Att Gen Sk Obj A).
Variable S : schema V Ty En Sym Fk Att Obj.
Variable g : Gen.
Variable en0 : En.

Definition PathOK (e : En) (t : TM) : Prop :=
  exists p, t = fk_path p (t_gen g) /\
            fk_path_end En_eq_dec Fk_eq_dec S en0 p = Some e.

Definition Pth (st : SS) : Prop :=
  forall x e t, In (x, (e, t)) (st_rows st) -> PathOK e t.

Lemma pe_app : forall (p : list Fk) (en : En) (k : Fk),
  fk_path_end En_eq_dec Fk_eq_dec S en (p ++ [k])
  = match fk_path_end En_eq_dec Fk_eq_dec S en p with
    | Some e1 => fk_path_end En_eq_dec Fk_eq_dec S e1 [k]
    | None => None
    end.
Proof.
  induction p as [|k0 p IH]; intros en k.
  - reflexivity.
  - cbn [app fk_path_end].
    destruct (key_lookup Fk_eq_dec k0 (sch_fks S)) as [[s tg]|].
    + destruct (En_eq_dec s en); [apply IH | reflexivity].
    + reflexivity.
Qed.

Lemma pathok_step_lk (en e : En) (fk : Fk) (t : TM) :
  PathOK en t -> key_lookup Fk_eq_dec fk (sch_fks S) = Some (en, e) ->
  PathOK e (t_fk fk t).
Proof.
  intros [p [Ht Hp]] Hk. exists (p ++ [fk]). split.
  - rewrite pr_fk_path_snoc, Ht. reflexivity.
  - rewrite pe_app, Hp. cbn [fk_path_end]. rewrite Hk.
    destruct (En_eq_dec en en) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma pathok_step (en e : En) (fk : Fk) (t : TM) :
  PathOK en t -> In (fk, e) (fks_from En_eq_dec Fk_eq_dec S en) ->
  PathOK e (t_fk fk t).
Proof.
  intros H Hf. unfold fks_from in Hf. apply in_map_iff in Hf.
  destruct Hf as [[k' [e1 e2]] [Heq Hin]]. simpl in Heq.
  injection Heq as Hk He. subst k' e2.
  apply filter_In in Hin. destruct Hin as [Hin Hf].
  revert Hf. simpl. destruct (En_eq_dec e1 en) as [E|N]; intro Hf.
  - subst e1. apply (pathok_step_lk en e fk t H).
    exact (first_keys_key _ _ Fk_eq_dec (sch_fks S) _ _ Hin).
  - simpl in Hf. discriminate Hf.
Qed.

Lemma nf0_rows (q : QF) (st st' : SS) (en : En) (t : TM) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  st_rows st' = st_rows st.
Proof.
  rewrite nf0_unfold.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|].
  - intro H. inversion H; subst. reflexivity.
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w];
      intro H; try discriminate H; inversion H; subst; reflexivity.
Qed.

Definition AddP (q : QF) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st en t = run_ok (st', b) ->
    PathOK en t -> Pth st -> Pth st'.

Lemma go_path (q : QF) (n' : nat) (IH : AddP q n') (t : TM) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n' t fs st acc = run_ok (st3, m) ->
    (forall fk e, In (fk, e) fs -> PathOK e (t_fk fk t)) ->
    Pth st -> Pth st3.
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H Hfs HP.
  - rewrite go_nil in H. inversion H; subst. exact HP.
  - rewrite go_cons in H.
    revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (IH st e (t_fk fk t) st1 b Ea (Hfs fk e (or_introl eq_refl)) HP) as HP1.
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    pose proof (nf0_rows _ _ _ _ _ _ Enf) as R2.
    assert (HP2 : Pth st2).
    { intros x e0 t0 Hin. rewrite R2 in Hin. exact (HP1 x e0 t0 Hin). }
    exact (IHfs st2 ((fk, y) :: acc) st3 m H
             (fun fk0 e0 h => Hfs fk0 e0 (or_intror h)) HP2).
Qed.

Lemma add_path (q : QF) : forall n, AddP q n.
Proof.
  induction n as [|n' IH]; unfold AddP; intros st en t st' b H Ht HP.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + inversion H; subst st' b.
      pose proof (nf0_rows _ _ _ _ _ _ E1) as R1.
      intros x e0 t0 Hin. rewrite R1 in Hin. exact (HP x e0 t0 Hin).
    + pose proof (nf0_rows _ _ _ _ _ _ E1) as R1.
      assert (Hr : st_rows st1 = st_rows st) by exact R1.
      revert H.
      destruct (go_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n' t
                  (fks_from En_eq_dec Fk_eq_dec S en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst st' b.
      assert (HPn : Pth (newst st1 en t)).
      { intros x e0 t0 Hin. unfold newst in Hin. cbn [st_rows] in Hin.
        apply in_app_or in Hin. destruct Hin as [Hin|Hin].
        - rewrite Hr in Hin. exact (HP x e0 t0 Hin).
        - simpl in Hin. destruct Hin as [Heq|[]]. inversion Heq; subst. exact Ht. }
      pose proof (go_path q n' IH t _ _ _ _ _ E3
                    (fun fk e h => pathok_step en e fk t Ht h) HPn) as HP3.
      intros x e0 t0 Hin. unfold finst in Hin. cbn [st_rows] in Hin.
      exact (HP3 x e0 t0 Hin).
Qed.

Lemma lg_path (q : QF) (n : nat) (HA : AddP q n) :
  forall gs (st : SS) ch st' ch',
    lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n gs st ch = run_ok (st', ch') ->
    (forall g0 e, In (g0, e) gs -> PathOK e (t_gen g0)) ->
    Pth st -> Pth st'.
Proof.
  intro gs. induction gs as [|[g0 e0] gs' IHgs]; intros st ch st' ch' H Hg HP.
  - rewrite lg_nil in H. inversion H; subst. exact HP.
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st e0 (t_gen g0))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (HA st e0 (t_gen g0) st1 b Ea (Hg g0 e0 (or_introl eq_refl)) HP) as HP1.
    exact (IHgs st1 (orb ch b) st' ch' H
             (fun g1 e1 h => Hg g1 e1 (or_intror h)) HP1).
Qed.

Lemma lr_path (q : QF) (n : nat) (HA : AddP q n) (fk : Fk) (e1 e2 : En)
    (Hk : key_lookup Fk_eq_dec fk (sch_fks S) = Some (e1, e2)) :
  forall rs (st : SS) ch st' ch',
    lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fk e2 rs st ch = run_ok (st', ch') ->
    (forall x r, In (x, r) rs -> PathOK e1 r) ->
    Pth st -> Pth st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H Hg HP.
  - rewrite lr_nil in H. inversion H; subst. exact HP.
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q S n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    pose proof (HA st e2 (t_fk fk r) st1 b Ea
                  (pathok_step_lk e1 e2 fk r (Hg x r (or_introl eq_refl)) Hk) HP) as HP1.
    exact (IHrs st1 (orb ch b) st' ch' H
             (fun x0 r0 h => Hg x0 r0 (or_intror h)) HP1).
Qed.

Lemma lf_path (q : QF) (n : nat) (HA : AddP q n) :
  forall fs (st : SS) ch st' ch',
    lf_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fs st ch = run_ok (st', ch') ->
    (forall fk e1 e2, In (fk, (e1, e2)) fs ->
       key_lookup Fk_eq_dec fk (sch_fks S) = Some (e1, e2)) ->
    Pth st -> Pth st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H Hk HP.
  - rewrite lf_nil in H. inversion H; subst. exact HP.
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n fk e2
                (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    pose proof (lr_path q n HA fk e1 e2 (Hk fk e1 e2 (or_introl eq_refl))
                  _ st ch st1 ch1 Er
                  (fun x r h => HP x e1 r (rows_of_in En_eq_dec _ _ _ _ h)) HP) as HP1.
    exact (IHfs st1 ch1 st' ch' H
             (fun fk0 a b h => Hk fk0 a b (or_intror h)) HP1).
Qed.

Lemma loop_path (q : QF) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddP q n)
    (Hgens : forall g0 e, In (g0, e) (first_keys Gen_eq_dec (col_gens C)) ->
                          PathOK e (t_gen g0)) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q S C n rounds st = run_ok st' ->
    Pth st -> Pth st'.
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HP.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q S C n st)
      as [[st1 b]|w] eqn:Es; intro H; try discriminate H.
    assert (HP1 : Pth st1).
    { rewrite saturate1_eq in Es. revert Es.
      destruct (lg_ref En_eq_dec Fk_eq_dec Gen_eq_dec q S n
                  (first_keys Gen_eq_dec (col_gens C)) st false)
        as [[sta cha]|w] eqn:Eg; intro Es; [|discriminate Es].
      pose proof (lg_path q n HA _ st false sta cha Eg Hgens HP) as HPa.
      exact (lf_path q n HA _ sta cha st1 b Es
               (fun fk e1 e2 h => first_keys_key _ _ Fk_eq_dec _ _ _ h) HPa). }
    destruct b.
    + exact (IHr st1 st' H HP1).
    + inversion H; subst. exact HP1.
Qed.

End PathInv.

(* ------------------------------------------------------------------ *)
(* The six propositions.                                               *)
(* ------------------------------------------------------------------ *)

Lemma repr_not_entity_refused_proof : repr_not_entity_refused.
Proof.
  unfold repr_not_entity_refused.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec
         d fuel S g en Hn.
  unfold repr_tables.
  destruct (in_dec En_eq_dec en (sch_ens S)) as [Hin|_].
  - exfalso. apply Hn. exact Hin.
  - reflexivity.
Qed.

Lemma repr_sat_stop_passed_proof : repr_sat_stop_passed.
Proof.
  unfold repr_sat_stop_passed.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec
         d fuel S g en w Hin Hs.
  unfold repr_tables.
  destruct (in_dec En_eq_dec en (sch_ens S)) as [_|Hn].
  - rewrite Hs. reflexivity.
  - exfalso. apply Hn. exact Hin.
Qed.

Lemma repr_ok_is_saturation_proof : repr_ok_is_saturation.
Proof.
  unfold repr_ok_is_saturation.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec
         d fuel S g en T H.
  exact (pr_ok_sat En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en T H).
Qed.

Lemma repr_gen_has_row_proof : repr_gen_has_row.
Proof.
  unfold repr_gen_has_row.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec
         d fuel S g en T H.
  destruct (pr_ok_sat En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en T H)
    as [_ Hs].
  exact (saturate_gens_have_rows_proof V Ty En Sym Fk Att Gen Sk Obj
           En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S
           (inst_collage (repr_pres S g en)) T g en Hs
           (pr_gen_mem Gen_eq_dec S g en)).
Qed.

Lemma repr_paths_have_rows_proof : repr_paths_have_rows.
Proof.
  unfold repr_paths_have_rows.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec
         d fuel S g en T p e H Hp.
  destruct (pr_ok_sat En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en T H)
    as [_ Hs].
  destruct (saturate_gens_have_rows_proof V Ty En Sym Fk Att Gen Sk Obj
              En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S
              (inst_collage (repr_pres S g en)) T g en Hs
              (pr_gen_mem Gen_eq_dec S g en)) as [x [tg [Hx Hr]]].
  destruct (pr_walk En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S
              (inst_collage (repr_pres S g en)) T Hs p x en tg e Hr Hp)
    as [y [ty [Hf Hy]]].
  exists x, y, ty. split; [exact Hx|]. split; [exact Hf | exact Hy].
Qed.


Lemma repr_rows_are_paths_proof : repr_rows_are_paths.
Proof.
  unfold repr_rows_are_paths.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec
         d fuel S g en T x e t H Hr.
  destruct (pr_ok_sat En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en T H)
    as [_ Hs].
  unfold saturate_inst, saturate in Hs. cbn [inst_sch repr_pres] in Hs.
  revert Hs.
  destruct (sat_en_collage S (inst_collage (repr_pres S g en))) as [Z|w];
    [|intro Hs; discriminate Hs].
  destruct (d fuel Z) as [q|why]; [|intro Hs; discriminate Hs].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q S
              (inst_collage (repr_pres S g en)) fuel (Datatypes.S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL;
    [|intro Hs; discriminate Hs].
  intro Hs. injection Hs as <-.
  cbn [sat_rows] in Hr.
  assert (Hgens : forall g0 e0,
            In (g0, e0) (first_keys Gen_eq_dec
                          (@col_gens V Ty En Sym Fk Att Gen Sk Obj (inst_collage (repr_pres S g en)))) ->
            @PathOK V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec S g en e0 (t_gen g0)).
  { intros g0 e0 Hg.
    cbn [inst_collage sch_collage col_gens repr_pres inst_gens inst_sch
         first_keys] in Hg.
    destruct Hg as [Hg|[]]. injection Hg as <- <-.
    exists []. split; reflexivity. }
  assert (Hq := loop_path En_eq_dec Fk_eq_dec Gen_eq_dec S g en q
                  (inst_collage (repr_pres S g en)) fuel
                  (add_path En_eq_dec Fk_eq_dec Gen_eq_dec S g en q fuel)
                  Hgens (Datatypes.S fuel) _ _ EL).
  assert (Hq2 := Hq (fun x0 e0 t0 h => match h with end)).
  exact (Hq2 x e t Hr).
Qed.
