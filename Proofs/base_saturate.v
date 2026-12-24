(* Proofs for piece base-saturate. Statements: Spec/base_saturate.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.
   Helper section below: copies of the local fixpoints (scan in nf0, go in add,
   the loops in saturate1) with the same bodies, and invariants over the state. *)

From Stdlib Require Import List PeanoNat Lia.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate.
Import ListNotations.
Set Warnings "-register-all".

Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Proved: saturate_build_refused.                                     *)
(* ------------------------------------------------------------------ *)

Lemma saturate_build_refused_proof : saturate_build_refused.
Proof.
  unfold saturate_build_refused.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C Z why HZ Hd.
  unfold saturate. rewrite HZ. rewrite Hd. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Basic facts about the helpers of base_saturate.v.                   *)
(* ------------------------------------------------------------------ *)

Section Helpers.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.

Lemma first_keys_key (K X : Type) (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  In (k, v) (first_keys K_eq_dec l) -> key_lookup K_eq_dec k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; intro H; simpl in H.
  - contradiction.
  - destruct H as [H | H].
    + injection H as Hk Hv. rewrite <- Hk, <- Hv. simpl.
      destruct (K_eq_dec k0 k0) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
    + apply filter_In in H. destruct H as [H Hf]. simpl.
      revert Hf. simpl. destruct (K_eq_dec k k0) as [E|N]; intro Hf.
      * simpl in Hf. discriminate Hf.
      * apply IH. exact H.
Qed.

Lemma ent_term_eqb_sound (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  forall u, ent_term_eqb Fk_eq_dec Gen_eq_dec t u = true -> t = u.
Proof.
  induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros u H;
    destruct u as [y|f' args'|a' arg'|k' arg'|h|s'|o' ty']; simpl in H; try discriminate H.
  all: first
    [ (revert H; destruct (Gen_eq_dec g h) as [E|N]; intro H;
         [subst; reflexivity | simpl in H; discriminate H])
    | (revert H; destruct (Fk_eq_dec k k') as [E|N]; intro H;
         [subst; f_equal; apply IH; exact H | simpl in H; discriminate H]) ].
Qed.

Lemma nfs_lookup_some (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (t : term V Ty Sym Fk Att Gen Sk Obj) (l : list (term V Ty Sym Fk Att Gen Sk Obj * nat)) (x : nat) :
  nfs_lookup Fk_eq_dec Gen_eq_dec t l = Some x -> In (t, x) l.
Proof.
  induction l as [|[u y] l IH]; intro H; simpl in H.
  - discriminate H.
  - revert H. destruct (ent_term_eqb Fk_eq_dec Gen_eq_dec t u) eqn:E; intro H.
    + injection H as <-. apply ent_term_eqb_sound in E. subst. left. reflexivity.
    + right. apply IH. exact H.
Qed.

Lemma rows_of_in (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (rows : list (nat * (En * term V Ty Sym Fk Att Gen Sk Obj)))
    (en : En) (x : nat) (r0 : term V Ty Sym Fk Att Gen Sk Obj) :
  In (x, r0) (rows_of En_eq_dec rows en) -> In (x, (en, r0)) rows.
Proof.
  unfold rows_of. intro H. apply in_map_iff in H.
  destruct H as [[x' [e' r']] [Heq Hin]].
  apply filter_In in Hin. destruct Hin as [Hin Hf]. simpl in Heq.
  injection Heq as <- <-.
  revert Hf. simpl. destruct (En_eq_dec e' en) as [E|N]; intro Hf.
  - subst. exact Hin.
  - simpl in Hf. discriminate Hf.
Qed.


End Helpers.

(* ------------------------------------------------------------------ *)
(* The invariant of the state of the loop.                              *)
(* ------------------------------------------------------------------ *)

Section Inv.
Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
Context (En_eq_dec : forall x y : En, {x = y} + {x <> y}).
Context (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}).
Context (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}).

(* The entity of a term whose entity is fixed by the equations alone. *)
Definition ent_of (gens : list (Gen * En)) (fks : list (Fk * (En * En)))
    (t : term V Ty Sym Fk Att Gen Sk Obj) : option En :=
  match t with
  | t_gen g => key_lookup Gen_eq_dec g gens
  | t_fk k _ => match key_lookup Fk_eq_dec k fks with
                | Some (_, e2) => Some e2
                | None => None
                end
  | _ => None
  end.

Definition Good (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (st : sat_state V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  (forall x e t, In (x, (e, t)) (st_rows st) -> x < st_fresh st) /\ (forall x e t y e' u, In (x, (e, t)) (st_rows st) -> In (y, (e', u)) (st_rows st) ->
     x < y -> e = e' -> q [] u t = d_not_equal) /\ (forall t x, In (t, x) (st_nfs st) ->
     exists e tx, In (x, (e, tx)) (st_rows st) /\ (t = tx \/ q [] t tx = d_equal)) /\ (forall x e t e' t', In (x, (e, t)) (st_rows st) -> In (x, (e', t')) (st_rows st) ->
     e = e' /\ t = t').

Definition EntOK (gens : list (Gen * En)) (fks : list (Fk * (En * En)))
    (st : sat_state V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  forall t x e tx, In (t, x) (st_nfs st) -> In (x, (e, tx)) (st_rows st) ->
    ent_of gens fks t = Some e.

Definition Inv (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (gens : list (Gen * En)) (fks : list (Fk * (En * En)))
    (st : sat_state V Ty En Sym Fk Att Gen Sk Obj) : Prop :=
  Good q st /\ EntOK gens fks st.

(* Only rows, nfs and fresh matter. *)
Lemma Inv_eq q gens fks st st' :
  st_rows st = st_rows st' -> st_nfs st = st_nfs st' -> st_fresh st = st_fresh st' ->
  Inv q gens fks st -> Inv q gens fks st'.
Proof.
  intros R N F [[A [B [C D]]] E]. unfold Inv, Good, EntOK.
  rewrite <- R, <- N, <- F.
  split; [ split; [exact A | split; [exact B | split; [exact C | exact D]]] | exact E ].
Qed.

(* Copy of the local scan inside nf0 (same body, same shape). *)
Definition scan_ref (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj)
    : list (nat * term V Ty Sym Fk Att Gen Sk Obj) -> sat_run V Ty En Sym Fk Att Gen Sk Obj (option nat) :=
  fix scan (rs : list (nat * term V Ty Sym Fk Att Gen Sk Obj))
      : sat_run V Ty En Sym Fk Att Gen Sk Obj (option nat) :=
    match rs with
    | [] => run_ok None
    | (x, r) :: rs' =>
        match q [] t r with
        | d_equal => run_ok (Some x)
        | d_not_equal => scan rs'
        | d_undecided why => run_stop (ss_undecided t r why)
        end
    end.

Lemma scan_none (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (rs : list (nat * term V Ty Sym Fk Att Gen Sk Obj)) :
  scan_ref q t rs = run_ok None ->
  forall x r, In (x, r) rs -> q [] t r = d_not_equal.
Proof.
  induction rs as [|[x0 r0] rs IH]; intros H x r Hin.
  - contradiction.
  - unfold scan_ref in H. simpl in H. destruct (q [] t r0) eqn:E.
    + discriminate H.
    + destruct Hin as [Hin | Hin].
      * injection Hin as <- <-. exact E.
      * exact (IH H x r Hin).
    + discriminate H.
Qed.

Lemma scan_some (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (rs : list (nat * term V Ty Sym Fk Att Gen Sk Obj)) (x : nat) :
  scan_ref q t rs = run_ok (Some x) ->
  exists r, In (x, r) rs /\ q [] t r = d_equal.
Proof.
  induction rs as [|[x0 r0] rs IH]; intro H.
  - discriminate H.
  - unfold scan_ref in H. simpl in H. destruct (q [] t r0) eqn:E.
    + injection H as <-. exists r0. split; [left; reflexivity | exact E].
    + destruct (IH H) as [r [Hin Hq]]. exists r. split; [right; exact Hin | exact Hq].
    + discriminate H.
Qed.

Lemma nf0_unfold (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (st : sat_state V Ty En Sym Fk Att Gen Sk Obj) (en : En)
    (t : term V Ty Sym Fk Att Gen Sk Obj) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t =
  match nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st) with
  | Some x => run_ok (st, Some x)
  | None =>
      match scan_ref q t (rows_of En_eq_dec (st_rows st) en) with
      | run_stop w => run_stop w
      | run_ok None => run_ok (st, None)
      | run_ok (Some x) =>
          run_ok (mk_sat_state (st_rows st) (st_fks st)
                               (st_nfs st ++ [(t, x)]) (st_fresh st) (st_steps st), Some x)
      end
  end.
Proof. unfold nf0. reflexivity. Qed.


Lemma rows_of_back (rows : list (nat * (En * term V Ty Sym Fk Att Gen Sk Obj))) (en : En)
    (x : nat) (r0 : term V Ty Sym Fk Att Gen Sk Obj) :
  In (x, (en, r0)) rows -> In (x, r0) (rows_of En_eq_dec rows en).
Proof.
  intro H. unfold rows_of. apply in_map_iff. exists (x, (en, r0)). split; [reflexivity|].
  apply filter_In. split; [exact H|].
  cbn. destruct (En_eq_dec en en) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma fks_from_ent (gens : list (Gen * En)) (sc : schema V Ty En Sym Fk Att Obj)
    (en e : En) (fk : Fk) (t : term V Ty Sym Fk Att Gen Sk Obj) :
  In (fk, e) (fks_from En_eq_dec Fk_eq_dec sc en) -> ent_of gens (sch_fks sc) (t_fk fk t) = Some e.
Proof.
  unfold fks_from. intro H. apply in_map_iff in H.
  destruct H as [[k' [e1 e2]] [Heq Hin]]. simpl in Heq.
  injection Heq as Hk He. subst k' e2.
  apply filter_In in Hin. destruct Hin as [Hin Hf].
  revert Hf. simpl. destruct (En_eq_dec e1 en) as [E|N]; intro Hf.
  - subst e1. pose proof (first_keys_key _ _ Fk_eq_dec (sch_fks sc) _ _ Hin) as Hk.
    unfold ent_of. rewrite Hk. reflexivity.
  - simpl in Hf. discriminate Hf.
Qed.

Lemma Inv_nfs_append (gens : list (Gen * En)) (fks : list (Fk * (En * En)))
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (st : sat_state V Ty En Sym Fk Att Gen Sk Obj)
    (en : En) (t : term V Ty Sym Fk Att Gen Sk Obj) (x : nat) (r0 : term V Ty Sym Fk Att Gen Sk Obj) :
  Inv q gens fks st -> In (x, (en, r0)) (st_rows st) -> q [] t r0 = d_equal ->
  ent_of gens fks t = Some en ->
  Inv q gens fks (mk_sat_state (st_rows st) (st_fks st) (st_nfs st ++ [(t, x)]) (st_fresh st) (st_steps st)).
Proof.
  intros [[A [B [C D]]] E] Hrow Hq Hent. unfold Inv. split.
  - unfold Good. cbn [st_rows st_nfs st_fresh]. split; [exact A |]. split; [exact B |]. split.
    + intros t' x' Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      * exact (C t' x' Hin).
      * simpl in Hin. destruct Hin as [Heq|[]]. injection Heq as Ht Hx. subst t' x'.
        exists en, r0. split; [exact Hrow | right; exact Hq].
    + exact D.
  - unfold EntOK. cbn [st_rows st_nfs]. intros t' x' e' tx Hn Hr.
    apply in_app_or in Hn. destruct Hn as [Hn|Hn].
    + exact (E t' x' e' tx Hn Hr).
    + simpl in Hn. destruct Hn as [Heq|[]]. injection Heq as Ht Hx.
      rewrite <- Ht. rewrite <- Hx in Hr.
      destruct (D x e' tx en r0 Hr Hrow) as [He _]. rewrite He. exact Hent.
Qed.


(* ------------------------------------------------------------------ *)
(* Key-list and lookup facts.                                           *)
(* ------------------------------------------------------------------ *)

Local Abbreviation TM := (term V Ty Sym Fk Att Gen Sk Obj).
Local Abbreviation SS := (sat_state V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation QF := (question_fn V Ty En Sym Fk Att Gen Sk Obj).
Local Abbreviation SC := (schema V Ty En Sym Fk Att Obj).
Local Abbreviation RUN A := (sat_run V Ty En Sym Fk Att Gen Sk Obj A).

Lemma key_lookup_in (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [E|N]; intro H.
  - injection H as <-. subst. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma key_lookup_has (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  In (k, v) l -> exists v', key_lookup dec k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [contradiction|].
  destruct (dec k k') as [E|N].
  - exists v'. reflexivity.
  - destruct H as [H|H].
    + injection H as H1 H2. exfalso. apply N. symmetry. exact H1.
    + apply IH. exact H.
Qed.

Lemma key_lookup_app_some (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l l2 : list (K * X)) (v : X) :
  key_lookup dec k l = Some v -> key_lookup dec k (l ++ l2) = Some v.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [discriminate|].
  destruct (dec k k') as [E|N]; [exact H | apply IH; exact H].
Qed.

Lemma key_lookup_none (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  (forall v, ~ In (k, v) l) -> key_lookup dec k l = None.
Proof.
  induction l as [|[k' v'] l IH]; simpl; intro H; [reflexivity|].
  destruct (dec k k') as [E|N].
  - exfalso. apply (H v'). left. rewrite E. reflexivity.
  - apply IH. intros v Hv. apply (H v). right. exact Hv.
Qed.

Lemma key_lookup_app_new (K X : Type) (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup dec k l = None -> key_lookup dec k (l ++ [(k, v)]) = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intro H; simpl in *.
  - destruct (dec k k) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
  - destruct (dec k k') as [E|N]; [discriminate H | apply IH; exact H].
Qed.

Lemma fks_from_func (sc : SC) (en e e' : En) (fk : Fk) :
  In (fk, e) (fks_from En_eq_dec Fk_eq_dec sc en) ->
  In (fk, e') (fks_from En_eq_dec Fk_eq_dec sc en) -> e = e'.
Proof.
  unfold fks_from. intros H H'.
  apply in_map_iff in H. apply in_map_iff in H'.
  destruct H as [[k1 [a1 b1]] [E1 I1]]. destruct H' as [[k2 [a2 b2]] [E2 I2]].
  simpl in E1, E2. inversion E1; inversion E2; subst.
  apply filter_In in I1. apply filter_In in I2.
  destruct I1 as [I1 _]. destruct I2 as [I2 _].
  pose proof (first_keys_key _ _ Fk_eq_dec _ _ _ I1) as K1.
  pose proof (first_keys_key _ _ Fk_eq_dec _ _ _ I2) as K2.
  rewrite K1 in K2. injection K2 as _ H. exact H.
Qed.

(* Terms built from generators and foreign keys only. *)
Fixpoint gf (t : TM) : Prop :=
  match t with t_gen _ => True | t_fk _ a => gf a | _ => False end.

Lemma ent_term_eqb_refl (t : TM) :
  gf t -> ent_term_eqb Fk_eq_dec Gen_eq_dec t t = true.
Proof.
  induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; simpl; intro H; try contradiction.
  - destruct (Fk_eq_dec k k) as [_|N]; [apply IH; exact H | exfalso; apply N; reflexivity].
  - destruct (Gen_eq_dec g g) as [_|N]; [reflexivity | exfalso; apply N; reflexivity].
Qed.

Lemma nfs_lookup_app_some (t : TM) (l l2 : list (TM * nat)) (y : nat) :
  nfs_lookup Fk_eq_dec Gen_eq_dec t l = Some y ->
  nfs_lookup Fk_eq_dec Gen_eq_dec t (l ++ l2) = Some y.
Proof.
  induction l as [|[u z] l IH]; simpl; intro H; [discriminate|].
  destruct (ent_term_eqb Fk_eq_dec Gen_eq_dec t u); [exact H | apply IH; exact H].
Qed.

Lemma nfs_lookup_app_new (t : TM) (l : list (TM * nat)) (x : nat) :
  gf t -> nfs_lookup Fk_eq_dec Gen_eq_dec t l = None ->
  nfs_lookup Fk_eq_dec Gen_eq_dec t (l ++ [(t, x)]) = Some x.
Proof.
  induction l as [|[u z] l IH]; intros Hg H; simpl in *.
  - rewrite (ent_term_eqb_refl t Hg). reflexivity.
  - destruct (ent_term_eqb Fk_eq_dec Gen_eq_dec t u); [discriminate H | apply IH; assumption].
Qed.

(* ------------------------------------------------------------------ *)
(* Extension of states, and the further invariants.                     *)
(* ------------------------------------------------------------------ *)

Definition Ext (st st' : SS) : Prop :=
  (exists r, st_rows st' = st_rows st ++ r) /\ (exists n, st_nfs st' = st_nfs st ++ n) /\
  (exists f, st_fks st' = st_fks st ++ f) /\ st_fresh st <= st_fresh st'.

Lemma Ext_refl (st : SS) : Ext st st.
Proof.
  unfold Ext. split; [|split; [|split]].
  - exists []. rewrite app_nil_r. reflexivity.
  - exists []. rewrite app_nil_r. reflexivity.
  - exists []. rewrite app_nil_r. reflexivity.
  - apply le_n.
Qed.

Lemma Ext_trans (a b c : SS) : Ext a b -> Ext b c -> Ext a c.
Proof.
  intros [[r1 R1] [[n1 N1] [[f1 F1] L1]]] [[r2 R2] [[n2 N2] [[f2 F2] L2]]].
  unfold Ext. split; [|split; [|split]].
  - exists (r1 ++ r2). rewrite R2, R1, <- app_assoc; reflexivity.
  - exists (n1 ++ n2). rewrite N2, N1, <- app_assoc; reflexivity.
  - exists (f1 ++ f2). rewrite F2, F1, <- app_assoc; reflexivity.
  - lia.
Qed.

Lemma Ext_rows (st st' : SS) r : Ext st st' -> In r (st_rows st) -> In r (st_rows st').
Proof. intros [[r1 R] _] H. rewrite R. apply in_or_app. left. exact H. Qed.

Lemma Ext_fks_lookup (st st' : SS) z m : Ext st st' ->
  key_lookup Nat.eq_dec z (st_fks st) = Some m -> key_lookup Nat.eq_dec z (st_fks st') = Some m.
Proof. intros [_ [_ [[f F] _]]] H. rewrite F. apply key_lookup_app_some. exact H. Qed.

Lemma Ext_nfs_lookup (st st' : SS) (t : TM) y : Ext st st' ->
  nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st) = Some y ->
  nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st') = Some y.
Proof. intros [_ [[n N] _]] H. rewrite N. apply nfs_lookup_app_some. exact H. Qed.

Definition FksInv (sc : SC) (P : list nat) (st : SS) : Prop :=
  (forall z m, In (z, m) (st_fks st) -> z < st_fresh st /\ ~ In z P) /\
  (forall z, In z P -> z < st_fresh st) /\
  (forall x e t, In (x, (e, t)) (st_rows st) -> ~ In x P ->
     exists m, key_lookup Nat.eq_dec x (st_fks st) = Some m /\
       forall fk e2, In (fk, e2) (fks_from En_eq_dec Fk_eq_dec sc e) ->
         exists y ty, key_lookup Fk_eq_dec fk m = Some y /\ In (y, (e2, ty)) (st_rows st)).

Definition GFR (st : SS) : Prop :=
  forall x e t, In (x, (e, t)) (st_rows st) -> gf t.

Definition Full (q : QF) (gens : list (Gen * En)) (sc : SC) (P : list nat) (st : SS) : Prop :=
  Inv q gens (sch_fks sc) st /\ GFR st /\ FksInv sc P st.

Lemma GFR_cong (st st' : SS) : st_rows st = st_rows st' -> GFR st -> GFR st'.
Proof. intros R H x e t Hin. rewrite <- R in Hin. exact (H x e t Hin). Qed.

Lemma Fks_cong (sc : SC) P (st st' : SS) : st_rows st = st_rows st' -> st_fks st = st_fks st' ->
  st_fresh st = st_fresh st' -> FksInv sc P st -> FksInv sc P st'.
Proof. intros R F L H. unfold FksInv in *. rewrite <- R, <- F, <- L. exact H. Qed.

Lemma Full_cong (q : QF) gens (sc : SC) P (st st' : SS) : st_rows st = st_rows st' -> st_fks st = st_fks st' ->
  st_nfs st = st_nfs st' -> st_fresh st = st_fresh st' ->
  Full q gens sc P st -> Full q gens sc P st'.
Proof.
  intros R F N L [H1 [H2 H3]]. split; [|split].
  - exact (Inv_eq q gens (sch_fks sc) st st' R N L H1).
  - exact (GFR_cong st st' R H2).
  - exact (Fks_cong sc P st st' R F L H3).
Qed.

(* ------------------------------------------------------------------ *)
(* nf0.                                                                 *)
(* ------------------------------------------------------------------ *)

Lemma nf0_ok (q : QF) gens fks (st : SS) (en : En) (t : TM) (st' : SS) (o : option nat) :
  nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st en t = run_ok (st', o) ->
  Inv q gens fks st -> ent_of gens fks t = Some en -> gf t ->
  Inv q gens fks st' /\ st_rows st' = st_rows st /\ st_fks st' = st_fks st /\
  st_fresh st' = st_fresh st /\ (exists n, st_nfs st' = st_nfs st ++ n) /\
  (o = None -> st' = st /\ nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st) = None /\
     forall x r, In (x, r) (rows_of En_eq_dec (st_rows st) en) -> q [] t r = d_not_equal) /\
  (forall y, o = Some y -> (exists ty, In (y, (en, ty)) (st_rows st')) /\
     exists y', nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st') = Some y').
Proof.
  intros H HI Hent Hgf. rewrite nf0_unfold in H.
  destruct (nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st)) as [x|] eqn:EL.
  - inversion H; subst.
    refine (conj HI (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj _ _)))))).
    + exists []. rewrite app_nil_r. reflexivity.
    + intro D. discriminate D.
    + intros y Hy. injection Hy as Hy. subst y.
      pose proof (nfs_lookup_some Fk_eq_dec Gen_eq_dec _ _ _ EL) as Hin.
      destruct HI as [[A [B [C D]]] E].
      destruct (C _ _ Hin) as [e [tx [Hr _]]].
      pose proof (E _ _ _ _ Hin Hr) as Hee. rewrite Hent in Hee. injection Hee as <-.
      split; [exists tx; exact Hr | exists x; exact EL].
  - destruct (scan_ref q t (rows_of En_eq_dec (st_rows st) en)) as [[x|]|w] eqn:ES.
    + inversion H; subst.
      destruct (scan_some _ _ _ _ ES) as [r [Hin Hq]].
      pose proof (rows_of_in En_eq_dec _ _ _ _ Hin) as Hrow.
      refine (conj (Inv_nfs_append gens fks q st en t x r HI Hrow Hq Hent)
                (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj _ _)))))).
      * exists [(t, x)]. reflexivity.
      * intro D. discriminate D.
      * intros y Hy. injection Hy as Hy. subst y. split.
        -- exists r. exact Hrow.
        -- exists x. exact (nfs_lookup_app_new t _ x Hgf EL).
    + inversion H; subst.
      refine (conj HI (conj eq_refl (conj eq_refl (conj eq_refl (conj _ (conj _ _)))))).
      * exists []. rewrite app_nil_r. reflexivity.
      * intros _. refine (conj eq_refl (conj eq_refl _)). exact (scan_none _ _ _ ES).
      * intros y Hy. discriminate Hy.
    + discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* add.                                                                 *)
(* ------------------------------------------------------------------ *)

Definition go_ref (q : QF) (sc : SC) (n' : nat) (t : TM)
    : list (Fk * En) -> SS -> list (Fk * nat) -> RUN (SS * list (Fk * nat)) :=
  fix go (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat))
      : RUN (SS * list (Fk * nat)) :=
    match fs with
    | [] => run_ok (st, rev acc)
    | (fk, e) :: fs' =>
        match add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t) with
        | run_stop w => run_stop w
        | run_ok (st, _) =>
            match nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st e (t_fk fk t) with
            | run_stop w => run_stop w
            | run_ok (_, None) => run_stop (ss_no_row e (t_fk fk t))
            | run_ok (st, Some y) => go fs' st ((fk, y) :: acc)
            end
        end
    end.

Lemma go_nil (q : QF) (sc : SC) (n' : nat) (t : TM) (st : SS) (acc : list (Fk * nat)) :
  go_ref q sc n' t [] st acc = run_ok (st, rev acc).
Proof. reflexivity. Qed.

Lemma go_cons (q : QF) (sc : SC) (n' : nat) (t : TM) (fk : Fk) (e : En)
    (fs' : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) :
  go_ref q sc n' t ((fk, e) :: fs') st acc =
  match add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t) with
  | run_stop w => run_stop w
  | run_ok (st, _) =>
      match nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st e (t_fk fk t) with
      | run_stop w => run_stop w
      | run_ok (_, None) => run_stop (ss_no_row e (t_fk fk t))
      | run_ok (st, Some y) => go_ref q sc n' t fs' st ((fk, y) :: acc)
      end
  end.
Proof. reflexivity. Qed.

Definition dec1 (st : SS) (k : nat) : SS :=
  mk_sat_state (st_rows st) (st_fks st) (st_nfs st) (st_fresh st) k.

Definition newst (st : SS) (en : En) (t : TM) : SS :=
  mk_sat_state (st_rows st ++ [(st_fresh st, (en, t))]) (st_fks st)
               (st_nfs st ++ [(t, st_fresh st)]) (S (st_fresh st)) (st_steps st).

Definition finst (st3 : SS) (x : nat) (m : list (Fk * nat)) : SS :=
  mk_sat_state (st_rows st3) (st_fks st3 ++ [(x, m)]) (st_nfs st3) (st_fresh st3) (st_steps st3).

Lemma add_zero (q : QF) (sc : SC) (st : SS) (en : En) (t : TM) :
  add En_eq_dec Fk_eq_dec Gen_eq_dec q sc O st en t = run_stop ss_out_of_steps.
Proof. reflexivity. Qed.

Lemma add_succ (q : QF) (sc : SC) (n' : nat) (st : SS) (en : En) (t : TM) :
  add En_eq_dec Fk_eq_dec Gen_eq_dec q sc (S n') st en t =
  match st_steps st with
  | O => run_stop ss_out_of_steps
  | S k =>
      match nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t with
      | run_stop w => run_stop w
      | run_ok (st1, Some _) => run_ok (st1, false)
      | run_ok (st1, None) =>
          match go_ref q sc n' t (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [] with
          | run_stop w => run_stop w
          | run_ok (st3, m) => run_ok (finst st3 (st_fresh st1) m, true)
          end
      end
  end.
Proof. reflexivity. Qed.

Lemma Inv_newrow (q : QF) gens fks (st : SS) (en : En) (t : TM) :
  Inv q gens fks st -> ent_of gens fks t = Some en ->
  (forall x r, In (x, r) (rows_of En_eq_dec (st_rows st) en) -> q [] t r = d_not_equal) ->
  Inv q gens fks (newst st en t).
Proof.
  intros [[A [B [C D]]] E] Hent Hsc. unfold Inv, Good, EntOK, newst.
  cbn [st_rows st_nfs st_fresh].
  split; [ split; [|split; [|split]] | ].
  - intros x e t0 Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + pose proof (A x e t0 Hin). lia.
    + simpl in Hin. destruct Hin as [Heq|[]]. inversion Heq; subst. lia.
  - intros x e t0 y e' u Hx Hy Hxy Hee.
    apply in_app_or in Hx. apply in_app_or in Hy.
    destruct Hx as [Hx|Hx]; destruct Hy as [Hy|Hy].
    + exact (B x e t0 y e' u Hx Hy Hxy Hee).
    + simpl in Hy. destruct Hy as [Hy|[]]. inversion Hy; subst.
      exact (Hsc x t0 (rows_of_back _ _ _ _ Hx)).
    + simpl in Hx. destruct Hx as [Hx|[]]. inversion Hx; subst.
      pose proof (A _ _ _ Hy). exfalso. lia.
    + simpl in Hx. destruct Hx as [Hx|[]]. inversion Hx; subst.
      simpl in Hy. destruct Hy as [Hy|[]]. inversion Hy; subst. exfalso. lia.
  - intros t' x' Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + destruct (C t' x' Hin) as [e [tx [Hr Ht]]]. exists e, tx.
      split; [apply in_or_app; left; exact Hr | exact Ht].
    + simpl in Hin. destruct Hin as [Heq|[]]. inversion Heq; subst t' x'.
      exists en, t. split; [apply in_or_app; right; left; reflexivity | left; reflexivity].
  - intros x e1 t1 e2 t2 H1 H2. apply in_app_or in H1. apply in_app_or in H2.
    destruct H1 as [H1|H1]; destruct H2 as [H2|H2].
    + exact (D x e1 t1 e2 t2 H1 H2).
    + simpl in H2. destruct H2 as [H2|[]]. inversion H2; subst.
      pose proof (A _ _ _ H1). exfalso. lia.
    + simpl in H1. destruct H1 as [H1|[]]. inversion H1; subst.
      pose proof (A _ _ _ H2). exfalso. lia.
    + simpl in H1. destruct H1 as [H1|[]]. inversion H1; subst.
      simpl in H2. destruct H2 as [H2|[]]. inversion H2; subst. split; reflexivity.
  - intros t' x' e' tx Hn Hr. apply in_app_or in Hn. destruct Hn as [Hn|Hn].
    + destruct (C t' x' Hn) as [e0 [tx0 [Hr0 _]]]. pose proof (A _ _ _ Hr0) as Hlt.
      apply in_app_or in Hr. destruct Hr as [Hr|Hr].
      * exact (E t' x' e' tx Hn Hr).
      * simpl in Hr. destruct Hr as [Hr|[]]. inversion Hr; subst. exfalso. lia.
    + simpl in Hn. destruct Hn as [Hn|[]]. inversion Hn; subst.
      apply in_app_or in Hr. destruct Hr as [Hr|Hr].
      * pose proof (A _ _ _ Hr). exfalso. lia.
      * simpl in Hr. destruct Hr as [Hr|[]]. inversion Hr; subst. exact Hent.
Qed.

Lemma GFR_newrow (st : SS) (en : En) (t : TM) : GFR st -> gf t -> GFR (newst st en t).
Proof.
  intros H Hg x e t0 Hin. unfold newst in Hin. cbn [st_rows] in Hin.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - exact (H x e t0 Hin).
  - simpl in Hin. destruct Hin as [Hin|[]]. inversion Hin; subst. exact Hg.
Qed.

Lemma Fks_newrow (sc : SC) P (st : SS) (en : En) (t : TM) :
  FksInv sc P st -> FksInv sc (st_fresh st :: P) (newst st en t).
Proof.
  intros [H1 [H2 H3]]. unfold FksInv, newst. cbn [st_rows st_fks st_fresh].
  split; [|split].
  - intros z m Hin. destruct (H1 z m Hin) as [Hz Hn]. split; [lia|].
    intros [E|E]; [lia | exact (Hn E)].
  - intros z [E|E]; [lia | pose proof (H2 z E); lia].
  - intros x e t0 Hin Hn. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + assert (Hn' : ~ In x P) by (intro; apply Hn; right; assumption).
      destruct (H3 x e t0 Hin Hn') as [m [Hm Hall]]. exists m. split; [exact Hm|].
      intros fk e2 Hf. destruct (Hall fk e2 Hf) as [y [ty [Hy Hr]]].
      exists y, ty. split; [exact Hy | apply in_or_app; left; exact Hr].
    + simpl in Hin. destruct Hin as [Hin|[]]. inversion Hin; subst.
      exfalso. apply Hn. left. reflexivity.
Qed.

Lemma Fks_finish (sc : SC) P (x : nat) (en : En) (t : TM) (st3 : SS) (m : list (Fk * nat)) :
  FksInv sc (x :: P) st3 ->
  ~ In x P -> x < st_fresh st3 ->
  In (x, (en, t)) (st_rows st3) ->
  (forall e t', In (x, (e, t')) (st_rows st3) -> e = en) ->
  (forall fk e2, In (fk, e2) (fks_from En_eq_dec Fk_eq_dec sc en) ->
     exists y ty, key_lookup Fk_eq_dec fk m = Some y /\ In (y, (e2, ty)) (st_rows st3)) ->
  FksInv sc P (finst st3 x m).
Proof.
  intros [H1 [H2 H3]] Hx Hlt Hrow Huniq Hm. unfold FksInv, finst.
  cbn [st_rows st_fks st_fresh].
  split; [|split].
  - intros z m' Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + destruct (H1 z m' Hin) as [Hz Hn]. split; [exact Hz | intro E; apply Hn; right; exact E].
    + simpl in Hin. destruct Hin as [Hin|[]]. inversion Hin; subst. split; assumption.
  - intros z Hz. apply H2. right. exact Hz.
  - intros y e t0 Hin Hn.
    destruct (Nat.eq_dec y x) as [E|N].
    + subst y. pose proof (Huniq e t0 Hin) as ->.
      assert (Hnone : key_lookup Nat.eq_dec x (st_fks st3) = None).
      { apply key_lookup_none. intros v Hv. destruct (H1 x v Hv) as [_ Hn'].
        apply Hn'. left. reflexivity. }
      exists m. split; [apply key_lookup_app_new; exact Hnone | exact Hm].
    + assert (Hn' : ~ In y (x :: P)) by (intros [E|E]; [apply N; symmetry; exact E | apply Hn; exact E]).
      destruct (H3 y e t0 Hin Hn') as [m' [Hm' Hall]]. exists m'. split.
      * apply key_lookup_app_some. exact Hm'.
      * exact Hall.
Qed.


(* ------------------------------------------------------------------ *)
(* The loop over foreign keys inside add, and add itself.               *)
(* ------------------------------------------------------------------ *)

Definition AddOK (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat) : Prop :=
  forall (st : SS) (en : En) (t : TM) (st' : SS) (b : bool) (P : list nat),
    add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en t = run_ok (st', b) ->
    ent_of gens (sch_fks sc) t = Some en -> gf t ->
    Full q gens sc P st ->
    Full q gens sc P st' /\ Ext st st' /\
    exists y, nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st') = Some y.

Lemma go_ok (q : QF) (sc : SC) (gens : list (Gen * En)) (n' : nat)
    (IH : AddOK q sc gens n') (t : TM) (F : list (Fk * En)) (P : list nat) :
  forall (fs : list (Fk * En)) (st : SS) (acc : list (Fk * nat)) (st3 : SS)
         (m : list (Fk * nat)),
    go_ref q sc n' t fs st acc = run_ok (st3, m) ->
    (forall fk e, In (fk, e) fs ->
       ent_of gens (sch_fks sc) (t_fk fk t) = Some e /\ In (fk, e) F) ->
    gf t ->
    Full q gens sc P st ->
    (forall fk y, In (fk, y) acc ->
       exists e ty, In (fk, e) F /\ In (y, (e, ty)) (st_rows st)) ->
    Full q gens sc P st3 /\ Ext st st3 /\ (forall p, In p acc -> In p m) /\
    (forall fk y, In (fk, y) m ->
       exists e ty, In (fk, e) F /\ In (y, (e, ty)) (st_rows st3)) /\
    (forall fk e, In (fk, e) fs ->
       exists y ty, In (fk, y) m /\ In (y, (e, ty)) (st_rows st3)).
Proof.
  intro fs. induction fs as [|[fk e] fs' IHfs]; intros st acc st3 m H Hfs Hgf HF Hacc.
  - rewrite go_nil in H. inversion H; subst.
    refine (conj HF (conj (Ext_refl _) (conj _ (conj _ _)))).
    + intros p Hp. exact (proj1 (in_rev acc p) Hp).
    + intros fk y Hy. exact (Hacc fk y (proj2 (in_rev acc (fk, y)) Hy)).
    + intros fk e Hf. destruct Hf.
  - rewrite go_cons in H.
    destruct (Hfs fk e (or_introl eq_refl)) as [Hent HinF].
    revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n' st e (t_fk fk t))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (IH st e (t_fk fk t) st1 b P Ea Hent Hgf HF) as [HF1 [Ext1 _]].
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q st1 e (t_fk fk t))
      as [[st2 [y|]]|w] eqn:Enf; intro H; try discriminate H.
    destruct HF1 as [HI1 [HG1 HK1]].
    destruct (nf0_ok q gens (sch_fks sc) st1 e (t_fk fk t) st2 (Some y) Enf HI1 Hent Hgf)
      as [HI2 [R2 [F2 [L2 [[n2 N2] [_ Hsome]]]]]].
    destruct (Hsome y eq_refl) as [[ty Hty] _].
    assert (HF2 : Full q gens sc P st2).
    { split; [exact HI2 | split].
      - exact (GFR_cong st1 st2 (eq_sym R2) HG1).
      - exact (Fks_cong sc P st1 st2 (eq_sym R2) (eq_sym F2) (eq_sym L2) HK1). }
    assert (Ext12 : Ext st1 st2).
    { unfold Ext. split; [|split; [|split]].
      - exists []. rewrite R2, app_nil_r. reflexivity.
      - exists n2. exact N2.
      - exists []. rewrite F2, app_nil_r. reflexivity.
      - rewrite L2. apply le_n. }
    assert (Ext02 : Ext st st2) by exact (Ext_trans _ _ _ Ext1 Ext12).
    assert (Hacc2 : forall fk0 y0, In (fk0, y0) ((fk, y) :: acc) ->
              exists e0 ty0, In (fk0, e0) F /\ In (y0, (e0, ty0)) (st_rows st2)).
    { intros fk0 y0 [E|Hin].
      - inversion E; subst. exists e, ty. split; assumption.
      - destruct (Hacc fk0 y0 Hin) as [e0 [ty0 [Hf Hr]]].
        exists e0, ty0. split; [exact Hf | exact (Ext_rows _ _ _ Ext02 Hr)]. }
    destruct (IHfs st2 ((fk, y) :: acc) st3 m H
                (fun fk0 e0 h => Hfs fk0 e0 (or_intror h)) Hgf HF2 Hacc2)
      as [HF3 [Ext3 [Hacc3 [Hm3 Hfs3]]]].
    refine (conj HF3 (conj (Ext_trans _ _ _ Ext02 Ext3) (conj _ (conj Hm3 _)))).
    + intros p Hp. apply Hacc3. right. exact Hp.
    + intros fk0 e0 [E|Hin].
      * inversion E; subst. exists y, ty. split.
        -- apply Hacc3. left. reflexivity.
        -- exact (Ext_rows _ _ _ Ext3 Hty).
      * exact (Hfs3 fk0 e0 Hin).
Qed.

Lemma add_ok (q : QF) (sc : SC) (gens : list (Gen * En)) :
  forall n, AddOK q sc gens n.
Proof.
  induction n as [|n' IH]; unfold AddOK; intros st en t st' b P H Hent Hgf HF.
  - rewrite add_zero in H. discriminate H.
  - rewrite add_succ in H.
    destruct (st_steps st) as [|k] eqn:Hk; [discriminate H|].
    destruct HF as [HI [HG HK]].
    assert (HI0 : Inv q gens (sch_fks sc) (dec1 st k)).
    { exact (Inv_eq q gens (sch_fks sc) st (dec1 st k) eq_refl eq_refl eq_refl HI). }
    revert H.
    destruct (nf0 En_eq_dec Fk_eq_dec Gen_eq_dec q (dec1 st k) en t)
      as [[st1 [y|]]|w] eqn:E1; intro H; try discriminate H.
    + (* the term already had a row *)
      inversion H; subst st' b.
      destruct (nf0_ok q gens (sch_fks sc) _ en t st1 (Some y) E1 HI0 Hent Hgf)
        as [HI1 [R1 [F1 [L1 [[n1 N1] [_ Hs]]]]]].
      destruct (Hs y eq_refl) as [_ [y' Hy']].
      refine (conj _ (conj _ (ex_intro _ y' Hy'))).
      * split; [exact HI1 | split].
        -- exact (GFR_cong st st1 (eq_sym R1) HG).
        -- exact (Fks_cong sc P st st1 (eq_sym R1) (eq_sym F1) (eq_sym L1) HK).
      * unfold Ext. split; [|split; [|split]].
        -- exists []. rewrite R1, app_nil_r. reflexivity.
        -- exists n1. exact N1.
        -- exists []. rewrite F1, app_nil_r. reflexivity.
        -- rewrite L1. cbn. apply le_n.
    + (* a new row *)
      destruct (nf0_ok q gens (sch_fks sc) _ en t st1 None E1 HI0 Hent Hgf)
        as [HI1 [R1 [F1 [L1 [[n1 N1] [Hn _]]]]]].
      destruct (Hn eq_refl) as [Hst1 [Hlk Hscan]].
      assert (Hr : st_rows st1 = st_rows st) by (rewrite Hst1; reflexivity).
      assert (Hf : st_fks st1 = st_fks st) by (rewrite Hst1; reflexivity).
      assert (Hl : st_fresh st1 = st_fresh st) by (rewrite Hst1; reflexivity).
      assert (Hnf : st_nfs st1 = st_nfs st) by (rewrite Hst1; reflexivity).
      assert (HF1 : Full q gens sc P st1).
      { split; [exact HI1 | split].
        - exact (GFR_cong st st1 (eq_sym Hr) HG).
        - exact (Fks_cong sc P st st1 (eq_sym Hr) (eq_sym Hf) (eq_sym Hl) HK). }
      destruct HF1 as [_ [_ HK1]].
      assert (Hscan' : forall x r, In (x, r) (rows_of En_eq_dec (st_rows st1) en) ->
                         q [] t r = d_not_equal).
      { rewrite Hr. exact Hscan. }
      assert (Hlk' : nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs st1) = None).
      { rewrite Hnf. exact Hlk. }
      assert (HI2 := Inv_newrow q gens (sch_fks sc) st1 en t HI1 Hent Hscan').
      assert (HG2 : GFR (newst st1 en t)).
      { apply GFR_newrow; [|exact Hgf].
        exact (GFR_cong st st1 (eq_sym Hr) HG). }
      assert (HK2 := Fks_newrow sc P st1 en t HK1).
      revert H.
      destruct (go_ref q sc n' t (fks_from En_eq_dec Fk_eq_dec sc en) (newst st1 en t) [])
        as [[st3 m]|w] eqn:E3; intro H; [|discriminate H].
      inversion H; subst st' b.
      destruct (go_ok q sc gens n' IH t (fks_from En_eq_dec Fk_eq_dec sc en)
                  (st_fresh st1 :: P) (fks_from En_eq_dec Fk_eq_dec sc en)
                  (newst st1 en t) [] st3 m E3
                  (fun fk e h => conj (fks_from_ent gens sc en e fk t h) h)
                  Hgf (conj HI2 (conj HG2 HK2))
                  (fun fk y h => match h with end))
        as [HF3 [Ext3 [_ [Hm3 Hfs3]]]].
      destruct HF3 as [HI3 [HG3 HK3]].
      assert (Hxnot : ~ In (st_fresh st1) P).
      { intro h. pose proof (proj1 (proj2 HK1) _ h). lia. }
      assert (Hlt : st_fresh st1 < st_fresh st3).
      { pose proof (proj2 (proj2 (proj2 Ext3))) as Hle.
        unfold newst in Hle. cbn [st_fresh] in Hle. lia. }
      assert (Hrow : In (st_fresh st1, (en, t)) (st_rows st3)).
      { apply (Ext_rows (newst st1 en t) st3 _ Ext3).
        unfold newst. cbn [st_rows]. apply in_or_app. right. left. reflexivity. }
      assert (Huniq : forall e t', In (st_fresh st1, (e, t')) (st_rows st3) -> e = en).
      { intros e t' Hin. destruct HI3 as [[A [B [C D]]] E].
        exact (proj1 (D _ _ _ _ _ Hin Hrow)). }
      assert (Hm : forall fk e2, In (fk, e2) (fks_from En_eq_dec Fk_eq_dec sc en) ->
                exists y ty, key_lookup Fk_eq_dec fk m = Some y /\ In (y, (e2, ty)) (st_rows st3)).
      { intros fk e2 Hf2. destruct (Hfs3 fk e2 Hf2) as [y [ty [Hy Hr3]]].
        destruct (key_lookup_has _ _ Fk_eq_dec fk m y Hy) as [y' Hy'].
        pose proof (key_lookup_in _ _ Fk_eq_dec fk m y' Hy') as Hy'in.
        destruct (Hm3 fk y' Hy'in) as [e0 [ty0 [Hf0 Hr0]]].
        pose proof (fks_from_func sc en e0 e2 fk Hf0 Hf2) as ->.
        exists y', ty0. split; assumption. }
      pose proof (Fks_finish sc P (st_fresh st1) en t st3 m HK3 Hxnot Hlt Hrow Huniq Hm) as HK4.
      refine (conj (conj _ (conj _ HK4)) (conj _ _)).
      * exact (Inv_eq q gens (sch_fks sc) st3 (finst st3 (st_fresh st1) m) eq_refl eq_refl eq_refl HI3).
      * exact (GFR_cong st3 (finst st3 (st_fresh st1) m) eq_refl HG3).
      * (* Ext *)
        assert (Ext0 : Ext st (newst st1 en t)).
        { unfold Ext, newst. cbn [st_rows st_nfs st_fks st_fresh].
          split; [|split; [|split]].
          - exists [(st_fresh st1, (en, t))]. rewrite Hr. reflexivity.
          - exists [(t, st_fresh st1)]. rewrite Hnf. reflexivity.
          - exists []. rewrite Hf, app_nil_r. reflexivity.
          - lia. }
        assert (Ext4 : Ext st3 (finst st3 (st_fresh st1) m)).
        { unfold Ext, finst. cbn [st_rows st_nfs st_fks st_fresh].
          split; [|split; [|split]].
          - exists []. rewrite app_nil_r. reflexivity.
          - exists []. rewrite app_nil_r. reflexivity.
          - exists [(st_fresh st1, m)]. reflexivity.
          - apply le_n. }
        exact (Ext_trans _ _ _ (Ext_trans _ _ _ Ext0 Ext3) Ext4).
      * exists (st_fresh st1).
        assert (Hl1 : nfs_lookup Fk_eq_dec Gen_eq_dec t (st_nfs (newst st1 en t)) = Some (st_fresh st1)).
        { unfold newst. cbn [st_nfs]. apply nfs_lookup_app_new; assumption. }
        exact (Ext_nfs_lookup _ _ _ _ Ext3 Hl1).
Qed.


(* ------------------------------------------------------------------ *)
(* saturate1, sat_loop, saturate.                                       *)
(* ------------------------------------------------------------------ *)

Definition lg_ref (q : QF) (sc : SC) (n : nat)
    : list (Gen * En) -> SS -> bool -> RUN (SS * bool) :=
  fix loop_gens (gs : list (Gen * En)) (st : SS) (ch : bool)
      : RUN (SS * bool) :=
    match gs with
    | [] => run_ok (st, ch)
    | (g, en) :: gs' =>
        match add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en (t_gen g) with
        | run_stop w => run_stop w
        | run_ok (st, b) => loop_gens gs' st (orb ch b)
        end
    end.

Definition lr_ref (q : QF) (sc : SC) (n : nat)
    : Fk -> En -> list (nat * TM) -> SS -> bool -> RUN (SS * bool) :=
  fix loop_rows (fk : Fk) (e2 : En) (rs : list (nat * TM))
      (st : SS) (ch : bool) : RUN (SS * bool) :=
    match rs with
    | [] => run_ok (st, ch)
    | (_, r) :: rs' =>
        match add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r) with
        | run_stop w => run_stop w
        | run_ok (st, b) => loop_rows fk e2 rs' st (orb ch b)
        end
    end.

Definition lf_ref (q : QF) (sc : SC) (n : nat)
    : list (Fk * (En * En)) -> SS -> bool -> RUN (SS * bool) :=
  fix loop_fks (fs : list (Fk * (En * En))) (st : SS) (ch : bool)
      : RUN (SS * bool) :=
    match fs with
    | [] => run_ok (st, ch)
    | (fk, (e1, e2)) :: fs' =>
        match lr_ref q sc n fk e2 (rows_of En_eq_dec (st_rows st) e1) st ch with
        | run_stop w => run_stop w
        | run_ok (st, ch) => loop_fks fs' st ch
        end
    end.

Lemma lg_nil q sc n st ch : lg_ref q sc n [] st ch = run_ok (st, ch).
Proof. reflexivity. Qed.

Lemma lg_cons (q : QF) (sc : SC) (n : nat) (g : Gen) (en : En) gs' (st : SS) (ch : bool) :
  lg_ref q sc n ((g, en) :: gs') st ch =
  match add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en (t_gen g) with
  | run_stop w => run_stop w
  | run_ok (st, b) => lg_ref q sc n gs' st (orb ch b)
  end.
Proof. reflexivity. Qed.

Lemma lr_nil (q : QF) (sc : SC) (n : nat) fk e2 (st : SS) ch :
  lr_ref q sc n fk e2 [] st ch = run_ok (st, ch).
Proof. reflexivity. Qed.

Lemma lr_cons (q : QF) (sc : SC) (n : nat) fk e2 (x : nat) (r : TM) rs' (st : SS) (ch : bool) :
  lr_ref q sc n fk e2 ((x, r) :: rs') st ch =
  match add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r) with
  | run_stop w => run_stop w
  | run_ok (st, b) => lr_ref q sc n fk e2 rs' st (orb ch b)
  end.
Proof. reflexivity. Qed.

Lemma lf_nil (q : QF) (sc : SC) (n : nat) (st : SS) ch : lf_ref q sc n [] st ch = run_ok (st, ch).
Proof. reflexivity. Qed.

Lemma lf_cons (q : QF) (sc : SC) (n : nat) fk e1 e2 fs' (st : SS) (ch : bool) :
  lf_ref q sc n ((fk, (e1, e2)) :: fs') st ch =
  match lr_ref q sc n fk e2 (rows_of En_eq_dec (st_rows st) e1) st ch with
  | run_stop w => run_stop w
  | run_ok (st, ch) => lf_ref q sc n fs' st ch
  end.
Proof. reflexivity. Qed.

Lemma saturate1_eq (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat) (st : SS) :
  saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st =
  match lg_ref q sc n (first_keys Gen_eq_dec (col_gens C)) st false with
  | run_stop w => run_stop w
  | run_ok (st, ch) => lf_ref q sc n (first_keys Fk_eq_dec (sch_fks sc)) st ch
  end.
Proof. reflexivity. Qed.

Lemma sat_loop_zero (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat) (st : SS) :
  sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n O st = run_stop ss_out_of_steps.
Proof. reflexivity. Qed.

Lemma sat_loop_succ (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n r : nat) (st : SS) :
  sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n (S r) st =
  match saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st with
  | run_stop w => run_stop w
  | run_ok (st, true) => sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n r st
  | run_ok (st, false) => run_ok st
  end.
Proof. reflexivity. Qed.

Lemma lg_ok (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat) (HA : AddOK q sc gens n) :
  forall gs (st : SS) ch st' ch',
    lg_ref q sc n gs st ch = run_ok (st', ch') ->
    (forall g en, In (g, en) gs -> key_lookup Gen_eq_dec g gens = Some en) ->
    Full q gens sc [] st ->
    Full q gens sc [] st' /\ Ext st st' /\
    (forall g en, In (g, en) gs ->
       exists y, nfs_lookup Fk_eq_dec Gen_eq_dec (t_gen g) (st_nfs st') = Some y).
Proof.
  intro gs. induction gs as [|[g en] gs' IHgs]; intros st ch st' ch' H Hg HF.
  - rewrite lg_nil in H. inversion H; subst.
    refine (conj HF (conj (Ext_refl _) _)). intros g en Hin. destruct Hin.
  - rewrite lg_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st en (t_gen g))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    assert (Hent : ent_of gens (sch_fks sc) (t_gen g) = Some en)
      by exact (Hg g en (or_introl eq_refl)).
    destruct (HA st en (t_gen g) st1 b [] Ea Hent I HF) as [HF1 [Ext1 [y Hy]]].
    destruct (IHgs st1 (orb ch b) st' ch' H
                (fun g0 e0 h => Hg g0 e0 (or_intror h)) HF1)
      as [HF2 [Ext2 Hs]].
    refine (conj HF2 (conj (Ext_trans _ _ _ Ext1 Ext2) _)).
    intros g0 e0 [E|Hin].
    + inversion E; subst. exists y. exact (Ext_nfs_lookup _ _ _ _ Ext2 Hy).
    + exact (Hs g0 e0 Hin).
Qed.

Lemma lr_ok (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat) (HA : AddOK q sc gens n)
    (fk : Fk) (e2 : En) (Hent : forall r, ent_of gens (sch_fks sc) (t_fk fk r) = Some e2) :
  forall rs (st : SS) ch st' ch',
    lr_ref q sc n fk e2 rs st ch = run_ok (st', ch') ->
    (forall x r, In (x, r) rs -> gf r) ->
    Full q gens sc [] st ->
    Full q gens sc [] st' /\ Ext st st'.
Proof.
  intro rs. induction rs as [|[x r] rs' IHrs]; intros st ch st' ch' H Hg HF.
  - rewrite lr_nil in H. inversion H; subst. exact (conj HF (Ext_refl _)).
  - rewrite lr_cons in H. revert H.
    destruct (add En_eq_dec Fk_eq_dec Gen_eq_dec q sc n st e2 (t_fk fk r))
      as [[st1 b]|w] eqn:Ea; intro H; [|discriminate H].
    destruct (HA st e2 (t_fk fk r) st1 b [] Ea (Hent r) (Hg x r (or_introl eq_refl)) HF)
      as [HF1 [Ext1 _]].
    destruct (IHrs st1 (orb ch b) st' ch' H (fun x0 r0 h => Hg x0 r0 (or_intror h)) HF1)
      as [HF2 Ext2].
    exact (conj HF2 (Ext_trans _ _ _ Ext1 Ext2)).
Qed.

Lemma lf_ok (q : QF) (sc : SC) (gens : list (Gen * En)) (n : nat) (HA : AddOK q sc gens n) :
  forall fs (st : SS) ch st' ch',
    lf_ref q sc n fs st ch = run_ok (st', ch') ->
    (forall fk e1 e2, In (fk, (e1, e2)) fs -> key_lookup Fk_eq_dec fk (sch_fks sc) = Some (e1, e2)) ->
    Full q gens sc [] st ->
    Full q gens sc [] st' /\ Ext st st'.
Proof.
  intro fs. induction fs as [|[fk [e1 e2]] fs' IHfs]; intros st ch st' ch' H Hk HF.
  - rewrite lf_nil in H. inversion H; subst. exact (conj HF (Ext_refl _)).
  - rewrite lf_cons in H. revert H.
    destruct (lr_ref q sc n fk e2 (rows_of En_eq_dec (st_rows st) e1) st ch)
      as [[st1 ch1]|w] eqn:Er; intro H; [|discriminate H].
    pose proof (Hk fk e1 e2 (or_introl eq_refl)) as Hfk.
    pose proof HF as HF0. destruct HF0 as [HI [HG HK]].
    destruct (lr_ok q sc gens n HA fk e2
                (fun r => ltac:(unfold ent_of; rewrite Hfk; reflexivity))
                _ st ch st1 ch1 Er
                (fun x r h => HG x e1 r (rows_of_in En_eq_dec _ _ _ _ h))
                HF)
      as [HF1 Ext1].
    destruct (IHfs st1 ch1 st' ch' H (fun fk0 a b h => Hk fk0 a b (or_intror h)) HF1)
      as [HF2 Ext2].
    exact (conj HF2 (Ext_trans _ _ _ Ext1 Ext2)).
Qed.

Lemma saturate1_ok (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddOK q sc (col_gens C) n) (st st' : SS) (b : bool) :
  saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st = run_ok (st', b) ->
  Full q (col_gens C) sc [] st ->
  Full q (col_gens C) sc [] st' /\ Ext st st' /\
  (forall g en, In (g, en) (first_keys Gen_eq_dec (col_gens C)) ->
     exists y, nfs_lookup Fk_eq_dec Gen_eq_dec (t_gen g) (st_nfs st') = Some y).
Proof.
  intros H HF. rewrite saturate1_eq in H. revert H.
  destruct (lg_ref q sc n (first_keys Gen_eq_dec (col_gens C)) st false)
    as [[st1 ch1]|w] eqn:Eg; intro H; [|discriminate H].
  destruct (lg_ok q sc (col_gens C) n HA _ st false st1 ch1 Eg
              (fun g en h => first_keys_key _ _ Gen_eq_dec _ _ _ h) HF)
    as [HF1 [Ext1 Hs]].
  destruct (lf_ok q sc (col_gens C) n HA _ st1 ch1 st' b H
              (fun fk e1 e2 h => first_keys_key _ _ Fk_eq_dec _ _ _ h) HF1)
    as [HF2 Ext2].
  refine (conj HF2 (conj (Ext_trans _ _ _ Ext1 Ext2) _)).
  intros g en Hin. destruct (Hs g en Hin) as [y Hy].
  exists y. exact (Ext_nfs_lookup _ _ _ _ Ext2 Hy).
Qed.

Lemma sat_loop_ok (q : QF) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (HA : AddOK q sc (col_gens C) n) :
  forall rounds (st st' : SS),
    sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n rounds st = run_ok st' ->
    Full q (col_gens C) sc [] st ->
    Full q (col_gens C) sc [] st' /\
    (forall g en, In (g, en) (first_keys Gen_eq_dec (col_gens C)) ->
       exists y, nfs_lookup Fk_eq_dec Gen_eq_dec (t_gen g) (st_nfs st') = Some y).
Proof.
  intro rounds. induction rounds as [|r IHr]; intros st st' H HF.
  - rewrite sat_loop_zero in H. discriminate H.
  - rewrite sat_loop_succ in H. revert H.
    destruct (saturate1 En_eq_dec Fk_eq_dec Gen_eq_dec q sc C n st)
      as [[st1 [|]]|w] eqn:Es; intro H; try discriminate H.
    + destruct (saturate1_ok q sc C n HA st st1 true Es HF) as [HF1 [_ _]].
      exact (IHr st1 st' H HF1).
    + inversion H; subst st1.
      destruct (saturate1_ok q sc C n HA st st' false Es HF) as [HF1 [_ Hs]].
      exact (conj HF1 Hs).
Qed.

Lemma Full_init (q : QF) gens (sc : SC) (fuel : nat) :
  Full q gens sc [] (mk_sat_state [] [] [] 0 fuel).
Proof.
  unfold Full, Inv, Good, EntOK, GFR, FksInv. cbn [st_rows st_fks st_nfs st_fresh].
  repeat split; intros; simpl in *; contradiction.
Qed.

Lemma saturate_inv
    (d : decider V Ty En Sym Fk Att Gen Sk Obj (collage V Ty En Sym Fk Att Gen Sk Obj))
    (fuel : nat) (sc : SC) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  saturate En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C = run_ok T ->
  exists Z q st,
    sat_en_collage sc C = run_ok Z /\ d fuel Z = built_ok q /\
    T = mk_sat_tables (st_rows st) (st_fks st) (st_nfs st) /\
    Full q (col_gens C) sc [] st /\
    (forall g en, In (g, en) (first_keys Gen_eq_dec (col_gens C)) ->
       exists y, nfs_lookup Fk_eq_dec Gen_eq_dec (t_gen g) (st_nfs st) = Some y).
Proof.
  intro H. unfold saturate in H. revert H.
  destruct (sat_en_collage sc C) as [Z|w] eqn:EZ; [|intro H; discriminate H].
  destruct (d fuel Z) as [q|why] eqn:Ed; [|intro H; discriminate H].
  destruct (sat_loop En_eq_dec Fk_eq_dec Gen_eq_dec q sc C fuel (S fuel)
              (mk_sat_state [] [] [] 0 fuel)) as [st|w] eqn:EL; [|intro H; discriminate H].
  intro H. inversion H; subst T.
  destruct (sat_loop_ok q sc C fuel (add_ok q sc (col_gens C) fuel) _ _ st EL
              (Full_init q (col_gens C) sc fuel)) as [HF Hs].
  exists Z, q, st. refine (conj eq_refl (conj Ed (conj eq_refl (conj HF Hs)))).
Qed.

End Inv.

(* ------------------------------------------------------------------ *)
(* The four propositions.                                               *)
(* ------------------------------------------------------------------ *)

Lemma saturate_rows_not_equal_proof : saturate_rows_not_equal.
Proof.
  unfold saturate_rows_not_equal.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C Z q T
         x y en tx ty HZ Hd H Hx Hy Hxy.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T H)
    as [Z0 [q0 [st [HZ0 [Hd0 [HT [HF _]]]]]]].
  rewrite HZ in HZ0. injection HZ0 as <-.
  rewrite Hd in Hd0. injection Hd0 as <-.
  subst T.
  destruct HF as [[[A [B [C0 D]]] E] _].
  exact (B x en tx y en ty Hx Hy Hxy eq_refl).
Qed.

Lemma saturate_nfs_established_proof : saturate_nfs_established.
Proof.
  unfold saturate_nfs_established.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C Z q T
         t x HZ Hd H Hin.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T H)
    as [Z0 [q0 [st [HZ0 [Hd0 [HT [HF _]]]]]]].
  rewrite HZ in HZ0. injection HZ0 as <-.
  rewrite Hd in Hd0. injection Hd0 as <-.
  subst T.
  destruct HF as [[[A [B [C0 D]]] E] _].
  exact (C0 t x Hin).
Qed.

Lemma saturate_fk_total_proof : saturate_fk_total.
Proof.
  unfold saturate_fk_total.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T
         x en e2 tx fk H Hx Hfk.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T H)
    as [Z0 [q0 [st [HZ0 [Hd0 [HT [HF _]]]]]]].
  subst T.
  destruct HF as [_ [_ [_ [_ H3]]]].
  assert (Hf : In (fk, e2) (fks_from En_eq_dec Fk_eq_dec sc en)).
  { unfold fks_from. apply in_map_iff. exists (fk, (en, e2)). split; [reflexivity|].
    apply filter_In. split; [exact Hfk|]. simpl.
    destruct (En_eq_dec en en) as [_|N]; [reflexivity | exfalso; apply N; reflexivity]. }
  destruct (H3 x en tx Hx (fun h => h)) as [m [Hm Hall]].
  destruct (Hall fk e2 Hf) as [y [ty [Hy Hr]]].
  exists y, ty. split; [|exact Hr].
  unfold sat_fk. cbn [sat_fks]. rewrite Hm. exact Hy.
Qed.

Lemma saturate_gens_have_rows_proof : saturate_gens_have_rows.
Proof.
  unfold saturate_gens_have_rows.
  intros V Ty En Sym Fk Att Gen Sk Obj En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T
         g en H Hg.
  destruct (saturate_inv En_eq_dec Fk_eq_dec Gen_eq_dec d fuel sc C T H)
    as [Z0 [q0 [st [HZ0 [Hd0 [HT [HF Hs]]]]]]].
  subst T.
  destruct (Hs g en Hg) as [y Hy].
  destruct HF as [[[A [B [C0 D]]] E] _].
  pose proof (nfs_lookup_some Fk_eq_dec Gen_eq_dec _ _ _ Hy) as Hin.
  destruct (C0 _ _ Hin) as [e [tx [Hr _]]].
  pose proof (E _ _ _ _ Hin Hr) as Hent.
  unfold ent_of in Hent.
  rewrite (first_keys_key _ _ Gen_eq_dec _ _ _ Hg) in Hent.
  injection Hent as <-.
  exists y, tx. split; [exact Hy | exact Hr].
Qed.
