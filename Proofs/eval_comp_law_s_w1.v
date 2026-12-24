(* Step ecl_s_w1: the renamed copy of Q1's WHERE holds on a composite
   tuple exactly when each sub-row satisfies its Q1 WHERE. *)
From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Proofs.eval_comp_law_iface Spec.eval_query_comp
  Proofs.eval_query_comp_core Proofs.eval_query_comp_decl Proofs.base_term.
Import Proofs.eval_comp_law_iface.
Set Warnings "-register-all".


(* bind with a Some-wrapping continuation *)
Lemma w1_bind_some {V Ty Sym En1 Fk1 Att1 EE FF AAA Gen Sk Obj X Y : Type}
    (m : eval_run V Ty Sym En1 Fk1 Att1 EE FF AAA Gen Sk Obj (option X))
    (F : X -> Y) (l0 : Y) :
  ev_bind m (fun o => match o with
                      | None => ev_ok None
                      | Some u => ev_ok (Some (F u))
                      end) = ev_ok (Some l0)
  <-> exists u, m = ev_ok (Some u) /\ l0 = F u.
Proof.
  destruct m as [[u|]|w]; cbn [ev_bind]; split; intro H.
  - injection H as H. exists u. split; [reflexivity|]. symmetry; exact H.
  - destruct H as [u' [H1 H2]]. injection H1 as <-. rewrite H2. reflexivity.
  - discriminate.
  - destruct H as [u' [H1 H2]]. discriminate.
  - discriminate.
  - destruct H as [u' [H1 H2]]. discriminate.
Qed.

Section W1Go.
  Variables V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.

  Local Abbreviation tm := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation rowA := (eval_row V Ty EA Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation trA := (ev_trans1 V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj V_eq_dec T).
  Local Abbreviation okA := (@ev_ok V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj).

  (* the argument-list reader of ev_trans1 *)
  Fixpoint w1_goA (r : rowA) (done : list V) (ts : list qtm)
      : eval_run V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj (option (list tm)) :=
    match ts with
    | [] => ev_ok (Some [])
    | u :: us =>
        ev_bind (trA r done u) (fun o =>
          match o with
          | None => ev_ok None
          | Some u' =>
              ev_bind (w1_goA r done us) (fun o' =>
                match o' with
                | None => ev_ok None
                | Some us' => ev_ok (Some (u' :: us'))
                end)
          end)
    end.

  Lemma w1_trA_sym (r : rowA) (done : list V) (f : Sym) (args : list qtm) :
    trA r done (t_sym _ _ _ _ _ _ _ _ f args) =
    ev_bind (w1_goA r done args) (fun o =>
      match o with
      | None => ev_ok None
      | Some args' => ev_ok (Some (t_sym _ _ _ _ _ _ _ _ f args'))
      end).
  Proof.
    cbn [ev_trans1]. f_equal.
    induction args as [|a l IH]; [reflexivity|].
    cbn [w1_goA]. rewrite <- IH. reflexivity.
  Qed.

  Lemma w1_goA_iff (r : rowA) (done : list V) (ts : list qtm) :
    forall us, w1_goA r done ts = ev_ok (Some us)
    <-> Forall2 (fun a u => trA r done a = ev_ok (Some u)) ts us.
  Proof.
    induction ts as [|a ts IH]; intros [|u us]; cbn [w1_goA]; split; intro H.
    - constructor.
    - reflexivity.
    - discriminate.
    - inversion H.
    - destruct (trA r done a) as [[u'|]|w] eqn:Ea; cbn [ev_bind] in H; try discriminate.
      destruct (w1_goA r done ts) as [[us'|]|w] eqn:Et; cbn [ev_bind] in H; discriminate.
    - inversion H.
    - destruct (trA r done a) as [[u'|]|w] eqn:Ea; cbn [ev_bind] in H; try discriminate.
      destruct (w1_goA r done ts) as [[us'|]|w] eqn:Et; cbn [ev_bind] in H; try discriminate.
      injection H as <- <-. constructor; [exact Ea|]. apply IH. reflexivity.
    - inversion H as [|a' u' ts' us' Ha Hr]; subst.
      rewrite Ha. cbn [ev_bind]. apply IH in Hr. rewrite Hr. reflexivity.
  Qed.
End W1Go.

Section W1Rn.
  Variables V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Local Abbreviation rn := (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation QE := (Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).

  Fixpoint w1_rgo (b : bool) (f : V -> V + QE) (ts : list qtm) : list qtm + QE :=
    match ts with
    | [] => inl []
    | x :: l' =>
        match rn b f x with
        | inr er => inr er
        | inl x' =>
            match w1_rgo b f l' with
            | inr er => inr er
            | inl xs => inl (x' :: xs)
            end
        end
    end.

  Lemma w1_rn_sym (b : bool) (f : V -> V + QE) (g : Sym) (args : list qtm) :
    rn b f (t_sym _ _ _ _ _ _ _ _ g args) =
    match w1_rgo b f args with
    | inr er => inr er
    | inl xs => inl (t_sym _ _ _ _ _ _ _ _ g xs)
    end.
  Proof.
    cbn [Spec.eval_query_comp.qc_rename].
    assert (G : forall ts, (fix go (l : list qtm) : list qtm + QE :=
        match l with
        | [] => inl []
        | x :: l' =>
            match rn b f x with
            | inr er => inr er
            | inl x' => match go l' with
                        | inr er => inr er
                        | inl xs => inl (x' :: xs)
                        end
            end
        end) ts = w1_rgo b f ts).
    { induction ts as [|a l IH]; [reflexivity|]. cbn [w1_rgo]. rewrite <- IH. reflexivity. }
    rewrite G. reflexivity.
  Qed.

  Lemma w1_rgo_inv (b : bool) (f : V -> V + QE) (ts xs : list qtm) :
    w1_rgo b f ts = inl xs -> Forall2 (fun a x => rn b f a = inl x) ts xs.
  Proof.
    revert xs. induction ts as [|a ts IH]; intros xs H; cbn [w1_rgo] in H.
    - injection H as <-. constructor.
    - destruct (rn b f a) as [a'|er] eqn:Ha; [|discriminate].
      destruct (w1_rgo b f ts) as [us|er] eqn:Hu; [|discriminate].
      injection H as <-. constructor; [exact Ha | exact (IH _ eq_refl)].
  Qed.
End W1Rn.

Section W1Main.
  Variables V Ty Sym En1 Fk1 Att1 EA FA AA EB FB AB Gen Sk Obj Cls : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable rA : eval_row V Ty EA Sym Fk1 Att1 Gen Sk Obj.
  Variable rB : eval_row V Ty EB Sym Fk1 Att1 Gen Sk Obj.
  Variables dA dB : list V.
  Variable f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym EB FB AB EA FA AA Obj Cls.

  Local Abbreviation trA := (ev_trans1 V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj V_eq_dec T rA dA).
  Local Abbreviation trB := (ev_trans1 V Ty Sym En1 Fk1 Att1 EB FB AB Gen Sk Obj V_eq_dec T rB dB).
  Local Abbreviation okA := (@ev_ok V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj).
  Local Abbreviation okB := (@ev_ok V Ty Sym En1 Fk1 Att1 EB FB AB Gen Sk Obj).
  Local Abbreviation rn := (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls).

  Hypothesis Hf : forall x w, f x = inl w ->
    ev_mem V V_eq_dec x dB = true /\ ev_mem V V_eq_dec w dA = true /\
    exists c, ev_cell V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj V_eq_dec rA w = ev_ok c
           /\ ev_cell V Ty Sym En1 Fk1 Att1 EB FB AB Gen Sk Obj V_eq_dec rB x = ev_ok c.

  Lemma w1_list_iff (args xs : list (q_term V Ty Sym Fk1 Att1 Obj)) :
    Forall2 (fun a x => rn true f a = inl x) args xs ->
    Forall (fun a => forall t', rn true f a = inl t' ->
              forall l, trA t' = okA (Some l) <-> trB a = okB (Some l)) args ->
    forall us, Forall2 (fun x u => trA x = okA (Some u)) xs us
           <-> Forall2 (fun a u => trB a = okB (Some u)) args us.
  Proof.
    intro H2. induction H2 as [|a x args xs Hax H2 IH]; intros HF us.
    - destruct us; split; intro H; inversion H; constructor.
    - inversion HF as [|a' args' Ha HF']; subst.
      destruct us as [|u us]; split; intro H; inversion H as [|x' u' xs' us' Hx Hr]; subst;
        try (constructor; [apply (Ha x Hax); exact Hx | apply (IH HF'); exact Hr]).
      all: try (constructor; [apply (Ha x Hax); exact Hx | apply (IH HF'); exact Hr]).
  Qed.

  Lemma w1_trans (t : q_term V Ty Sym Fk1 Att1 Obj) :
    forall t', rn true f t = inl t' ->
    forall l, trA t' = okA (Some l) <-> trB t = okB (Some l).
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj _ _ _ _ _ _ _ _).
    - intros x t' H. cbn [Spec.eval_query_comp.qc_rename] in H.
      injection H as <-. intro l. cbn [ev_trans1]. split; discriminate.
    - intros g args IH t' H l.
      rewrite w1_rn_sym in H.
      destruct (w1_rgo V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls true f args) as [xs|er] eqn:Hr;
        [|discriminate].
      injection H as <-.
      apply w1_rgo_inv in Hr.
      rewrite w1_trA_sym, w1_trA_sym.
      pose proof (w1_bind_some (w1_goA V Ty Sym En1 Fk1 Att1 EA FA AA Gen Sk Obj V_eq_dec T rA dA xs)
        (fun a => t_sym V Ty Sym Fk1 Att1 Gen Sk Obj g a) l) as H1.
      pose proof (w1_bind_some (w1_goA V Ty Sym En1 Fk1 Att1 EB FB AB Gen Sk Obj V_eq_dec T rB dB args)
        (fun a => t_sym V Ty Sym Fk1 Att1 Gen Sk Obj g a) l) as H2.
      cbv beta in H1, H2. rewrite H1, H2.
      split; intros [us [Hus Hl]]; exists us; (split; [|exact Hl]).
      + apply w1_goA_iff in Hus. apply w1_goA_iff.
        apply (proj1 (w1_list_iff args xs Hr IH us)). exact Hus.
      + apply w1_goA_iff in Hus. apply w1_goA_iff.
        apply (proj2 (w1_list_iff args xs Hr IH us)). exact Hus.
    - intros a arg IH t' H l. cbn [Spec.eval_query_comp.qc_rename] in H.
      destruct (rn true f arg) as [u'|er] eqn:Hu; [|discriminate].
      injection H as <-. cbn [ev_trans1].
      pose proof (w1_bind_some (trA u') (fun u => t_att V Ty Sym Fk1 Att1 Gen Sk Obj a u) l) as H1.
      pose proof (w1_bind_some (trB arg) (fun u => t_att V Ty Sym Fk1 Att1 Gen Sk Obj a u) l) as H2.
      cbv beta in H1, H2. rewrite H1, H2.
      split; intros [u [Hu1 Hl]]; exists u; (split; [|exact Hl]).
      + apply (proj1 (IH u' eq_refl u)). exact Hu1.
      + apply (proj2 (IH u' eq_refl u)). exact Hu1.
    - intros k arg IH t' H l. cbn [Spec.eval_query_comp.qc_rename] in H.
      destruct (rn true f arg) as [u'|er] eqn:Hu; [|discriminate].
      injection H as <-. cbn [ev_trans1].
      pose proof (w1_bind_some (trA u') (fun u => t_fk V Ty Sym Fk1 Att1 Gen Sk Obj k u) l) as H1.
      pose proof (w1_bind_some (trB arg) (fun u => t_fk V Ty Sym Fk1 Att1 Gen Sk Obj k u) l) as H2.
      cbv beta in H1, H2. rewrite H1, H2.
      split; intros [u [Hu1 Hl]]; exists u; (split; [|exact Hl]).
      + apply (proj1 (IH u' eq_refl u)). exact Hu1.
      + apply (proj2 (IH u' eq_refl u)). exact Hu1.
    - intros x t' H l. cbn [Spec.eval_query_comp.qc_rename] in H.
      destruct (f x) as [w|er] eqn:Hx; [|discriminate].
      injection H as <-.
      destruct (Hf x w Hx) as [Hm1 [Hm2 [c [Hc1 Hc2]]]].
      cbn [ev_trans1]. rewrite Hm1, Hm2.
      unfold ev_cell_row. rewrite Hc1, Hc2. cbn [ev_bind].
      destruct c as [n|u]; cbn [ev_bind]; [|split; discriminate].
      unfold ev_repr. destruct (sat_repr T n) as [u|]; cbn [ev_of_option ev_bind];
        [split; intro H; injection H as H; rewrite H; reflexivity | split; discriminate].
    - intros x t' H l. cbn [Spec.eval_query_comp.qc_rename] in H.
      destruct (f x) as [w|er] eqn:Hx; [|discriminate].
      injection H as <-.
      destruct (Hf x w Hx) as [Hm1 [Hm2 [c [Hc1 Hc2]]]].
      cbn [ev_trans1]. rewrite Hm1, Hm2. rewrite Hc1, Hc2.
      cbn [ev_bind]. destruct c as [n|u]; [split; discriminate|].
      split; intro H; injection H as H; rewrite H; reflexivity.
    - intros o ty t' H l. cbn [Spec.eval_query_comp.qc_rename] in H.
      injection H as <-. cbn [ev_trans1]. split; intro H; injection H as H; rewrite H; reflexivity.
  Qed.
End W1Main.

(* ------------------------------------------------------------------ *)
(* Generic list facts.                                                 *)
(* ------------------------------------------------------------------ *)

Section W1Gen.
  Variable V : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.

  Lemma w1_mem_false x (l : list V) :
    ~ In x l -> Spec.base_term_type.mem_dec V_eq_dec x l = false.
  Proof.
    induction l as [|a l IH]; simpl; [reflexivity|]. intro H.
    destruct (V_eq_dec x a) as [E|E].
    - exfalso. apply H. left. symmetry. exact E.
    - apply IH. intro H'. apply H. right. exact H'.
  Qed.

  Lemma w1_dedup_id {X : Type} (l : list (V * X)) : forall seen,
    NoDup (map fst l) -> (forall k, In k (map fst l) -> ~ In k seen) ->
    Spec.eval_query_comp.qc_dedup V_eq_dec seen l = l.
  Proof.
    induction l as [|[x s] l IH]; intros seen Hnd Hs; simpl; [reflexivity|].
    simpl in Hnd. inversion Hnd as [|? ? Hx Hnd']; subst.
    rewrite (w1_mem_false x seen (Hs x (or_introl eq_refl))).
    f_equal. apply IH; [exact Hnd'|]. intros k Hk [E|E].
    - subst k. apply Hx. exact Hk.
    - exact (Hs k (or_intror Hk) E).
  Qed.

  Lemma w1_dedup_sub {X : Type} (l : list (V * X)) : forall seen p,
    In p (Spec.eval_query_comp.qc_dedup V_eq_dec seen l) -> In p l.
  Proof.
    induction l as [|[x s] l IH]; intros seen p H; simpl in *; [exact H|].
    destruct (Spec.base_term_type.mem_dec V_eq_dec x seen).
    - right. exact (IH _ _ H).
    - destruct H as [H|H]; [left; exact H | right; exact (IH _ _ H)].
  Qed.

  Lemma w1_iso_fwd_in iso v u w :
    Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v u = Some w -> In ((v, u), w) iso.
  Proof.
    induction iso as [|[[a b] w0] iso IH]; simpl; [discriminate|].
    destruct (V_eq_dec a v) as [->|N]; [|intro H; right; apply IH; exact H].
    destruct (V_eq_dec b u) as [->|N].
    - intro H. injection H as <-. left. reflexivity.
    - intro H. right. apply IH. exact H.
  Qed.

  Lemma w1_lookup_fun {X : Type} (g : V -> X) (L : list V) k :
    In k L ->
    Spec.base_term_type.assoc_lookup V_eq_dec k (rev (map (fun u => (u, g u)) L)) = Some (g k).
  Proof.
    rewrite <- map_rev. intro H. apply in_rev in H.
    induction (rev L) as [|a l IH]; simpl; [destruct H|].
    destruct (V_eq_dec k a) as [->|N]; [reflexivity|].
    apply IH. destruct H as [H|H]; [congruence | exact H].
  Qed.

  Lemma w1_mem_true x (l : list V) : In x l -> ev_mem V V_eq_dec x l = true.
  Proof.
    intro H. unfold ev_mem. apply existsb_exists. exists x. split; [exact H|].
    destruct (V_eq_dec x x); [reflexivity | congruence].
  Qed.
End W1Gen.

Lemma w1_nodup_fun {K A : Type} (l : list (K * A)) k a b :
  NoDup (map fst l) -> In (k, a) l -> In (k, b) l -> a = b.
Proof.
  induction l as [|[k0 a0] l IH]; simpl; [intros _ []|].
  intro Hnd. inversion Hnd as [|? ? Hx Hnd']; subst.
  intros [H1|H1] [H2|H2].
  - injection H1 as <- <-. injection H2 as <-. reflexivity.
  - exfalso. injection H1 as E1 E2. apply Hx. rewrite E1. exact (in_map fst _ _ H2).
  - exfalso. injection H2 as E1 E2. apply Hx. rewrite E1. exact (in_map fst _ _ H1).
  - exact (IH Hnd' H1 H2).
Qed.

Lemma w1_forall2_in {A B : Type} (R : A -> B -> Prop) (l : list A) (r : list B) x :
  Forall2 R l r -> In x l -> exists y, In y r /\ R x y.
Proof.
  intro H. induction H as [|a b l r Hab H IH]; [intros []|].
  intros [<-|Hx].
  - exists b. split; [left; reflexivity | exact Hab].
  - destruct (IH Hx) as [y [Hy Hr]]. exists y. split; [right; exact Hy | exact Hr].
Qed.

Lemma w1_gens_in {V Ty En : Type} (l : list (V * (En + Ty))) x en :
  In (x, en) (Spec.rel_query.qb_gens_of l) -> In (x, inl en) l.
Proof.
  induction l as [|[z [a|b]] l IH]; simpl; [intros []|..].
  - intros [H|H]; [left; injection H as <- <-; reflexivity | right; exact (IH H)].
  - intro H. right. exact (IH H).
Qed.

Lemma w1_gens_in_conv {V Ty En : Type} (l : list (V * (En + Ty))) x en :
  In (x, inl en) l -> In (x, en) (Spec.rel_query.qb_gens_of l).
Proof.
  induction l as [|[z [a|b]] l IH]; simpl; [intros []|..].
  - intros [H|H]; [left; injection H as <- <-; reflexivity | right; exact (IH H)].
  - intros [H|H]; [discriminate | exact (IH H)].
Qed.

(* ------------------------------------------------------------------ *)
(* Structure of the composite block's pairs and renamed equations.     *)
(* ------------------------------------------------------------------ *)

Section W1Struct.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable En3_eq_dec : forall x y : En3, {x = y} + {x <> y}.
  Variable nm : nat -> V.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.
  Variable e : En3.
  Variable b2 : q_block V Ty En2 Sym Fk2 Att2 Obj.
  Hypothesis Hb2 : q_block_of En3_eq_dec Q2 e = Some b2.
  Hypothesis Hnd2 : NoDup (map fst (qb_from b2)).
  Hypothesis Hsk2 : qb_sks_of (qb_from b2) = [].

  Local Abbreviation gen_blocks := (Spec.eval_query_comp.qc_gen_blocks V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation block_pairs := (Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec).
  Local Abbreviation q1_eqs := (Spec.eval_query_comp.qc_q1_eqs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls ent2_cmp V_eq_dec En2_eq_dec).
  Local Abbreviation rename_eq := (Spec.eval_query_comp.qc_rename_eq V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls).

  Definition w1_fv (iso : list (V * V * V)) (v u : V)
    : V + Spec.eval_query_comp.qc_error V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls :=
    match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v u with
    | Some w => inl w
    | None => inr (Spec.eval_query_comp.qc_no_iso e v u)
    end.

  Lemma w1_q1vars_in (b : q_block V Ty En1 Sym Fk1 Att1 Obj) q :
    In q (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec b) ->
    In (fst q) (map fst (qb_from b)).
  Proof.
    unfold Spec.eval_query_comp.qc_q1_vars. rewrite in_app_iff, !in_map_iff.
    intros [[[x en] [<- Hx]]|[[x ty] [<- Hx]]]; simpl.
    - apply (Permutation_in _ (Proofs.eval_query_comp_decl.qcd_sort_perm V ent1_cmp _)) in Hx.
      apply w1_gens_in in Hx. apply w1_dedup_sub in Hx. first [exact (in_map fst _ (x, inl en) Hx) | (exists (x, inl en); split; [reflexivity|exact Hx])].
    - apply (Permutation_in _ (Proofs.eval_query_comp_decl.qcd_sort_perm V entT_cmp _)) in Hx.
      assert (Hs : In (x, inr ty) (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b))).
      { revert Hx. generalize (Spec.eval_query_comp.qc_dedup V_eq_dec [] (qb_from b)) as l.
        induction l as [|[z [a|c]] l IH]; simpl; [intros []|..].
        - intro H. right. exact (IH H).
        - intros [H|H]; [left; injection H as <- <-; reflexivity | right; exact (IH H)]. }
      apply w1_dedup_sub in Hs. first [exact (in_map fst _ (x, inr ty) Hs) | (exists (x, inr ty); split; [reflexivity|exact Hs])].
  Qed.

  Lemma w1_gbs gbs : gen_blocks Q1 b2 = inl gbs ->
    (forall v e'' b1, In ((v, e''), b1) gbs ->
       In (v, inl e'') (qb_from b2) /\ q_block_of En2_eq_dec Q1 e'' = Some b1) /\
    (forall v e' b1, In (v, inl e') (qb_from b2) ->
       q_block_of En2_eq_dec Q1 e' = Some b1 -> In ((v, e'), b1) gbs).
  Proof.
    intro Hg. unfold Spec.eval_query_comp.qc_gen_blocks in Hg.
    rewrite (w1_dedup_id V V_eq_dec _ [] Hnd2 (fun k _ H => H)) in Hg.
    split.
    - intros v e'' b1 Hin.
      destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hg _ Hin) as [[v0 e0] [Hp Hf]].
      cbn beta in Hf. unfold Spec.eval_query_comp.qc_q1_block in Hf. cbn [snd] in Hf.
      destruct (q_block_of En2_eq_dec Q1 e0) as [b'|] eqn:Hq; [|discriminate].
      injection Hf as H1 H2 H3. subst.
      apply (Permutation_in _ (Proofs.eval_query_comp_decl.qcd_sort_perm V ent2_cmp _)) in Hp.
      split; [exact (w1_gens_in _ _ _ Hp) | exact Hq].
    - intros v e' b1 Hin Hq.
      pose proof (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hg) as HF.
      assert (Hin2 : In (v, e') (Spec.eval_query_comp.qc_sort ent2_cmp (qb_gens_of (qb_from b2)))).
      { apply (Permutation_in _ (Permutation_sym (Proofs.eval_query_comp_decl.qcd_sort_perm V ent2_cmp _))).
        apply w1_gens_in_conv. exact Hin. }
      destruct (w1_forall2_in _ _ _ _ HF Hin2) as [y' [Hy Hyin]].
      cbn beta in Hyin. unfold Spec.eval_query_comp.qc_q1_block in Hyin. cbn [snd] in Hyin.
      rewrite Hq in Hyin. injection Hyin as <-. exact Hy.
  Qed.

  Lemma w1_struct ps w1 :
    block_pairs Q1 Q2 e = inl ps ->
    q1_eqs Q1 e (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) b2 = inl w1 ->
    (forall v x s, In ((v, x), s) ps -> forall e' b1,
       In (v, inl e') (qb_from b2) -> q_block_of En2_eq_dec Q1 e' = Some b1 ->
       In x (map fst (qb_from b1)))
    /\ (forall eq', In eq' w1 -> exists v e' b1 eq,
          In (v, inl e') (qb_from b2) /\ q_block_of En2_eq_dec Q1 e' = Some b1 /\
          In eq (qb_where b1) /\
          rename_eq (w1_fv (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v) eq = inl eq')
    /\ (forall v e' b1 eq, In (v, inl e') (qb_from b2) ->
          q_block_of En2_eq_dec Q1 e' = Some b1 -> In eq (qb_where b1) ->
          exists eq', In eq' w1 /\
            rename_eq (w1_fv (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v) eq = inl eq').
  Proof.
    intros Hps Hq1.
    unfold Spec.eval_query_comp.qc_block_pairs, Spec.eval_query_comp.qc_q2_block in Hps.
    rewrite Hb2 in Hps. cbv iota in Hps.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hps as [gbs [Hg Hps]].
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hps as [u [Hfold Hps]].
    cbv beta in Hps. injection Hps as Hps.
    unfold Spec.eval_query_comp.qc_q1_eqs in Hq1.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hq1 as [gbs' [Hg' Hq1]].
    rewrite Hg in Hg'. injection Hg' as <-.
    apply Proofs.eval_query_comp_core.qc_bind_inv in Hq1 as [ls [Hls Hq1]].
    cbv beta in Hq1. injection Hq1 as Hq1.
    destruct (w1_gbs gbs Hg) as [Gb1 Gb2].
    split; [|split].
    - intros v x s Hin e' b1 Hv Hq.
      rewrite <- Hps in Hin.
      unfold Spec.eval_query_comp.qc_type_vars in Hin.
      rewrite (w1_dedup_id V V_eq_dec _ [] Hnd2 (fun k _ H => H)), Hsk2 in Hin.
      change (Spec.eval_query_comp.qc_sort entT_cmp (@nil (V * Ty))) with (@nil (V * Ty)) in Hin.
      rewrite in_app_iff in Hin. destruct Hin as [Hin|Hin]; [|destruct Hin].
      apply in_concat in Hin as [l0 [Hl0 Hin]].
      apply in_map_iff in Hl0 as [[[v0 e0] b0] [<- Hpb]].
      apply in_map_iff in Hin as [q [Hq0 Hqin]].
      cbn [fst snd] in Hq0. injection Hq0 as H1 H2 H3. subst.
      destruct (Gb1 _ _ _ Hpb) as [Hv0 Hq0].
      pose proof (w1_nodup_fun _ _ _ _ Hnd2 Hv Hv0) as E. injection E as <-.
      rewrite Hq in Hq0. injection Hq0 as <-.
      exact (w1_q1vars_in b1 q Hqin).
    - intros eq' Hin. rewrite <- Hq1 in Hin.
      apply in_concat in Hin as [l0 [Hl0 Hin]].
      destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hls _ Hl0) as [[[v0 e0] b0] [Hpb Hf]].
      destruct (Proofs.eval_query_comp_core.qc_map_in_inv _ _ _ Hf _ Hin) as [eq0 [Heq0 Hr]].
      destruct (Gb1 _ _ _ Hpb) as [Hv0 Hq0].
      exists v0, e0, b0, eq0. repeat split; [exact Hv0 | exact Hq0 | exact Heq0 | exact Hr].
    - intros v e' b1 eq Hv Hq Heq.
      pose proof (Gb2 _ _ _ Hv Hq) as Hpb.
      pose proof (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hls) as HF.
      destruct (w1_forall2_in _ _ _ _ HF Hpb) as [l0 [Hl0 Hf]].
      cbn beta in Hf. cbn [fst snd] in Hf.
      pose proof (Proofs.eval_query_comp_core.qc_map_forall2 _ _ _ Hf) as HF2.
      destruct (w1_forall2_in _ _ _ _ HF2 Heq) as [eq' [Heq' Hr]].
      exists eq'. split; [|exact Hr].
      rewrite <- Hq1. apply in_concat. exists l0. split; assumption.
  Qed.
End W1Struct.

Lemma w1_map_fst_combine {A B : Type} (l : list A) (l' : list B) :
  length l = length l' -> map fst (combine l l') = l.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] H; simpl in *; try discriminate; [reflexivity|].
  f_equal. apply IH. injection H as H. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* The cells of the composite row and of a sub-row.                    *)
(* ------------------------------------------------------------------ *)

Section W1Rows.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable En2_eq_dec : forall x y : En2, {x = y} + {x <> y}.
  Variable nm : nat -> V.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable e : En3.
  Variable e' : En2.
  Variable b1 : q_block V Ty En1 Sym Fk1 Att1 Obj.
  Variable b : q_block V Ty En1 Sym Fk1 Att1 Obj.
  Variable ps : list ((V * V) * (En1 + Ty)).
  Variable xs : list nat.
  Variable v : V.
  Hypothesis Hq : q_block_of En2_eq_dec Q1 e' = Some b1.
  Hypothesis Hfrom : qb_from b = Spec.eval_query_comp.qc_from_of V Ty En1 nm ps.
  Hypothesis Hlen : length xs = length ps.
  Hypothesis Hs1 : forall x s, In ((v, x), s) ps -> In x (map fst (qb_from b1)).

  Local Abbreviation iso := (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps).
  Local Abbreviation rr := (mk_eval_row e (rev (combine (map fst (qb_from b))
             (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))
          : eval_row V Ty En3 Sym Fk1 Att1 Gen Sk Obj).

  Lemma w1_Hf x w :
    Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v x = Some w ->
    ev_mem V V_eq_dec x (rev (map fst (qb_from b1))) = true /\
    ev_mem V V_eq_dec w (rev (map fst (qb_from b))) = true /\
    exists c, ev_cell V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec rr w = ev_ok c
           /\ ev_cell V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec
                (ecl_sub_row V_eq_dec En2_eq_dec Q1 iso v e' rr) x = ev_ok c.
  Proof.
    intro Hfx.
    pose proof (w1_iso_fwd_in V V_eq_dec _ _ _ _ Hfx) as Hin.
    unfold Spec.eval_query_comp.qc_iso_of in Hin. apply in_rev in Hin.
    pose proof (in_combine_l _ _ _ _ Hin) as Hl.
    pose proof (in_combine_r _ _ _ _ Hin) as Hr'.
    apply in_map_iff in Hl as [[[v0 x0] s] [E Hps]]. cbn [fst] in E. injection E as E1 E2. subst v0 x0.
    pose proof (Hs1 _ _ Hps) as Hx1.
    assert (Hnames : map fst (qb_from b) = Spec.eval_query_comp.qc_names V nm (length ps)).
    { rewrite Hfrom. unfold Spec.eval_query_comp.qc_from_of. apply w1_map_fst_combine.
      unfold Spec.eval_query_comp.qc_names. rewrite !length_map, length_seq. reflexivity. }
    assert (Hlb : length (qb_from b) = length ps).
    { rewrite <- (length_map fst), Hnames. unfold Spec.eval_query_comp.qc_names.
      rewrite length_map, length_seq. reflexivity. }
    assert (Hw : In w (map fst (qb_from b))) by (rewrite Hnames; exact Hr').
    split; [|split].
    - apply w1_mem_true. apply (proj1 (in_rev _ _)). exact Hx1.
    - apply w1_mem_true. apply (proj1 (in_rev _ _)). exact Hw.
    - assert (Hlk : exists n, Spec.base_term_type.assoc_lookup V_eq_dec w
                (rev (combine (map fst (qb_from b))
                  (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))
                = Some (inl n)).
      { assert (Hk : In w (map fst (rev (combine (map fst (qb_from b))
                  (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs))))).
        { rewrite map_rev. apply (proj1 (in_rev _ _)). rewrite w1_map_fst_combine; [exact Hw|].
          rewrite length_map, length_map. rewrite Hlb, Hlen. reflexivity. }
        destruct (Proofs.eval_query_comp_core.qc_assoc_lookup_some V_eq_dec _ _ Hk) as [c Hc].
        pose proof (Proofs.eval_query_comp_core.qc_assoc_lookup_in V_eq_dec _ _ _ Hc) as Hcin.
        apply in_rev in Hcin. pose proof (in_combine_r _ _ _ _ Hcin) as Hc2.
        apply in_map_iff in Hc2 as [n [<- _]]. exists n. exact Hc. }
      destruct Hlk as [n Hn].
      exists (inl n). split.
      + unfold ev_cell. cbn [er_cells]. rewrite Hn. reflexivity.
      + unfold ecl_sub_row. rewrite Hq. unfold ev_cell. cbn [er_cells].
        rewrite (w1_lookup_fun V V_eq_dec
          (fun u : V => (inl (ecl_cell_at V_eq_dec (rev (combine (map fst (qb_from b))
                    (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))
                    (match Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v u with
                     | Some w => w
                     | None => u
                     end)) : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) (map fst (qb_from b1)) x Hx1).
        cbn [ev_of_option]. rewrite Hfx. unfold ecl_cell_at. cbn [er_cells]. f_equal. f_equal.
        exact (f_equal (fun o => match o with Some (inl x0) => x0 | _ => 0 end) Hn).
  Qed.
End W1Rows.

Lemma w1_fv_some (V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y}) (e : En3) iso v x w :
  w1_fv V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec e iso v x = inl w ->
  Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v x = Some w.
Proof.
  unfold w1_fv.
  destruct (Spec.eval_query_comp.qc_iso_fwd V V_eq_dec iso v x) as [w0|] eqn:E.
  - intro H. injection H as <-. reflexivity.
  - intro H. discriminate.
Qed.

Lemma w1_rename_eq_inv (V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls : Type)
    (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym EB FB AB EA FA AA Obj Cls)
    (eq0 eq' : q_eq V Ty Sym Fk1 Att1 Obj) :
  Spec.eval_query_comp.qc_rename_eq V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls f eq0 = inl eq' ->
  Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls true f (ieq_lhs eq0) = inl (ieq_lhs eq') /\
  Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls true f (ieq_rhs eq0) = inl (ieq_rhs eq').
Proof.
  unfold Spec.eval_query_comp.qc_rename_eq.
  destruct (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls true f (ieq_lhs eq0)) as [lt|er] eqn:E1;
    [|discriminate].
  destruct (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls true f (ieq_rhs eq0)) as [rt|er] eqn:E2;
    [|discriminate].
  intro H. injection H as <-. cbn [ieq_lhs ieq_rhs]. split; reflexivity.
Qed.

Theorem ecl_s_w1_proof : ecl_s_w1.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 RD YD HQ Hnm HQ1ok HQ2ok Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Hevo Hevo1 Hrd Hevo12 e b b2 ps w1 w2 Hb Hb2 Hps Hq1 Hq2 Hfrom Hwhere r Hr.
  destruct Hr as [xs [Hxs Hreq]].
  pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HQ2ok)))))) as Hnd.
  pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 HQ2ok)))))) as Hsk.
  pose proof (Hnd e b2 Hb2) as Hnd2. pose proof (Hsk e b2 Hb2) as Hsk2.
  destruct (w1_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec Ty_eq_dec
              En2_eq_dec En3_eq_dec nm y ent1_cmp ent2_cmp entT_cmp Q1 Q2 e b2 Hb2 Hnd2 Hsk2 ps w1 Hps Hq1)
    as [S1 [S2 S3]].
  assert (Hlb : length (qb_from b) = length ps).
  { rewrite <- (length_map fst (qb_from b)), Hfrom. unfold Spec.eval_query_comp.qc_from_of.
    rewrite w1_map_fst_combine.
    - unfold Spec.eval_query_comp.qc_names. rewrite length_map, length_seq. reflexivity.
    - unfold Spec.eval_query_comp.qc_names. rewrite !length_map, length_seq. reflexivity. }
  assert (Hlen : length xs = length ps).
  { rewrite <- Hlb. symmetry. exact (Forall2_length Hxs). }
  subst r.
  assert (HT : forall v e' b1, In (v, inl e') (qb_from b2) ->
                 q_block_of En2_eq_dec Q1 e' = Some b1 ->
                 forall t t',
                   Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls true
                     (w1_fv V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec e
                        (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v) t = inl t' ->
                   forall l,
                     ev_trans1 V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T
                       (mk_eval_row e (rev (combine (map fst (qb_from b))
                          (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs))))
                       (rev (map fst (qb_from b))) t' = ev_ok (Some l) <->
                     ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T
                       (ecl_sub_row V_eq_dec En2_eq_dec Q1 (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps) v e'
                          (mk_eval_row e (rev (combine (map fst (qb_from b))
                            (map (fun x : nat => (inl x : eval_cell V Ty Sym Fk1 Att1 Gen Sk Obj)) xs)))))
                       (rev (map fst (qb_from b1))) t = ev_ok (Some l)).
  { intros v e' b1 Hv Hq t t' Hrn l.
    refine (w1_trans V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec T _ _ _ _ _ _ t t' Hrn l).
    intros x w Hx.
    exact (w1_Hf V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj V_eq_dec En2_eq_dec nm Q1 e e'
             b1 b ps xs v Hq Hfrom Hlen (fun x0 s Hin => S1 v x0 s Hin e' b1 Hv Hq) x w
             (w1_fv_some V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls V_eq_dec e _ v x w Hx)). }
  unfold ecl_eqs_hold. split.
  - intros H v e' b1 Hv Hq eq0 Heq.
    destruct (S3 v e' b1 eq0 Hv Hq Heq) as [eq' [Hin' Hren]].
    destruct (H eq' Hin') as [l [r' [H1 [H2 HP]]]].
    destruct (w1_rename_eq_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hren) as [R1 R2].
    exists l, r'. split; [|split; [|exact HP]].
    + exact (proj1 (HT v e' b1 Hv Hq _ _ R1 l) H1).
    + exact (proj1 (HT v e' b1 Hv Hq _ _ R2 r') H2).
  - intros H eq' Hin'.
    destruct (S2 eq' Hin') as [v [e' [b1 [eq0 [Hv [Hq [Heq Hren]]]]]]].
    destruct (H v e' b1 Hv Hq eq0 Heq) as [l [r' [H1 [H2 HP]]]].
    destruct (w1_rename_eq_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hren) as [R1 R2].
    exists l, r'. split; [|split; [|exact HP]].
    + exact (proj2 (HT v e' b1 Hv Hq _ _ R1 l) H1).
    + exact (proj2 (HT v e' b1 Hv Hq _ _ R2 r') H2).
Qed.

Print Assumptions ecl_s_w1_proof.
