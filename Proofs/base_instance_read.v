(* Proofs for piece base-instance-read. Statements: Spec/base_instance_read.v.
   Each proposition <thm> gets a closed term <thm>_proof: <thm>. Helpers come first. *)

From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_instance_read.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Helpers: membership in mem_dec, and removal of repeats (dedup).     *)
(* ------------------------------------------------------------------ *)

Lemma mem_dec_in_iff {X : Type} (eqd : forall x y : X, {x = y} + {x <> y})
  (x : X) (l : list X) :
  mem_dec eqd x l = true <-> In x l.
Proof.
  induction l as [|y l IH]; simpl.
  - split; [discriminate | intros []].
  - destruct (eqd x y) as [E | N].
    + split; [intros _; left; symmetry; exact E | intros _; reflexivity].
    + rewrite IH. split; [intros H; right; exact H |].
      intros [H | H]; [exfalso; apply N; symmetry; exact H | exact H].
Qed.

Lemma dedup_from_spec {A : Type} (eqb : A -> A -> bool)
  (Heq : forall x y, eqb x y = true <-> x = y) :
  forall l seen x, In x (dedup_from eqb seen l) <-> In x l /\ ~ In x seen.
Proof.
  induction l as [|y l IH]; intros seen x; simpl.
  - split; [contradiction | intros [H _]; contradiction].
  - destruct (existsb (eqb y) seen) eqn:Hex.
    + apply existsb_exists in Hex as [s [Hins Hes]].
      apply Heq in Hes.
      rewrite IH. split.
      * intros [Hl Hn]. split; [right; exact Hl | exact Hn].
      * intros [[Hxy | Hl] Hn].
        -- exfalso. apply Hn. rewrite <- Hxy, Hes. exact Hins.
        -- split; assumption.
    + assert (Hny : ~ In y seen).
      { intros Hin. assert (Hc : existsb (eqb y) seen = true).
        { apply existsb_exists. exists y. split; [exact Hin | apply Heq; reflexivity]. }
        congruence. }
      simpl. split.
      * intros [Hxy | Hd].
        -- subst x. split; [left; reflexivity | exact Hny].
        -- destruct (proj1 (IH (y :: seen) x) Hd) as [Hl Hn].
           split; [right; exact Hl | intros Hs; apply Hn; simpl; right; exact Hs].
      * intros [[Hxy | Hl] Hn].
        -- left; exact Hxy.
        -- destruct (eqb y x) eqn:Eyx.
           ++ left. exact (proj1 (Heq y x) Eyx).
           ++ right. apply (proj2 (IH (y :: seen) x)).
              split; [exact Hl |].
              intro Hs2. simpl in Hs2. destruct Hs2 as [Hyx | Hs].
              ** assert (Ht : eqb y x = true) by (apply Heq; exact Hyx).
                 congruence.
              ** apply Hn. exact Hs.
Qed.

Lemma dedup_from_nodup {A : Type} (eqb : A -> A -> bool)
  (Heq : forall x y, eqb x y = true <-> x = y) :
  forall l seen, NoDup (dedup_from eqb seen l).
Proof.
  induction l as [|y l IH]; intros seen; simpl.
  - constructor.
  - destruct (existsb (eqb y) seen).
    + apply IH.
    + constructor.
      * intros Hin. apply (dedup_from_spec eqb Heq) in Hin.
        destruct Hin as [_ Hn]. apply Hn. left. reflexivity.
      * apply IH.
Qed.

Lemma dedup_spec {A : Type} (eqb : A -> A -> bool)
  (Heq : forall x y, eqb x y = true <-> x = y) (l : list A) :
  (forall x, In x (dedup eqb l) <-> In x l).
Proof.
  intros x. unfold dedup. rewrite (dedup_from_spec eqb Heq).
  split; [intros [H _]; exact H | intros H; split; [exact H | intros []]].
Qed.

Lemma name_pair_eqb_iff {Name : Type} (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
  (p q : Name * Name) :
  name_pair_eqb Name Name_eq_dec p q = true <-> p = q.
Proof.
  destruct p as [a b], q as [c d]. unfold name_pair_eqb. simpl.
  destruct (Name_eq_dec a c) as [E1 | N1].
  - destruct (Name_eq_dec b d) as [E2 | N2].
    + subst. split; [intros _; reflexivity | intros _; reflexivity].
    + split; [discriminate | intro H; injection H as H1 H2; exfalso; apply N2; exact H2].
  - split; [discriminate | intro H; injection H as H1 H2; exfalso; apply N1; exact H1].
Qed.

(* ------------------------------------------------------------------ *)
(* sort_decls: the three facts used by read_gens_correct.              *)
(* ------------------------------------------------------------------ *)

Lemma sd_err_bad :
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ds : list (Name * Name)) (e : read_error Name Sym Fk Att Obj),
    sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds = rd_err e ->
    exists g s, In (g, s) ds /\ ~ In s (sch_ens Sc) /\
                ~ In s (sig_sorts (ts_sig (sch_ts Sc))).
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sc ds.
  induction ds as [|[g s] ds IH]; intros e H.
  - simpl in H. discriminate H.
  - simpl in H.
    destruct (mem_dec Name_eq_dec s (sch_ens Sc)) eqn:H1.
    + try rewrite H1 in H. simpl in H.
      destruct (sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds) as [(gs, ks) | e'] eqn:Hr.
      * try rewrite Hr in H. simpl in H. discriminate H.
      * try rewrite Hr in H. simpl in H. injection H as <-.
        destruct (IH e' eq_refl) as [g' [s' [Hin Hn]]].
        exists g', s'. split; [right; exact Hin | exact Hn].
    + try rewrite H1 in H. simpl in H.
      destruct (mem_dec Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc)))) eqn:H2.
      * try rewrite H2 in H. simpl in H.
        destruct (sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds) as [(gs, ks) | e'] eqn:Hr.
        -- try rewrite Hr in H. simpl in H. discriminate H.
        -- try rewrite Hr in H. simpl in H. injection H as <-.
           destruct (IH e' eq_refl) as [g' [s' [Hin Hn]]].
           exists g', s'. split; [right; exact Hin | exact Hn].
      * try rewrite H2 in H. simpl in H. injection H as <-.
        exists g, s. split; [left; reflexivity |].
        split.
        -- intro Hi. pose proof (proj2 (mem_dec_in_iff Name_eq_dec s (sch_ens Sc)) Hi) as Hc.
           congruence.
        -- intro Hi. pose proof (proj2 (mem_dec_in_iff Name_eq_dec s
                                    (sig_sorts (ts_sig (sch_ts Sc)))) Hi) as Hc.
           congruence.
Qed.

Lemma sd_bad_err :
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ds : list (Name * Name)),
    (exists g s, In (g, s) ds /\ ~ In s (sch_ens Sc) /\
                 ~ In s (sig_sorts (ts_sig (sch_ts Sc)))) ->
    exists e, sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds = rd_err e.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sc ds.
  induction ds as [|[g0 s0] ds IH]; intros [g [s [Hin [Hn1 Hn2]]]].
  - contradiction.
  - destruct Hin as [E | Hin].
    + injection E as E1 E2. subst g0 s0.
      simpl.
      destruct (mem_dec Name_eq_dec s (sch_ens Sc)) eqn:H1.
      * exfalso.
        apply Hn1. exact (proj1 (mem_dec_in_iff Name_eq_dec s (sch_ens Sc)) H1).
      * destruct (mem_dec Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc)))) eqn:H2.
        -- exfalso. apply Hn2. exact (proj1 (mem_dec_in_iff Name_eq_dec s _) H2).
        -- exists (re_sort_undeclared g s). reflexivity.
    + assert (Hx : exists g1 s1, In (g1, s1) ds /\ ~ In s1 (sch_ens Sc) /\
                   ~ In s1 (sig_sorts (ts_sig (sch_ts Sc)))).
      { exists g, s. repeat split; assumption. }
      destruct (IH Hx) as [e He].
      simpl. rewrite He.
      destruct (mem_dec Name_eq_dec s0 (sch_ens Sc)) eqn:H1.
      * exists e. reflexivity.
      * destruct (mem_dec Name_eq_dec s0 (sig_sorts (ts_sig (sch_ts Sc)))) eqn:H2.
        -- exists e. reflexivity.
        -- exists (re_sort_undeclared g0 s0). reflexivity.
Qed.

Lemma sd_ok :
  forall (Name Sym Fk Att Obj : Type)
         (Name_eq_dec : forall x y : Name, {x = y} + {x <> y})
         (Sc : schema Name Name Name Sym Fk Att Obj)
         (ds gs ks : list (Name * Name)),
    sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds = rd_ok (gs, ks) ->
    (forall g s, In (g, s) gs <-> In (g, s) ds /\ In s (sch_ens Sc)) /\
    (forall g s, In (g, s) ks <-> In (g, s) ds /\ ~ In s (sch_ens Sc) /\
                 In s (sig_sorts (ts_sig (sch_ts Sc)))).
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sc ds.
  induction ds as [|[g s] ds IH]; intros gs ks H.
  - simpl in H. injection H as <- <-.
    split; intros g' s'; simpl; tauto.
  - simpl in H.
    destruct (mem_dec Name_eq_dec s (sch_ens Sc)) eqn:H1.
    + try rewrite H1 in H. simpl in H.
      destruct (sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds) as [(gs', ks') | e'] eqn:Hr.
      * try rewrite Hr in H. simpl in H. injection H as <- <-.
        pose proof (IH gs' ks' eq_refl) as [IHg IHk].
        pose proof (proj1 (mem_dec_in_iff Name_eq_dec s (sch_ens Sc)) H1) as Hm.
        split.
        -- intros g' s'. pose proof (IHg g' s') as A.
           assert (Hc : (g, s) = (g', s') -> In s' (sch_ens Sc)).
           { intro E. injection E as _ E2. subst s'. exact Hm. }
           simpl. tauto.
        -- intros g' s'. pose proof (IHk g' s') as B.
           assert (Hc : (g, s) = (g', s') -> In s' (sch_ens Sc)).
           { intro E. injection E as _ E2. subst s'. exact Hm. }
           simpl. tauto.
      * try rewrite Hr in H. simpl in H. discriminate H.
    + try rewrite H1 in H. simpl in H.
      destruct (mem_dec Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc)))) eqn:H2.
      * try rewrite H2 in H. simpl in H.
        destruct (sort_decls Name Sym Fk Att Obj Name_eq_dec Sc ds) as [(gs', ks') | e'] eqn:Hr.
        -- try rewrite Hr in H. simpl in H. injection H as <- <-.
           pose proof (IH gs' ks' eq_refl) as [IHg IHk].
           pose proof (proj1 (mem_dec_in_iff Name_eq_dec s (sig_sorts (ts_sig (sch_ts Sc)))) H2) as Hm.
           assert (Hn : ~ In s (sch_ens Sc)).
           { intro Hi. pose proof (proj2 (mem_dec_in_iff Name_eq_dec s (sch_ens Sc)) Hi) as Hc.
             congruence. }
           split.
           ++ intros g' s'. pose proof (IHg g' s') as A.
              assert (Hc : (g, s) = (g', s') -> ~ In s' (sch_ens Sc) /\ In s' (sig_sorts (ts_sig (sch_ts Sc)))).
              { intro E. injection E as _ E2. subst s'. split; assumption. }
              simpl. tauto.
           ++ intros g' s'. pose proof (IHk g' s') as B.
              assert (Hc : (g, s) = (g', s') -> ~ In s' (sch_ens Sc) /\ In s' (sig_sorts (ts_sig (sch_ts Sc)))).
              { intro E. injection E as _ E2. subst s'. split; assumption. }
              simpl. tauto.
        -- try rewrite Hr in H. simpl in H. discriminate H.
      * try rewrite H2 in H. simpl in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* read_gens_correct                                                    *)
(* ------------------------------------------------------------------ *)

Lemma read_gens_correct_proof : read_gens_correct.
Proof.
  unfold read_gens_correct. intros Name Sym Fk Att Obj Name_eq_dec Sc ds.
  unfold read_gens.
  pose proof (dedup_spec (name_pair_eqb Name Name_eq_dec)
                (name_pair_eqb_iff Name_eq_dec) ds) as Hmem.
  split; [| split].
  - intros e H.
    destruct (sd_err_bad Name Sym Fk Att Obj Name_eq_dec Sc
                (dedup (name_pair_eqb Name Name_eq_dec) ds) e H) as [g [s [Hin Hn]]].
    exists g, s. split; [exact (proj1 (Hmem (g, s)) Hin) | exact Hn].
  - intros [g [s [Hin Hn]]].
    apply (sd_bad_err Name Sym Fk Att Obj Name_eq_dec Sc
             (dedup (name_pair_eqb Name Name_eq_dec) ds)).
    exists g, s. split; [exact (proj2 (Hmem (g, s)) Hin) | exact Hn].
  - intros gs ks H.
    destruct (sd_ok Name Sym Fk Att Obj Name_eq_dec Sc
                (dedup (name_pair_eqb Name Name_eq_dec) ds) gs ks H) as [Hg Hk].
    split.
    + intros g s. pose proof (Hg g s) as A. pose proof (Hmem (g, s)) as C. tauto.
    + intros g s. pose proof (Hk g s) as B. pose proof (Hmem (g, s)) as C. tauto.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading one side: helpers on maps and raw terms.                    *)
(* ------------------------------------------------------------------ *)

(* Induction on raw terms with the property on every argument. *)
Definition raw_induction_proof (Name : Type) (P : raw Name -> Prop)
  (Happ : forall h args, Forall P args -> P (raw_app h args))
  (Hann : forall h a, P (raw_ann h a)) : forall e, P e :=
  fix F (e : raw Name) : P e :=
    match e as e0 return P e0 with
    | raw_app h args =>
        Happ h args
          ((fix G (l : list (raw Name)) : Forall P l :=
              match l as l0 return Forall P l0 with
              | [] => Forall_nil P
              | a :: l' => Forall_cons a (F a) (G l')
              end) args)
    | raw_ann h a => Hann h a
    end.

Lemma maps_to_cons_eq {K X : Type} (l : list (K * X)) (k : K) (v0 v : X) :
  maps_to ((k, v0) :: l) k v <-> v = v0.
Proof.
  split.
  - intros [l1 [l2 [Hl Hn]]].
    destruct l1 as [|a l1].
    + simpl in Hl. congruence.
    + simpl in Hl. injection Hl as Ha Hl'.
      exfalso. apply (Hn v0). simpl. left. symmetry. exact Ha.
  - intros ->. exists [], l. split; [reflexivity |]. intros w Hw. exact Hw.
Qed.

Lemma maps_to_cons_ne {K X : Type} (l : list (K * X)) (k0 : K) (v0 : X) (k : K) (v : X) :
  k0 <> k -> maps_to ((k0, v0) :: l) k v <-> maps_to l k v.
Proof.
  intros Hne. split.
  - intros [l1 [l2 [Hl Hn]]].
    destruct l1 as [|a l1].
    + simpl in Hl. exfalso. apply Hne. congruence.
    + simpl in Hl. injection Hl as Ha Hl'.
      exists l1, l2. split; [exact Hl' |].
      intros w Hw. apply (Hn w). simpl. right. exact Hw.
  - intros [l1 [l2 [Hl Hn]]].
    exists ((k0, v0) :: l1), l2. split.
    + simpl. f_equal. exact Hl.
    + intros w [Hw | Hw].
      * apply Hne. congruence.
      * exact (Hn w Hw).
Qed.

Lemma first_entries_from_spec {K X : Type} (eqd : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) :
  forall seen k v,
    In (k, v) (first_entries_from eqd seen l) <-> ~ In k seen /\ maps_to l k v.
Proof.
  induction l as [|[k0 v0] l IH]; intros seen k v; simpl.
  - split; [intros [] | intros [_ [l1 [l2 [Hl _]]]]; destruct l1; discriminate].
  - destruct (mem_dec eqd k0 seen) eqn:Hm.
    + apply (proj1 (mem_dec_in_iff eqd k0 seen)) in Hm.
      rewrite IH. destruct (eqd k0 k) as [E | N].
      * subst k0. split; intros [Hs _]; exfalso; apply Hs; exact Hm.
      * rewrite (maps_to_cons_ne l k0 v0 k v N). reflexivity.
    + assert (Hn0 : ~ In k0 seen).
      { intro H. pose proof (proj2 (mem_dec_in_iff eqd k0 seen) H). congruence. }
      simpl. rewrite IH. destruct (eqd k0 k) as [E | N].
      * subst k0. rewrite maps_to_cons_eq. split.
        -- intros [H | [Hs _]].
           ++ split; [exact Hn0 | congruence].
           ++ exfalso. apply Hs. left. reflexivity.
        -- intros [_ H]. left. congruence.
      * rewrite (maps_to_cons_ne l k0 v0 k v N). split.
        -- intros [H | [Hs Hmt]].
           ++ exfalso. apply N. congruence.
           ++ split; [intro Hi; apply Hs; right; exact Hi | exact Hmt].
        -- intros [Hs Hmt]. right. split; [| exact Hmt].
           intros [Hi | Hi]; [apply N; exact Hi | apply Hs; exact Hi].
Qed.

Lemma first_entries_spec {K X : Type} (eqd : forall x y : K, {x = y} + {x <> y})
  (l : list (K * X)) (k : K) (v : X) :
  In (k, v) (first_entries eqd l) <-> maps_to l k v.
Proof.
  unfold first_entries. rewrite first_entries_from_spec.
  split; [intros [_ H]; exact H | intros H; split; [intros [] | exact H]].
Qed.

Lemma nth_skipn {A : Type} (dom : list A) (i : nat) (ty : A) :
  nth_error dom i = Some ty -> skipn i dom = ty :: skipn (S i) dom.
Proof.
  revert i. induction dom as [|d dom IH]; intros [|i] H; simpl in *;
    try discriminate.
  - injection H as <-. reflexivity.
  - apply IH. exact H.
Qed.

Lemma some_pair_inj {A B : Type} (a a' : A) (b b' : B) :
  Some (a, b) = Some (a', b') -> a = a' /\ b = b'.
Proof.
  intros H. inversion H. split; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading one side: the proof, inside one section.                    *)
(* ------------------------------------------------------------------ *)

Section ReadProofs.

  Variables Name Sym Fk Att Obj : Type.
  Variable Name_eq_dec : forall x y : Name, {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable sym_name : Sym -> Name.
  Variable fk_key   : Name -> Name -> Fk.
  Variable att_key  : Name -> Name -> Att.
  Variable parse : Name -> Name -> option Obj.
  Variable Sc : schema Name Name Name Sym Fk Att Obj.
  Variables gens sks : list (Name * Name).

  Local Abbreviation tm := (term Name Name Sym Fk Att Name Name Obj).
  Local Abbreviation srt := (sort Name Name).
  Local Abbreviation rw := (raw Name).
  Local Abbreviation cand := (tm * srt)%type.
  Local Abbreviation tys := (sig_sorts (ts_sig (sch_ts Sc))).
  Local Abbreviation syms := (sig_syms (ts_sig (sch_ts Sc))).
  Local Abbreviation ens := (sch_ens Sc).
  Local Abbreviation fks := (sch_fks Sc).
  Local Abbreviation atts := (sch_atts Sc).
  Local Abbreviation SEQ := (srt_eqb Name Name_eq_dec).
  Local Abbreviation EOK := (exp_ok Name Name_eq_dec).
  Local Abbreviation SER := (side_error Name).
  Local Abbreviation RDR := (rd SER (list cand)).
  Local Abbreviation CEQ := (cand_eqb Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                           Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation PRIM := (prim_cands Name Sym Fk Att Obj Name_eq_dec parse Sc).
  Local Abbreviation RS := (read_side Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                          Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name fk_key
                          att_key parse Sc gens sks).
  Local Abbreviation RD := (reading Name Sym Fk Att Obj Name_eq_dec sym_name fk_key
                          att_key parse Sc gens sks).
  Local Abbreviation ARD := (args_reading Name Sym Fk Att Obj Name_eq_dec sym_name
                           fk_key att_key parse Sc gens sks).
  Local Abbreviation BARE := (bare_reading Name Sym Fk Att Obj Name_eq_dec sym_name
                            Sc gens).

  (* The pieces of read_side, written out with the recursive reader as a
     parameter R. *)
  Definition go_ (R : rw -> option srt -> RDR) (dom : list Name) (e : rw)
    : nat -> list rw -> list (list cand) -> rd SER (list (list cand)) :=
    fix go (i : nat) (xs : list rw) (l : list (list cand)) {struct xs}
      : rd SER (list (list cand)) :=
    match xs with
    | [] => rd_ok l
    | x :: xs' =>
        match nth_error dom i with
        | None => rd_err (se_too_many_args e)
        | Some ty =>
            match R x (Some (s_ty ty)) with
            | rd_err why => rd_err why
            | rd_ok z => go (Datatypes.S i) xs'
                           (extend Name Sym Fk Att Obj Name_eq_dec l ty z)
            end
        end
    end.

  Definition over_syms_ (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) (e : rw)
    : list (Sym * (list Name * Name)) -> RDR :=
    fix over_syms (ents : list (Sym * (list Name * Name))) : RDR :=
    match ents with
    | [] => rd_ok []
    | (ss, (dom, cod)) :: ents' =>
        if Name_eq_dec (sym_name ss) h then
          match go_ R dom e 0 args [[]] with
          | rd_err why => rd_err why
          | rd_ok outs =>
              match over_syms ents' with
              | rd_err why => rd_err why
              | rd_ok rest =>
                  rd_ok ((if EOK exp (s_ty cod)
                          then map (fun o => (t_sym ss (map fst o), s_ty cod)) outs
                          else []) ++ rest)
              end
          end
        else over_syms ents'
    end.

  Definition fk_res_ (R : rw -> option srt -> RDR) (h : Name) (x : rw)
      (exp : option srt) (en : Name) : RDR :=
    match assoc_lookup Fk_eq_dec (fk_key en h) fks with
    | Some (src, tgt) =>
        match R x (Some (s_en src)) with
        | rd_err why => rd_err why
        | rd_ok z =>
            rd_ok (if EOK exp (s_en tgt) then
                     map (fun y => (t_fk (fk_key en h) (fst y), s_en tgt))
                         (filter (fun y => SEQ (snd y) (s_en src)) z)
                   else [])
        end
    | None => rd_ok []
    end.

  Definition att_res_ (R : rw -> option srt -> RDR) (h : Name) (x : rw)
      (exp : option srt) (en : Name) : RDR :=
    match assoc_lookup Att_eq_dec (att_key en h) atts with
    | Some (src, ty) =>
        match R x (Some (s_en src)) with
        | rd_err why => rd_err why
        | rd_ok z =>
            rd_ok (if EOK exp (s_ty ty) then
                     map (fun y => (t_att (att_key en h) (fst y), s_ty ty))
                         (filter (fun y => SEQ (snd y) (s_en src)) z)
                   else [])
        end
    | None => rd_ok []
    end.

  Definition over_ens_ (R : rw -> option srt -> RDR) (h : Name) (x : rw)
      (exp : option srt) : list Name -> RDR :=
    fix over_ens (es : list Name) : RDR :=
    match es with
    | [] => rd_ok []
    | en :: es' =>
        match fk_res_ R h x exp en with
        | rd_err why => rd_err why
        | rd_ok fcs =>
            match att_res_ R h x exp en with
            | rd_err why => rd_err why
            | rd_ok acs =>
                match over_ens es' with
                | rd_err why => rd_err why
                | rd_ok rest => rd_ok (fcs ++ acs ++ rest)
                end
            end
        end
    end.

  Definition fa_ (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) : RDR :=
    match args with
    | [x] => over_ens_ R h x exp ens
    | _ => rd_ok []
    end.

  Definition gcs_ (h : Name) (args : list rw) (exp : option srt) : list cand :=
    match args with
    | [] =>
        match assoc_lookup Name_eq_dec h gens with
        | Some en => if EOK exp (s_en en) then [(t_gen h, s_en en)] else []
        | None => []
        end
    | _ => []
    end.

  Definition kcs_ (h : Name) (args : list rw) (exp : option srt)
      (pre : list cand) : list cand :=
    match args with
    | [] =>
        match assoc_lookup Name_eq_dec h sks with
        | Some ty => if EOK exp (s_ty ty) then [(t_sk h, s_ty ty)] else []
        | None =>
            match pre with
            | [] => PRIM h exp
            | _ => []
            end
        end
    | _ => []
    end.

  Definition app_ (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) : RDR :=
    match over_syms_ R h args exp (raw_app h args)
            (first_entries Sym_eq_dec syms) with
    | rd_err why => rd_err why
    | rd_ok scs =>
        match fa_ R h args exp with
        | rd_err why => rd_err why
        | rd_ok facs =>
            rd_ok (dedup CEQ (scs ++ facs ++ gcs_ h args exp
                              ++ kcs_ h args exp (scs ++ facs ++ gcs_ h args exp)))
        end
    end.

  Lemma read_side_app (h : Name) (args : list rw) (exp : option srt) :
    RS (raw_app h args) exp = app_ RS h args exp.
  Proof. reflexivity. Qed.

  Lemma go_nil R dom e i l : go_ R dom e i [] l = rd_ok l.
  Proof. reflexivity. Qed.

  Lemma go_cons R dom e i x xs l :
    go_ R dom e i (x :: xs) l =
      match nth_error dom i with
      | None => rd_err (se_too_many_args e)
      | Some ty =>
          match R x (Some (s_ty ty)) with
          | rd_err why => rd_err why
          | rd_ok z => go_ R dom e (Datatypes.S i) xs
                         (extend Name Sym Fk Att Obj Name_eq_dec l ty z)
          end
      end.
  Proof. reflexivity. Qed.

  Lemma over_syms_nil R h args exp e : over_syms_ R h args exp e [] = rd_ok [].
  Proof. reflexivity. Qed.

  Lemma over_syms_cons R h args exp e ss dom cod ents :
    over_syms_ R h args exp e ((ss, (dom, cod)) :: ents) =
      if Name_eq_dec (sym_name ss) h then
        match go_ R dom e 0 args [[]] with
        | rd_err why => rd_err why
        | rd_ok outs =>
            match over_syms_ R h args exp e ents with
            | rd_err why => rd_err why
            | rd_ok rest =>
                rd_ok ((if EOK exp (s_ty cod)
                        then map (fun o => (t_sym ss (map fst o), s_ty cod)) outs
                        else []) ++ rest)
            end
        end
      else over_syms_ R h args exp e ents.
  Proof. reflexivity. Qed.

  Lemma over_ens_nil R h x exp : over_ens_ R h x exp [] = rd_ok [].
  Proof. reflexivity. Qed.

  Lemma over_ens_cons R h x exp en es :
    over_ens_ R h x exp (en :: es) =
      match fk_res_ R h x exp en with
      | rd_err why => rd_err why
      | rd_ok fcs =>
          match att_res_ R h x exp en with
          | rd_err why => rd_err why
          | rd_ok acs =>
              match over_ens_ R h x exp es with
              | rd_err why => rd_err why
              | rd_ok rest => rd_ok (fcs ++ acs ++ rest)
              end
          end
      end.
  Proof. reflexivity. Qed.

  Lemma read_side_ann (h a : Name) (exp : option srt) :
    RS (raw_ann h a) exp =
      if mem_dec Name_eq_dec a tys then
        match parse a h with
        | None => rd_err (se_parse_failed a h)
        | Some v => rd_ok (if EOK exp (s_ty a) then [(t_obj v a, s_ty a)] else [])
        end
      else rd_err (se_annot_not_type a).
  Proof. reflexivity. Qed.


  (* ---- equalities of sorts and readings ---- *)

  Lemma srt_eqb_iff (a b : srt) : SEQ a b = true <-> a = b.
  Proof.
    destruct a as [x|x], b as [y|y]; unfold srt_eqb;
      try (split; discriminate).
    - destruct (Name_eq_dec x y); split; congruence.
    - destruct (Name_eq_dec x y); split; congruence.
  Qed.

  Lemma exp_ok_some (s' s : srt) : EOK (Some s') s = true <-> s' = s.
  Proof. exact (srt_eqb_iff s' s). Qed.

  Lemma tm_eqb_iff (t u : tm) :
    tm_eqb Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Obj_eq_dec t u = true <-> t = u.
  Proof.
    exact (term_eqb_correct_proof Name Name Sym Fk Att Name Name Obj
             Name_eq_dec Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
             Name_eq_dec Name_eq_dec Obj_eq_dec t u).
  Qed.

  Lemma cand_eqb_iff (c d : cand) : CEQ c d = true <-> c = d.
  Proof.
    destruct c as [t s], d as [t' s']. unfold cand_eqb. simpl.
    rewrite andb_true_iff, tm_eqb_iff, srt_eqb_iff. split.
    - intros [A B]. congruence.
    - intros H. injection H as A B. split; assumption.
  Qed.

  Lemma extend_in (l : list (list cand)) (ty : Name) (z : list cand) (o : list cand) :
    In o (extend Name Sym Fk Att Obj Name_eq_dec l ty z) <->
    exists old y, o = old ++ [y] /\ In old l /\ In y z /\ SEQ (snd y) (s_ty ty) = true.
  Proof.
    unfold extend. rewrite in_flat_map. split.
    - intros [old [Hold Ho]]. apply in_map_iff in Ho as [y [Hy Hf]].
      apply filter_In in Hf as [Hz Hs].
      exists old, y. split; [symmetry; exact Hy | split; [exact Hold | split; assumption]].
    - intros [old [y [-> [Hold [Hz Hs]]]]]. exists old. split; [exact Hold |].
      apply in_map_iff. exists y. split; [reflexivity |].
      apply filter_In. split; assumption.
  Qed.

  (* ---- the readings of a list of arguments, with their sorts ---- *)

  Inductive args_rd : list rw -> list Name -> list cand -> Prop :=
  | ard_nil (dom : list Name) : args_rd [] dom []
  | ard_cons (x : rw) (xs : list rw) (ty : Name) (dom : list Name)
      (t : tm) (os : list cand) :
      RD x (Some (s_ty ty)) t (s_ty ty) -> args_rd xs dom os ->
      args_rd (x :: xs) (ty :: dom) ((t, s_ty ty) :: os).

  Lemma ard_nil_inv dom os : args_rd [] dom os -> os = [].
  Proof. intros H. inversion H. reflexivity. Qed.

  Lemma ard_cons_inv x xs ty dom os :
    args_rd (x :: xs) (ty :: dom) os ->
    exists t os', os = (t, s_ty ty) :: os' /\
      RD x (Some (s_ty ty)) t (s_ty ty) /\ args_rd xs dom os'.
  Proof.
    intros H. inversion H.
    eexists. eexists. split; [reflexivity |]. split; eassumption.
  Qed.

  Lemma ard_of_ar (args : list rw) :
    forall dom ts, ARD args dom ts ->
      exists os, args_rd args dom os /\ ts = map fst os.
  Proof.
    induction args as [|x xs IH]; intros dom ts H;
      inversion H as [| x0 xs0 ty0 dom0 t0 ts0 Hr0 Har0].
    - exists []. split; [constructor | reflexivity].
    - destruct (IH _ _ Har0) as [os [Hos Hts]].
      eexists ((_, s_ty _) :: os). split.
      + econstructor; eassumption.
      + simpl. f_equal. exact Hts.
  Qed.

  Lemma ar_of_ard (args : list rw) (dom : list Name) (os : list cand) :
    args_rd args dom os -> ARD args dom (map fst os).
  Proof.
    intros H. induction H; simpl; econstructor; eassumption.
  Qed.

  (* ---- the reader is sound on a term ---- *)

  Definition Sound (R : rw -> option srt -> RDR) (x : rw) : Prop :=
    forall exp z, R x exp = rd_ok z -> forall t s, In (t, s) z <-> RD x exp t s.

  Lemma go_spec (R : rw -> option srt -> RDR) (dom : list Name) (e : rw)
      (xs : list rw) :
    Forall (Sound R) xs ->
    forall i l l', go_ R dom e i xs l = rd_ok l' ->
      forall o, In o l' <->
        exists o0 os, o = o0 ++ os /\ In o0 l /\ args_rd xs (skipn i dom) os.
  Proof.
    intros HF. induction HF as [|x xs Hx HF IH]; intros i l l' H o.
    - rewrite go_nil in H. injection H as <-. split.
      + intros Ho. exists o, []. split; [symmetry; apply app_nil_r |].
        split; [exact Ho | constructor].
      + intros [o0 [os [-> [Ho Ha]]]]. rewrite (ard_nil_inv _ _ Ha), app_nil_r.
        exact Ho.
    - revert H. rewrite go_cons.
      destruct (nth_error dom i) as [ty|] eqn:Hn; [| intro H; discriminate H].
      destruct (R x (Some (s_ty ty))) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H.
      pose proof (IH (Datatypes.S i) _ _ H o) as IHo.
      pose proof (Hx _ _ Hr) as Hz.
      rewrite IHo. rewrite (nth_skipn dom i ty Hn).
      split.
      + intros [o0 [os [-> [Hin Ha]]]].
        apply extend_in in Hin as [old [y [-> [Hold [Hy Hs]]]]].
        exists old, (y :: os). split; [rewrite <- app_assoc; reflexivity |].
        split; [exact Hold |].
        apply srt_eqb_iff in Hs. destruct y as [t s]. simpl in Hs. subst s.
        constructor; [apply Hz; exact Hy | exact Ha].
      + intros [o0 [os [-> [Hin Ha]]]].
        destruct (ard_cons_inv _ _ _ _ _ Ha) as [t [os' [-> [Hrd Ha']]]].
        exists (o0 ++ [(t, s_ty ty)]), os'. split;
          [rewrite <- app_assoc; reflexivity |].
        split; [| exact Ha'].
        apply extend_in. exists o0, (t, s_ty ty).
        split; [reflexivity |]. split; [exact Hin |]. split.
        * apply Hz. exact Hrd.
        * apply srt_eqb_iff. reflexivity.
  Qed.

  Definition syms_prop (h : Name) (args : list rw) (exp : option srt)
      (ents : list (Sym * (list Name * Name))) (res : list cand) : Prop :=
    forall c, In c res <->
      exists ss dom cod, In (ss, (dom, cod)) ents /\ sym_name ss = h /\
        EOK exp (s_ty cod) = true /\
        exists os, args_rd args dom os /\
                   c = (t_sym ss (map fst os), s_ty cod).

  Lemma over_syms_spec (R : rw -> option srt -> RDR) (h : Name) (args : list rw)
      (exp : option srt) (e : rw) :
    Forall (Sound R) args ->
    forall ents res, over_syms_ R h args exp e ents = rd_ok res ->
      syms_prop h args exp ents res.
  Proof.
    intros HF ents. induction ents as [|[ss [dom cod]] ents IH]; intros res H c.
    - rewrite over_syms_nil in H. injection H as <-. simpl.
      split; [intros [] | intros [ss [dom [cod [[] _]]]]].
    - revert H. rewrite over_syms_cons.
      destruct (Name_eq_dec (sym_name ss) h) as [E | N].
      + destruct (go_ R dom e 0 args [[]]) as [outs|why] eqn:Hg;
          [| intro H; discriminate H].
        destruct (over_syms_ R h args exp e ents) as [rest|why] eqn:Hr;
          [| intro H; discriminate H].
        intro H. injection H as <-.
        pose proof (go_spec R dom e args HF 0 [[]] outs Hg) as Gs.
        assert (Ihs : syms_prop h args exp ents rest).
        { first [exact (IH rest Hr) | exact (IH rest eq_refl)]. }
        rewrite in_app_iff. split.
        * intros [Hc | Hc].
          -- destruct (EOK exp (s_ty cod)) eqn:Hk; [| contradiction].
             apply in_map_iff in Hc as [o [Hoc Ho]].
             apply Gs in Ho as [o0 [os [-> [Ho0 Hos]]]].
             simpl in Ho0. destruct Ho0 as [<- | []]. simpl in Hos, Hoc.
             exists ss, dom, cod. split; [left; reflexivity |].
             split; [exact E |]. split; [exact Hk |].
             exists os. split; [exact Hos | symmetry; exact Hoc].
          -- apply Ihs in Hc as [ss' [dom' [cod' [Hin Hr']]]].
             exists ss', dom', cod'. split; [right; exact Hin | exact Hr'].
        * intros [ss' [dom' [cod' [[Heq | Hin] [Hn [Hk [os [Hos Hc]]]]]]]].
          -- left. injection Heq as H1 H2 H3.
             subst. rewrite Hk. apply in_map_iff. exists os.
             split; [reflexivity |]. apply Gs.
             exists [], os. split; [reflexivity |]. split; [left; reflexivity |].
             exact Hos.
          -- right. apply Ihs. exists ss', dom', cod'.
             split; [exact Hin |]. split; [exact Hn |]. split; [exact Hk |].
             exists os. split; assumption.
      + intro H.
        assert (Ihs : syms_prop h args exp ents res).
        { first [exact (IH res H) | exact (IH res eq_refl)]. }
        rewrite (Ihs c). split.
        * intros [ss' [dom' [cod' [Hin Hr]]]].
          exists ss', dom', cod'. split; [right; exact Hin | exact Hr].
        * intros [ss' [dom' [cod' [[Heq | Hin] Hr]]]].
          -- exfalso. injection Heq as H1 H2 H3. subst.
             destruct Hr as [Hn _]. apply N. exact Hn.
          -- exists ss', dom', cod'. split; assumption.
  Qed.


  (* ---- foreign keys and attributes ---- *)

  Local Abbreviation fk_alt h x exp en c :=
    (exists src tgt t,
       assoc_lookup Fk_eq_dec (fk_key en h) fks = Some (src, tgt) /\
       EOK exp (s_en tgt) = true /\ RD x (Some (s_en src)) t (s_en src) /\
       c = (t_fk (fk_key en h) t, s_en tgt)).

  Local Abbreviation att_alt h x exp en c :=
    (exists src ty t,
       assoc_lookup Att_eq_dec (att_key en h) atts = Some (src, ty) /\
       EOK exp (s_ty ty) = true /\ RD x (Some (s_en src)) t (s_en src) /\
       c = (t_att (att_key en h) t, s_ty ty)).

  Lemma fk_res_spec R h x exp en (Hx : Sound R x) fcs :
    fk_res_ R h x exp en = rd_ok fcs ->
    forall c, In c fcs <-> fk_alt h x exp en c.
  Proof.
    unfold fk_res_. intros H c. revert H.
    destruct (assoc_lookup Fk_eq_dec (fk_key en h) fks) as [[src tgt]|] eqn:Hl.
    - destruct (R x (Some (s_en src))) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (Hx _ _ Hr) as Hz.
      destruct (EOK exp (s_en tgt)) eqn:Hk.
      + split.
        * intro Hc. apply in_map_iff in Hc as [y [Hy Hf]].
          apply filter_In in Hf as [Hyz Hs]. apply srt_eqb_iff in Hs.
          destruct y as [t s]. simpl in Hs, Hy. subst s.
          exists src, tgt, t. split; [reflexivity |]. split; [exact Hk |].
          split.
          -- apply Hz. exact Hyz.
          -- symmetry. exact Hy.
        * intros [src' [tgt' [t' [Hs [Hk' [Hrd Hc]]]]]].
          destruct (some_pair_inj _ _ _ _ Hs) as [E1 E2].
          subst src' tgt' c.
          apply in_map_iff. exists (t', s_en src). split; [reflexivity |].
          apply filter_In. split; [apply Hz; exact Hrd | apply srt_eqb_iff; reflexivity].
      + simpl. split; [intros [] |].
        intros [src' [tgt' [t' [Hs [Hk' _]]]]].
        destruct (some_pair_inj _ _ _ _ Hs) as [E1 E2]. subst src' tgt'.
        congruence.
    - intro H. injection H as <-. simpl. split; [intros [] |].
      intros [src [tgt [t [Hs _]]]]. discriminate Hs.
  Qed.

  Lemma att_res_spec R h x exp en (Hx : Sound R x) acs :
    att_res_ R h x exp en = rd_ok acs ->
    forall c, In c acs <-> att_alt h x exp en c.
  Proof.
    unfold att_res_. intros H c. revert H.
    destruct (assoc_lookup Att_eq_dec (att_key en h) atts) as [[src ty]|] eqn:Hl.
    - destruct (R x (Some (s_en src))) as [z|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (Hx _ _ Hr) as Hz.
      destruct (EOK exp (s_ty ty)) eqn:Hk.
      + split.
        * intro Hc. apply in_map_iff in Hc as [y [Hy Hf]].
          apply filter_In in Hf as [Hyz Hs]. apply srt_eqb_iff in Hs.
          destruct y as [t s]. simpl in Hs, Hy. subst s.
          exists src, ty, t. split; [reflexivity |]. split; [exact Hk |].
          split.
          -- apply Hz. exact Hyz.
          -- symmetry. exact Hy.
        * intros [src' [ty' [t' [Hs [Hk' [Hrd Hc]]]]]].
          destruct (some_pair_inj _ _ _ _ Hs) as [E1 E2].
          subst src' ty' c.
          apply in_map_iff. exists (t', s_en src). split; [reflexivity |].
          apply filter_In. split; [apply Hz; exact Hrd | apply srt_eqb_iff; reflexivity].
      + simpl. split; [intros [] |].
        intros [src' [ty' [t' [Hs [Hk' _]]]]].
        destruct (some_pair_inj _ _ _ _ Hs) as [E1 E2]. subst src' ty'.
        congruence.
    - intro H. injection H as <-. simpl. split; [intros [] |].
      intros [src [ty [t [Hs _]]]]. discriminate Hs.
  Qed.

  Lemma over_ens_spec R h x exp (Hx : Sound R x) :
    forall es res, over_ens_ R h x exp es = rd_ok res ->
      forall c, In c res <->
        exists en, In en es /\ (fk_alt h x exp en c \/ att_alt h x exp en c).
  Proof.
    intros es. induction es as [|en es IH]; intros res H c.
    - rewrite over_ens_nil in H. injection H as <-. simpl.
      split; [intros [] | intros [en [[] _]]].
    - revert H. rewrite over_ens_cons.
      destruct (fk_res_ R h x exp en) as [fcs|why] eqn:Hf;
        [| intro H; discriminate H].
      destruct (att_res_ R h x exp en) as [acs|why] eqn:Ha;
        [| intro H; discriminate H].
      destruct (over_ens_ R h x exp es) as [rest|why] eqn:Hr;
        [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (fk_res_spec R h x exp en Hx fcs Hf) as Hfs.
      pose proof (att_res_spec R h x exp en Hx acs Ha) as Has.
      assert (Ihs : forall c, In c rest <->
        exists en, In en es /\ (fk_alt h x exp en c \/ att_alt h x exp en c)).
      { first [exact (IH rest Hr) | exact (IH rest eq_refl)]. }
      rewrite !in_app_iff. split.
      + intros [Hc | [Hc | Hc]].
        * exists en. split; [left; reflexivity | left; apply Hfs; exact Hc].
        * exists en. split; [left; reflexivity | right; apply Has; exact Hc].
        * apply Ihs in Hc as [en' [Hin Hr']].
          exists en'. split; [right; exact Hin | exact Hr'].
      + intros [en' [[E | Hin] Halt]].
        * subst en'. destruct Halt as [Hk | Ha'].
          -- left. apply Hfs. exact Hk.
          -- right. left. apply Has. exact Ha'.
        * right. right. apply Ihs. exists en'. split; assumption.
  Qed.

  Lemma fa_spec R h args exp facs :
    Forall (Sound R) args -> fa_ R h args exp = rd_ok facs ->
    forall c, In c facs <->
      exists x, args = [x] /\
        exists en, In en ens /\ (fk_alt h x exp en c \/ att_alt h x exp en c).
  Proof.
    intros HF H c. destruct args as [|x [|y args']]; cbn [fa_] in H.
    - injection H as <-. simpl. split; [intros [] |].
      intros [x [Hx _]]. discriminate Hx.
    - pose proof (Forall_inv HF) as Hx.
      rewrite (over_ens_spec R h x exp Hx ens facs H c). split.
      + intros [en Hen]. exists x. split; [reflexivity |]. exists en. exact Hen.
      + intros [x' [Ex [en Hen]]]. injection Ex as Ex. subst x'.
        exists en. exact Hen.
    - injection H as <-. simpl. split; [intros [] |].
      intros [x' [Hx _]]. discriminate Hx.
  Qed.

  (* ---- generators, labelled nulls, external values ---- *)

  Lemma gcs_spec h args exp c :
    In c (gcs_ h args exp) <->
      args = [] /\ exists en, assoc_lookup Name_eq_dec h gens = Some en /\
        EOK exp (s_en en) = true /\ c = (t_gen h, s_en en).
  Proof.
    destruct args as [|a args']; cbn [gcs_].
    - destruct (assoc_lookup Name_eq_dec h gens) as [en|] eqn:Hl.
      + destruct (EOK exp (s_en en)) eqn:Hk.
        * split.
          -- intros [<- | []]. split; [reflexivity |]. exists en.
             split; [reflexivity | split; [exact Hk | reflexivity]].
          -- intros [_ [en' [Hs [Hk' ->]]]]. injection Hs as E. subst en'.
             left. reflexivity.
        * split; [intros [] |].
          intros [_ [en' [Hs [Hk' _]]]]. injection Hs as E. subst en'.
          congruence.
      + split; [intros [] |].
        intros [_ [en' [Hs _]]]. discriminate Hs.
    - split; [intros [] |]. intros [Hx _]. discriminate Hx.
  Qed.

  Lemma prim_cands_spec h exp c :
    In c (PRIM h exp) <->
      exists ty v, In ty tys /\ exp = Some (s_ty ty) /\ parse ty h = Some v /\
        c = (t_obj v ty, s_ty ty).
  Proof.
    unfold prim_cands. rewrite in_flat_map. split.
    - intros [ty [Hty Hc]]. cbv beta in Hc.
      destruct exp as [s'|]; [| contradiction].
      destruct (SEQ s' (s_ty ty)) eqn:Hs; [| contradiction].
      destruct (parse ty h) as [v|] eqn:Hp; [| contradiction].
      destruct Hc as [<- | []]. apply srt_eqb_iff in Hs.
      exists ty, v. split; [exact Hty |]. split; [rewrite Hs; reflexivity |].
      split; [exact Hp | reflexivity].
    - intros [ty [v [Hty [-> [Hp ->]]]]]. exists ty. split; [exact Hty |].
      cbv beta.
      assert (Hs : SEQ (s_ty ty) (s_ty ty) = true)
        by (apply srt_eqb_iff; reflexivity).
      rewrite Hs, Hp. left. reflexivity.
  Qed.

  Lemma kcs_spec h args exp pre c :
    In c (kcs_ h args exp pre) <->
      args = [] /\
      ((exists ty, assoc_lookup Name_eq_dec h sks = Some ty /\
          EOK exp (s_ty ty) = true /\ c = (t_sk h, s_ty ty)) \/
       (assoc_lookup Name_eq_dec h sks = None /\ pre = [] /\ In c (PRIM h exp))).
  Proof.
    destruct args as [|a args']; cbn [kcs_].
    - destruct (assoc_lookup Name_eq_dec h sks) as [ty|] eqn:Hl.
      + destruct (EOK exp (s_ty ty)) eqn:Hk.
        * split.
          -- intros [<- | []]. split; [reflexivity |]. left. exists ty.
             split; [reflexivity | split; [exact Hk | reflexivity]].
          -- intros [_ [[ty' [Hs [Hk' ->]]] | [Hn _]]].
             ++ injection Hs as E. subst ty'. left. reflexivity.
             ++ discriminate Hn.
        * split; [intros [] |].
          intros [_ [[ty' [Hs [Hk' _]]] | [Hn _]]].
          -- injection Hs as E. subst ty'. congruence.
          -- discriminate Hn.
      + destruct pre as [|p pre'].
        * split.
          -- intro Hc. split; [reflexivity |]. right.
             split; [reflexivity | split; [reflexivity | exact Hc]].
          -- intros [_ [[ty' [Hs _]] | [_ [_ Hc]]]];
               [discriminate Hs | exact Hc].
        * split; [intros [] |].
          intros [_ [[ty' [Hs _]] | [_ [Hp _]]]];
            [discriminate Hs | discriminate Hp].
    - split; [intros [] |]. intros [Hx _]. discriminate Hx.
  Qed.


  Lemma nil_of_no_in {A : Type} (l : list A) : (forall x, ~ In x l) -> l = [].
  Proof.
    destruct l as [|a l]; [reflexivity |]. intro H. exfalso.
    apply (H a). left. reflexivity.
  Qed.

  Lemma app_spec R h args exp cs :
    Forall (Sound R) args -> app_ R h args exp = rd_ok cs ->
    NoDup cs /\ forall t s, In (t, s) cs <-> RD (raw_app h args) exp t s.
  Proof.
    intros HF H. unfold app_ in H. revert H.
    destruct (over_syms_ R h args exp (raw_app h args)
                (first_entries Sym_eq_dec syms)) as [scs|why] eqn:Hs;
      [| intro H; discriminate H].
    destruct (fa_ R h args exp) as [facs|why] eqn:Hf;
      [| intro H; discriminate H].
    intro H. injection H as <-.
    pose proof (over_syms_spec R h args exp _ HF _ _ Hs) as Sp.
    pose proof (fa_spec R h args exp facs HF Hf) as Fp.
    split.
    { unfold dedup. apply dedup_from_nodup. exact cand_eqb_iff. }
    intros t s. rewrite (dedup_spec CEQ cand_eqb_iff). rewrite !in_app_iff.
    split.
    - intros [Hc | [Hc | [Hc | Hc]]].
      + apply Sp in Hc as [ss [dom [cod [Hin [Hn [Hk [os [Hos Hc]]]]]]]].
        injection Hc as E1 E2. subst.
        apply first_entries_spec in Hin.
        eapply rd_symb; [exact Hin | first [reflexivity | exact Hn] | apply ar_of_ard; exact Hos | exact Hk].
      + apply Fp in Hc as [x [-> [en [Hen [Hfk | Hat]]]]].
        * destruct Hfk as [src [tgt [t' [Hl [Hk [Hrd Hc]]]]]].
          injection Hc as E1 E2. subst.
          eapply rd_fkey; [exact Hen | eapply lk_some; exact Hl | exact Hrd | exact Hk].
        * destruct Hat as [src [ty [t' [Hl [Hk [Hrd Hc]]]]]].
          injection Hc as E1 E2. subst.
          eapply rd_attr; [exact Hen | eapply lk_some; exact Hl | exact Hrd | exact Hk].
      + apply gcs_spec in Hc as [-> [en [Hl [Hk Hc]]]].
        injection Hc as E1 E2. subst.
        eapply rd_gene; [eapply lk_some; exact Hl | exact Hk].
      + apply kcs_spec in Hc as [-> [[ty [Hl [Hk Hc]]] | [Hl [Hpre Hc]]]].
        * injection Hc as E1 E2. subst.
          eapply rd_null; [eapply lk_some; exact Hl | exact Hk].
        * apply prim_cands_spec in Hc as [ty [v [Hty [Hexp [Hp Hc]]]]].
          injection Hc as E1 E2. subst.
          eapply rd_prim.
          -- eapply lk_none; exact Hl.
          -- intros t0 s0 Hb.
             destruct Hb as [[ss [dom [cod [Hm [Hn [-> [-> Hk]]]]]]]
                            | [en [Hm [-> [-> Hk]]]]].
             ++ assert (Hin : In (t_sym ss [], s_ty cod) scs).
                { apply Sp. exists ss, dom, cod.
                  split; [apply first_entries_spec; exact Hm |].
                  split; [exact Hn |]. split; [exact Hk |].
                  exists []. split; [constructor | reflexivity]. }
                apply app_eq_nil in Hpre as [Hscs _]. rewrite Hscs in Hin.
                exact Hin.
             ++ assert (Hin : In (t_gen h, s_en en) (gcs_ h [] (Some (s_ty ty)))).
                { apply gcs_spec. split; [reflexivity |]. exists en.
                  split; [eapply maps_to_lookup; exact Hm |].
                  split; [exact Hk | reflexivity]. }
                apply app_eq_nil in Hpre as [_ Hpre].
                apply app_eq_nil in Hpre as [_ Hg]. rewrite Hg in Hin.
                exact Hin.
          -- exact Hty.
          -- exact Hp.
    - intro Hrd.
      inversion Hrd as [ | h0 args0 exp0 ss dom cod ts Hm Hn Har Hk
                         | h0 x0 exp0 en src tgt t0 Hen Hm Hr Hk
                         | h0 x0 exp0 en src ty t0 Hen Hm Hr Hk
                         | h0 exp0 en Hm Hk
                         | h0 exp0 ty Hm Hk
                         | h0 ty v Hn Hb Hty Hp ]; subst.
      + left. apply Sp. destruct (ard_of_ar _ _ _ Har) as [os [Hos ->]].
        exists ss, dom, cod. split; [apply first_entries_spec; exact Hm |].
        split; [first [reflexivity | exact Hn] |]. split; [exact Hk |].
        exists os. split; [exact Hos | reflexivity].
      + right. left. apply Fp. exists x0. split; [reflexivity |].
        exists en. split; [exact Hen | left].
        exists src, tgt, t0. split; [eapply maps_to_lookup; exact Hm |].
        split; [exact Hk |]. split; [exact Hr | reflexivity].
      + right. left. apply Fp. exists x0. split; [reflexivity |].
        exists en. split; [exact Hen | right].
        exists src, ty, t0. split; [eapply maps_to_lookup; exact Hm |].
        split; [exact Hk |]. split; [exact Hr | reflexivity].
      + right. right. left. apply gcs_spec. split; [reflexivity |].
        exists en. split; [eapply maps_to_lookup; exact Hm |].
        split; [exact Hk | reflexivity].
      + right. right. right. apply kcs_spec. split; [reflexivity | left].
        exists ty. split; [eapply maps_to_lookup; exact Hm |].
        split; [exact Hk | reflexivity].
      + right. right. right. apply kcs_spec. split; [reflexivity | right].
        split; [eapply no_key_lookup; exact Hn |]. split.
        * apply nil_of_no_in. intros [t1 s1] Hin. rewrite !in_app_iff in Hin.
          apply (Hb t1 s1).
          destruct Hin as [Hin | [Hin | Hin]].
          -- apply Sp in Hin as [ss [dom [cod [Hin' [Hn' [Hk' [os [Hos Hc]]]]]]]].
             pose proof (ard_nil_inv _ _ Hos) as ->.
             injection Hc as E1 E2. subst.
             left. exists ss, dom, cod.
             split; [apply first_entries_spec in Hin'; exact Hin' |].
             split; [first [reflexivity | exact Hn'] |]. split; [reflexivity |].
             split; [reflexivity | exact Hk'].
          -- apply Fp in Hin as [x [Hx _]]. discriminate Hx.
          -- apply gcs_spec in Hin as [_ [en [Hl [Hk' Hc]]]].
             injection Hc as E1 E2. subst.
             right. exists en. split; [eapply lk_some; exact Hl |].
             split; [reflexivity |]. split; [reflexivity | exact Hk'].
        * apply prim_cands_spec. exists ty, v.
          split; [exact Hty |]. split; [reflexivity |].
          split; [exact Hp | reflexivity].
  Qed.

  Lemma read_side_sound (e : rw) :
    forall exp cs, RS e exp = rd_ok cs ->
      NoDup cs /\ forall t s, In (t, s) cs <-> RD e exp t s.
  Proof.
    revert e.
    refine (raw_induction_proof Name
      (fun e => forall exp cs, RS e exp = rd_ok cs ->
         NoDup cs /\ forall t s, In (t, s) cs <-> RD e exp t s) _ _).
    - intros h args HF exp cs H. rewrite read_side_app in H.
      eapply app_spec; [| exact H].
      eapply Forall_impl; [| exact HF].
      intros x Hx exp0 z Hz t s. cbv beta in Hx.
      exact (proj2 (Hx exp0 z Hz) t s).
    - intros h a exp cs H. rewrite read_side_ann in H. revert H.
      destruct (mem_dec Name_eq_dec a tys) eqn:Hm; [| intro H; discriminate H].
      destruct (parse a h) as [v|] eqn:Hp; [| intro H; discriminate H].
      intro H. injection H as <-.
      pose proof (proj1 (mem_dec_in_iff Name_eq_dec a tys) Hm) as Hin.
      destruct (EOK exp (s_ty a)) eqn:Hk.
      + split.
        * constructor; [intros [] | constructor].
        * intros t s. simpl. split.
          -- intros [E | []]. injection E as <- <-.
             apply rd_annot; assumption.
          -- intro Hr.
             inversion Hr as [h0 a0 exp0 v0 Hin0 Hp0 Hk0 | | | | | | ].
             left. replace v0 with v by congruence. reflexivity.
      + split.
        * constructor.
        * intros t s. simpl. split; [intros [] |].
          intro Hr.
          inversion Hr as [h0 a0 exp0 v0 Hin0 Hp0 Hk0 | | | | | | ].
          congruence.
  Qed.

  (* ---- one equation ---- *)

  Local Abbreviation EQP := (eq_pairs Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                           Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation TRQ := (triple_eqb Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec
                           Fk_eq_dec Att_eq_dec Obj_eq_dec).
  Local Abbreviation LEXP := (lhs_expect Name Sym Fk Att Obj Name_eq_dec sym_name
                            fk_key att_key parse Sc gens sks).
  Local Abbreviation ER := (eq_reading Name Sym Fk Att Obj Name_eq_dec sym_name
                          fk_key att_key parse Sc gens sks).
  Local Abbreviation READEQ := (read_eq Name Sym Fk Att Obj Name_eq_dec
                              Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec sym_name
                              fk_key att_key parse Sc gens sks).

  Lemma triple_eqb_iff (p q : tm * tm * srt) : TRQ p q = true <-> p = q.
  Proof.
    destruct p as [[a b] s], q as [[a' b'] s']. unfold triple_eqb.
    rewrite !andb_true_iff, tm_eqb_iff, tm_eqb_iff, srt_eqb_iff.
    split.
    - intros [[A B] C]. congruence.
    - intro H. inversion H. subst. repeat split.
  Qed.

  Lemma eq_pairs_in exp ls rs a b s :
    In (a, b, s) (EQP exp ls rs) <->
      In (a, s) ls /\ In (b, s) rs /\ EOK exp s = true.
  Proof.
    unfold eq_pairs. rewrite (dedup_spec TRQ triple_eqb_iff). rewrite in_flat_map.
    split.
    - intros [[t1 s1] [Hp Hin]]. apply in_flat_map in Hin as [[t2 s2] [Hq Hin]].
      cbn [fst snd] in Hin.
      destruct (SEQ s1 s2 && EOK exp s1) eqn:Hb; [| contradiction].
      apply andb_true_iff in Hb as [H1 H2]. apply srt_eqb_iff in H1.
      destruct Hin as [E | []]. inversion E. subst.
      split; [exact Hp | split; [exact Hq | exact H2]].
    - intros [Ha [Hb Hk]]. exists (a, s). split; [exact Ha |].
      apply in_flat_map. exists (b, s). split; [exact Hb |].
      cbn [fst snd].
      assert (Hs : SEQ s s = true) by (apply srt_eqb_iff; reflexivity).
      rewrite Hs, Hk. left. reflexivity.
  Qed.

  Lemma eq_pairs_nodup exp ls rs : NoDup (EQP exp ls rs).
  Proof.
    unfold eq_pairs, dedup. apply dedup_from_nodup. exact triple_eqb_iff.
  Qed.

  Lemma lhs_exp_ok l exp ls :
    RS l None = rd_ok ls -> LEXP l exp ->
    lhs_exp Name Sym Fk Att Obj ls = exp.
  Proof.
    intros Hl Hexp.
    destruct (read_side_sound l None ls Hl) as [Nd Iff].
    destruct Hexp as [[t [s [[Hu1 Hu2] ->]]] | [Hnu ->]].
    - destruct ls as [|[tc sc] [|[tc2 sc2] rest]].
      + exfalso. pose proof (proj2 (Iff t s) Hu1) as Hin. destruct Hin.
      + pose proof (Hu2 tc sc (proj1 (Iff tc sc) (or_introl eq_refl))) as [E1 E2].
        subst. reflexivity.
      + exfalso.
        pose proof (Hu2 tc sc (proj1 (Iff tc sc) (or_introl eq_refl))) as [E1 E2].
        pose proof (Hu2 tc2 sc2
          (proj1 (Iff tc2 sc2) (or_intror (or_introl eq_refl)))) as [E3 E4].
        inversion Nd as [| x xs Hni ND']. apply Hni. left.
        subst. reflexivity.
    - destruct ls as [|[t s] [|c2 rest]]; [reflexivity | | reflexivity].
      exfalso. apply Hnu. exists t, s. split; [apply Iff; left; reflexivity |].
      intros t' s' Hr. apply Iff in Hr. simpl in Hr. destruct Hr as [E | []].
      injection E as E1 E2. split; congruence.
  Qed.

  Definition pick (P : list (tm * tm * srt)) : option (tm * tm) :=
    match P with
    | [(a, b, _)] => Some (a, b)
    | _ => None
    end.

  Lemma read_eq_match l r exp ls rs a b :
    RS l None = rd_ok ls -> LEXP l exp -> RS r exp = rd_ok rs ->
    (READEQ l r = rd_ok (a, b) <-> pick (EQP exp ls rs) = Some (a, b)).
  Proof.
    intros Hl Hexp Hr. unfold read_eq. rewrite Hl.
    destruct ls as [|c0 ls0].
    - assert (HP : EQP exp [] rs = []) by reflexivity. rewrite HP.
      unfold pick. split; intro H; discriminate H.
    - cbv zeta. rewrite (lhs_exp_ok l exp (c0 :: ls0) Hl Hexp). rewrite Hr.
      destruct rs as [|d rs0].
      + assert (HP : EQP exp (c0 :: ls0) [] = []).
        { apply nil_of_no_in. intros [[a1 b1] s1] Hin.
          apply eq_pairs_in in Hin as [_ [Hb _]]. exact Hb. }
        rewrite HP. unfold pick. split; intro H; discriminate H.
      + unfold pick.
        destruct (EQP exp (c0 :: ls0) (d :: rs0))
          as [|[[a1 b1] s1] [|p2 ps]]; cbv iota; split; intro H;
          first [discriminate H | inversion H; subst; reflexivity].
  Qed.

  Lemma read_eq_iff l r exp ls rs a b :
    RS l None = rd_ok ls -> LEXP l exp -> RS r exp = rd_ok rs ->
    (READEQ l r = rd_ok (a, b) <->
     exists s, ER l r exp a b s /\
       forall a' b' s', ER l r exp a' b' s' -> a' = a /\ b' = b /\ s' = s).
  Proof.
    intros Hl Hexp Hr.
    rewrite (read_eq_match l r exp ls rs a b Hl Hexp Hr). unfold pick.
    destruct (read_side_sound l None ls Hl) as [Nl Il].
    destruct (read_side_sound r exp rs Hr) as [Nr Ir].
    assert (Mem : forall a0 b0 s0, In (a0, b0, s0) (EQP exp ls rs) <->
                                   ER l r exp a0 b0 s0).
    { intros a0 b0 s0. rewrite eq_pairs_in. unfold eq_reading.
      rewrite Il, Ir. reflexivity. }
    pose proof (eq_pairs_nodup exp ls rs) as ND.
    destruct (EQP exp ls rs) as [|[[a1 b1] s1] [|[[a2 b2] s2] ps]] eqn:HP;
      cbv iota.
    - split; [intro H; discriminate H |].
      intros [s [Her _]]. apply Mem in Her. destruct Her.
    - split.
      + intro H. inversion H. subst. exists s1. split.
        * apply Mem. left. reflexivity.
        * intros a' b' s' Her. apply Mem in Her. destruct Her as [E | []].
          inversion E. subst. repeat split.
      + intros [s [Her Hu]]. apply Mem in Her. destruct Her as [E | []].
        inversion E. subst. reflexivity.
    - split; [intro H; discriminate H |].
      intros [s [Her Hu]]. exfalso.
      pose proof (Hu a1 b1 s1 (proj1 (Mem a1 b1 s1) (or_introl eq_refl)))
        as [E1 [E2 E3]].
      pose proof (Hu a2 b2 s2
        (proj1 (Mem a2 b2 s2) (or_intror (or_introl eq_refl)))) as [E4 [E5 E6]].
      inversion ND as [| x xs Hni ND']. apply Hni. left.
      subst. reflexivity.
  Qed.

End ReadProofs.

Definition read_side_correct_proof : read_side_correct.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc gens sks e exp cs H.
  eapply read_side_sound. exact H.
Qed.

Definition read_eq_correct_proof : read_eq_correct.
Proof.
  intros Name Sym Fk Att Obj Name_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec sym_name fk_key att_key parse Sc gens sks l r exp ls rs a b.
  cbv zeta. intros Hl Hexp Hr.
  eapply read_eq_iff; eassumption.
Qed.
