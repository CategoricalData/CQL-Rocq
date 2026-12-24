(* Step ecl_s_where_q2 of eval-comp-law.
   On a full tuple of T2 rows, both sides of every WHERE equation of a
   Q2 block read (ev_trans1) to terms. The block is well sorted
   (eqc_accepted_built), all its FROM variables are entity-sorted and
   distinct, and every cell of a full tuple is a row of T2, which has a
   representative. Nothing is assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check.
From CqlCoq Require Proofs.base_term Proofs.base_term_type Proofs.eval_query_check
  Proofs.sort_with_check_agree Proofs.eval_inst_valid_rows Proofs.eval_inst_valid_parta.
From CqlCoq Require Import Proofs.eval_inst_valid_rows Proofs.eval_inst_valid_parta.
From CqlCoq Require Import Proofs.eval_comp_law_iface.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* A key with an entry has a first entry. *)
Lemma wq_key_lookup {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  In (k, v) l -> exists v', Spec.base_saturate.key_lookup dec k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [intros []|].
  intros [H|H].
  - injection H as -> ->. destruct (dec k k) as [_|n]; [eexists; reflexivity|congruence].
  - destruct (dec k k') as [_|_]; [eexists; reflexivity|exact (IH H)].
Qed.

Lemma wq_f2 {A B : Type} (R : A -> B -> Prop) (l : list A) (xs : list B) :
  Forall2 R l xs -> forall a, In a l -> exists x, In (a, x) (combine l xs) /\ R a x.
Proof.
  induction 1 as [|p x l xs HR HF IH]; intros a Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists x. split; [left; reflexivity|exact HR].
  - destruct (IH a Hin) as (x' & H1 & H2). exists x'. split; [right; exact H1|exact H2].
Qed.

Lemma wq_combine_map {A B C : Type} (f : B -> C) (l : list A) (xs : list B) :
  combine l (map f xs) = map (fun p => (fst p, f (snd p))) (combine l xs).
Proof.
  revert xs; induction l as [|a l IH]; intros [|x xs]; cbn; try reflexivity.
  rewrite IH. reflexivity.
Qed.

Lemma wq_map_fst_combine {A B : Type} (l : list A) (l' : list B) :
  length l = length l' -> map fst (combine l l') = l.
Proof.
  revert l'. induction l as [|a l IH]; intros [|b l'] H; cbn in *; try congruence.
  f_equal. apply IH. congruence.
Qed.

Lemma wq_in_combine_fst {A B C : Type} (l : list (A * C)) (xs : list B) a c x :
  In ((a, c), x) (combine l xs) -> In (a, x) (combine (map fst l) xs).
Proof.
  revert xs. induction l as [|[a' c'] l IH]; intros [|x' xs] H; cbn in H |- *;
    try contradiction.
  destruct H as [H|H]; [left; congruence|right; exact (IH _ H)].
Qed.

Lemma wq_cells {V Ty Sym En Fk Att En2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (from : list (V * (En + Ty))) (e : En2)
    (r : eval_row V Ty En2 Sym Fk Att Gen Sk Obj) :
  NoDup (map fst from) -> ecl_fits En_eq_dec T from e r ->
  forall g en, In (g, inl en) from ->
  exists x, assoc_lookup V_eq_dec g (er_cells r) = Some (inl x : eval_cell V Ty Sym Fk Att Gen Sk Obj)
            /\ In x (sat_en En_eq_dec T en).
Proof.
  intros Hnd (xs & HF & ->) g en Hin. cbn [er_cells].
  destruct (wq_f2 _ _ _ HF _ Hin) as (x & Hc & (en' & Hen' & Hx)).
  cbn in Hen'. injection Hen' as <-.
  exists x. split; [|exact Hx].
  apply Proofs.eval_inst_valid_rows.evr_lookup_nodup.
  - rewrite map_rev, wq_map_fst_combine.
    + apply NoDup_rev. exact Hnd.
    + rewrite !length_map. exact (Forall2_length HF).
  - apply -> in_rev. rewrite wq_combine_map.
    exact (@in_map _ _ (fun p : V * nat => (fst p,
      (inl (snd p) : eval_cell V Ty Sym Fk Att Gen Sk Obj))) _ (g, x)
      (wq_in_combine_fst _ _ _ _ _ Hc)).
Qed.

Section Trans.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Context (obj_test : Cls -> Obj -> obj_verdict)
        (V_eq_dec : forall x y : V, {x = y} + {x <> y})
        (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
        (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
        (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
        (done : list V).

Local Abbreviation tr :=
  (E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec T r done).

Lemma wq_trans_some
    (Hsk : td_sks D = [])
    (Hg : forall g en, maps_to (td_gens D) g en ->
            exists u, tr (t_gen g) = E.ev_ok (Some u)) :
  forall (t : term V Ty Sym Fk1 Att1 V V Obj) s, has_sort obj_test D [] [] t s ->
    exists u, tr t = E.ev_ok (Some u).
Proof.
  intro t.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj
    (fun t => forall s, has_sort obj_test D [] [] t s ->
       exists u, tr t = E.ev_ok (Some u)) _ _ _ _ _ _ _ t); clear t.
  - intros x s H. inversion H; subst;
      match goal with Hm : maps_to [] _ _ |- _ =>
        destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - intros f args IH s H.
    inversion H as [| | |f' args' dom cod Hm HF Hd| | | |]; subst.
    cbn [E.ev_trans1].
    match goal with |- context [E.ev_bind (?F args)] => set (F0 := F) end.
    assert (Gx : exists us, F0 args = E.ev_ok (Some us)).
    { clear - IH HF. subst F0. revert dom HF.
      induction IH as [|a args Ha _ IH']; intros dom HF;
        inversion HF as [|a' d args' dom' Had HF']; subst.
      - exists []. reflexivity.
      - destruct (Ha _ Had) as (u & Hu1).
        destruct (IH' _ HF') as (us & Hus1).
        exists (u :: us). cbn. rewrite Hu1. cbn. rewrite Hus1. reflexivity. }
    destruct Gx as (us & G1).
    exists (t_sym f us). rewrite G1. reflexivity.
  - intros a arg IH s H. inversion H; subst.
    match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
      destruct (IH _ Ha) as (u & Hu1) end.
    exists (t_att a u). cbn. rewrite Hu1. reflexivity.
  - intros k arg IH s H. inversion H; subst.
    match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
      destruct (IH _ Ha) as (u & Hu1) end.
    exists (t_fk k u). cbn. rewrite Hu1. reflexivity.
  - intros g s H. inversion H; subst.
    match goal with Hm : maps_to _ g _ |- _ =>
      destruct (Hg _ _ Hm) as (u & Hu1) end.
    exists u. exact Hu1.
  - intros k s H. inversion H; subst.
    match goal with Hm : maps_to _ k _ |- _ =>
      rewrite Hsk in Hm; destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - intros o ty s H. exists (t_obj o ty). reflexivity.
Qed.

End Trans.

Lemma wq_maps_in {K X : Type} (l : list (K * X)) k v : maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Lemma wq_gens_in {V Ty En : Type} (from : list (V * (En + Ty))) g en :
  In (g, en) (qb_gens_of from) -> In (g, inl en) from.
Proof.
  induction from as [|[x [e|t]] from IH]; cbn; [intros []|..].
  - intros [H|H]; [left; congruence|right; exact (IH H)].
  - intro H. right. exact (IH H).
Qed.

Lemma wq_all {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (D : term_decls Ty En1 Sym Fk1 Att1 V V Cls)
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
    (from : list (V * (En1 + Ty))) (e : En2) :
  NoDup (map fst from) -> ecl_fits En1_eq_dec T from e r ->
  td_sks D = [] -> td_gens D = qb_gens_of from ->
  forall (t : term V Ty Sym Fk1 Att1 V V Obj) s, has_sort obj_test D [] [] t s ->
    exists u, E.ev_trans1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec T r (rev (map fst from)) t = E.ev_ok (Some u).
Proof.
  intros Hnd Hfit Hsk Hdg.
  apply (wq_trans_some obj_test V_eq_dec D T r _ Hsk).
  intros g en Hm. rewrite Hdg in Hm.
  pose proof (wq_gens_in _ _ _ (wq_maps_in _ _ _ Hm)) as Hin.
  destruct (wq_cells V_eq_dec En1_eq_dec T from e r Hnd Hfit g en Hin)
    as (x & Hc & Hx).
  destruct (evp_sat_en_row En1_eq_dec T en x Hx) as [u Hrow].
  destruct (wq_key_lookup Nat.eq_dec x (en, u) (sat_rows T) Hrow) as ([en' u'] & Hk).
  exists u'.
  cbn [E.ev_trans1]. unfold E.ev_mem, E.ev_cell_row, E.ev_cell, E.ev_repr.
  rewrite (evp_mem_in V_eq_dec g (rev (map fst from))).
  2:{ apply -> in_rev. exact (in_map fst _ _ Hin). }
  rewrite Hc. cbn [E.ev_bind E.ev_of_option].
  unfold sat_repr. rewrite Hk. reflexivity.
Qed.

Theorem ecl_s_where_q2_proof : ecl_s_where_q2.
Proof.
  unfold ecl_s_where_q2.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hsrc Hnm Hqok1 Hqok2 Hqc Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans
    Ho Ho1 Hread Ho12.
  intros e b2 Hb Hne s Hfit.
  unfold ecl_query_ok in Hqok2.
  destruct Hqok2 as (Hts & Hwf1 & Hwf2 & Hdr & Hchk & Hsks2 & Hnd2).
  pose proof (Hsorted := proj1 (proj2
    (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3
       Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec
       En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec
       Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk)))).
  destruct (Hsorted e b2 Hb) as (_ & _ & Hws).
  pose proof (Hsk' := Hsks2 e b2 Hb).
  pose proof (Hnd' := Hnd2 e b2 Hb).
  unfold ecl_eqs_hold. intros w Hw.
  destruct (Hws w Hw) as (s0 & Hsl & Hsr).
  unfold Spec.eval_query_check.q_frozen_type in Hsl, Hsr.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsl) as Tl.
  pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsr) as Tr.
  set (D1 := Spec.eval_query_check.q_frozen_decls V Ty En2 Sym Fk2 Att2 Obj Cls
               java_tys (q_src Q2) b2) in Tl, Tr.
  assert (Hdg : td_gens D1 = qb_gens_of (qb_from b2)) by reflexivity.
  pose proof (wq_all (Fk2:=Fk3) (Att2:=Att3) obj_test V_eq_dec En2_eq_dec D1 T2 s
     (qb_from b2) e Hnd' Hfit Hsk' Hdg) as Htr.
  destruct (Htr _ _ Tl) as (ul & Etl).
  destruct (Htr _ _ Tr) as (ur & Etr).
  exists ul, ur. repeat split; assumption.
Qed.

Print Assumptions ecl_s_where_q2_proof.
