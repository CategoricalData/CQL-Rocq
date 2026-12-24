(* Step ecl_s_onto of eval_comp_law: conjunct 3 of
   ecl_iso_rows. Every row of o12 at e is ecl_f of a row of o. Nothing
   here is assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.rel_query Spec.eval_inst
  Spec.eval_comp_law.
From CqlCoq Require Spec.eval_query_check Proofs.eval_query_check
  Proofs.base_term_type.
From CqlCoq Require Import Proofs.eval_comp_law_iface.
Set Warnings "-register-all".

(* ---- generic list helpers ---- *)

Lemma onto_maps_to_nil {K X : Type} (k : K) (v : X) : ~ maps_to ([] : list (K * X)) k v.
Proof. intros (l1 & l2 & H & _). destruct l1; discriminate. Qed.

Lemma onto_pick {A B C : Type} (P : A -> B -> C -> Prop) (l : list A) (xs : list B) :
  Forall2 (fun a b => exists c, P a b c) l xs ->
  exists cs, Forall2 (fun ab c => P (fst ab) (snd ab) c) (combine l xs) cs.
Proof.
  induction 1 as [|a b l xs [c Hc] _ (cs & IH)].
  - exists []. constructor.
  - exists (c :: cs). cbn. constructor; assumption.
Qed.

Lemma onto_f2_in {A B : Type} (R : A -> B -> Prop) (l : list A) (xs : list B) :
  Forall2 R l xs -> Forall2 (fun a b => In a l /\ R a b) l xs.
Proof.
  induction 1 as [|a b l xs H _ IH].
  - constructor.
  - constructor.
    + split; [left; reflexivity | exact H].
    + eapply Forall2_impl; [|exact IH]. intros a' b' [Hi Hr]. split; [right; exact Hi | exact Hr].
Qed.

Lemma onto_f2_ex_l {A B : Type} (R : A -> B -> Prop) (l : list A) (xs : list B) a :
  Forall2 R l xs -> In a l -> exists b, R a b.
Proof.
  induction 1 as [|a0 b0 l xs H _ IH]; intros Hi; [destruct Hi|].
  destruct Hi as [<-|Hi]; [exists b0; exact H | exact (IH Hi)].
Qed.

(* the lookup of the chosen rows *)
Lemma onto_lk {V X B C : Type} (Kd : forall x y : V, {x = y} + {x <> y})
    (P : (V * X) -> B -> C -> Prop) (l : list (V * X)) (xs : list B) (cs : list C) :
  NoDup (map fst l) -> length l = length xs ->
  Forall2 (fun ab c => P (fst ab) (snd ab) c) (combine l xs) cs ->
  Forall2 (fun p x => exists c, Spec.base_term_type.assoc_lookup Kd (fst p)
                         (combine (map fst l) cs) = Some c /\ P p x c) l xs.
Proof.
  revert xs cs. induction l as [|a l IH]; intros xs cs Hnd Hlen Hf.
  - destruct xs; [constructor | discriminate].
  - destruct xs as [|b xs]; [discriminate|].
    cbn in Hlen. injection Hlen as Hlen.
    cbn in Hf. inversion Hf as [|ab c abs cs' Hc Hf' Ec Ecs]; subst. cbn in Hc.
    inversion Hnd as [|? ? Hni Hnd']; subst.
    constructor.
    + exists c. split; [|exact Hc]. cbn.
      destruct (Kd (fst a) (fst a)) as [_|Hne]; [reflexivity | exfalso; apply Hne; reflexivity].
    + pose proof (IH xs cs' Hnd' Hlen Hf') as IH'.
      pose proof (onto_f2_in _ _ _ IH') as IH2.
      eapply Forall2_impl; [|exact IH2].
      intros p x' [Hip (c' & Hl & Hp)]. exists c'. split; [|exact Hp].
      cbn. destruct (Kd (fst p) (fst a)) as [E|_].
      * exfalso. apply Hni. rewrite <- E. apply in_map. exact Hip.
      * exact Hl.
Qed.

Lemma onto_map_comb {A B C D : Type} (F : A -> C * D) (h : B -> D) (l : list A) (xs : list B)
    (g : A -> C) :
  Forall2 (fun a b => F a = (g a, h b)) l xs ->
  map F l = combine (map g l) (map h xs).
Proof.
  induction 1 as [|a b l xs H _ IH]; [reflexivity|].
  cbn. rewrite H, IH. reflexivity.
Qed.

(* ---- a block with empty FROM has empty WHERE ---- *)

Lemma onto_no_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (t : term V Ty Sym Fk Att Gen Sk Obj) (s : sort Ty En) :
  sig_sorts (td_sig D) = [] -> td_gens D = [] -> td_sks D = [] ->
  ~ has_sort obj_test D (@nil (V * Ty)) (@nil (V * En)) t s.
Proof.
  intros E Eg Es H.
  induction H as [x ty Hm _ Hd|x en Hm _ Hd|o ty c Hm Ho Hd|f args dom cod Hm Ha Hd|
                  a arg en ty Hm Ha IH Hd|k arg en1 en2 Hm Ha IH Hd|g en Hm Hd|s ty Hm Hd].
  - exact (onto_maps_to_nil _ _ Hm).
  - exact (onto_maps_to_nil _ _ Hm).
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
  - unfold sort_declared, sig_has_sort in Hd. rewrite E in Hd. exact Hd.
  - exact IH.
  - rewrite Eg in Hm. exact (onto_maps_to_nil _ _ Hm).
  - rewrite Es in Hm. exact (onto_maps_to_nil _ _ Hm).
Qed.

Lemma onto_where_empty {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (d_of : En2 -> decider V Ty En1 Sym Fk1 Att1 V V Obj
                   (collage V Ty En1 Sym Fk1 Att1 V V Obj))
    (qfuel : nat) (fk_dv : Fk2 -> bool)
    (Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj) :
  ecl_query_ok java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    d_of qfuel fk_dv Q ->
  sch_ts (q_src Q) = ts_empty ->
  (forall e b, q_block_of En2_eq_dec Q e = Some b ->
     forall x en, In (x, inl en) (qb_from b) -> In en (sch_ens (q_src Q)))
  /\ (forall e b, q_block_of En2_eq_dec Q e = Some b -> qb_from b = [] -> qb_where b = []).
Proof.
  intros (_ & _ & _ & _ & Hchk & _) Hts.
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En1 Sym Fk1 Att1
    En2 Fk2 Att2 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec d_of qfuel
    fk_dv false Q (or_introl Hchk)) as (_ & Hs & _).
  split.
  - intros e b Eb x en Hin. destruct (Hs e b Eb) as (Hg & _ & _). apply (Hg x en).
    clear -Hin. induction (qb_from b) as [|[x' [en'|ty']] l IH]; cbn in *; [exact Hin| |].
    + destruct Hin as [E|Hin]; [left; injection E as <- <-; reflexivity | right; apply IH; exact Hin].
    + destruct Hin as [E|Hin]; [discriminate | apply IH; exact Hin].
  - intros e b Eb Hfrom. destruct (Hs e b Eb) as (_ & _ & Hw).
    destruct (qb_where b) as [|w ws] eqn:Ew; [reflexivity|]. exfalso.
    destruct (Hw w (or_introl eq_refl)) as (s & Hl & _).
    unfold Spec.eval_query_check.q_frozen_type in Hl.
    pose proof (proj1 (Proofs.base_term_type.term_type_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hl) as T.
    refine (onto_no_sort obj_test _ _ s _ _ _ T).
    + cbn. rewrite Hts. reflexivity.
    + cbn. rewrite Hfrom. reflexivity.
    + cbn. rewrite Hfrom. reflexivity.
Qed.

(* ---- the step ---- *)

Theorem ecl_s_onto_proof : ecl_s_onto.
Proof.
  intros Hro Hro1 Hro12 Hread Hdecl Hsplit Hw1 Hw2
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1
    d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12.
  cbv zeta.
  intros Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12
    e s He Hs.
  specialize (Hro V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hro; specialize (Hro Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hro1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hro1; specialize (Hro1 Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hro12 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hro12; specialize (Hro12 Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hread V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hread; specialize (Hread Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hdecl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hdecl; specialize (Hdecl Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hsplit V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hsplit; specialize (Hsplit Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hw1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hw1; specialize (Hw1 Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  specialize (Hw2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12); cbv zeta in Hw2; specialize (Hw2 Hsrc Hnm Hq1 Hq2 Hcomp Hts1 Hts2 Hts3 Hsks Hsch Hinst Hans Ho Ho1 Hrd Ho12).
  assert (Hq1' := onto_where_empty java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
    d_of1 qfuel fk_dv1 Q1 Hq1 (proj1 Hts1)).
  assert (Hq2' := onto_where_empty java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Obj_eq_dec
    d_of2 qfuel fk_dv2 Q2 Hq2 (eq_trans (f_equal sch_ts Hsrc) (proj1 Hts2))).
  destruct Hq2 as (_ & _ & _ & _ & _ & _ & Hnd2).
  destruct (Hro12 e He) as (b2 & Eb2 & Hiff12).
  destruct (proj1 (Hiff12 s) Hs) as (Hfit2 & Hcase2).
  destruct (Hdecl e He) as (b & b2' & ps & w1 & w2 & Eb & Eb2' & Eps & Ew1 & Ew2
    & Efrom & Ewhere).
  rewrite Eb2 in Eb2'. injection Eb2' as Eb2e. subst b2'.
  destruct Hfit2 as (xs & HF & Es).
  destruct Hread as (Rd1 & Rd2 & Rd3 & Rd4).
  set (V1 := ecl_out_view V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) in *.
  set (RID := ecl_row_id V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o1) in *.
  set (P := fun (p : V * (En2 + Ty)) (x : nat)
                  (c : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) =>
              exists en, snd p = inl en /\ In c (vw_rows V1 en) /\ RID c = Some x).
  assert (Hpf : Forall2 (fun p x => exists c, P p x c) (qb_from b2) xs).
  { eapply Forall2_impl; [|exact HF].
    intros p x (en & Hp & Hx).
    destruct (proj1 (Rd1 en x) Hx) as (c & Hc1 & Hc2).
    exists c, en. repeat split; assumption. }
  destruct (onto_pick P _ _ Hpf) as (cs & Hcs).
  assert (Hlk := onto_lk V_eq_dec P (qb_from b2) xs cs (Hnd2 e b2 Eb2)
    (Forall2_length HF) Hcs).
  set (g := fun (v : V) (e' : En2) =>
         match Spec.base_term_type.assoc_lookup V_eq_dec v
                 (combine (map fst (qb_from b2)) cs) with
         | Some c => c
         | None => mk_eval_row e' []
         end).
  assert (Hg : forall v e', In (v, inl e') (qb_from b2) ->
            exists x, In (g v e') (vw_rows V1 e') /\ RID (g v e') = Some x).
  { intros v e' Hin.
    destruct (onto_f2_ex_l _ _ _ _ Hlk Hin) as (x & c & Hl & en & Hen & Hc1 & Hc2).
    cbn in Hl, Hen. injection Hen as <-.
    exists x. unfold g. rewrite Hl. split; assumption. }
  assert (HG1 : forall v e', In (v, inl e') (qb_from b2) ->
            exists b1, q_block_of En2_eq_dec Q1 e' = Some b1
                       /\ ecl_fits En1_eq_dec T (qb_from b1) e' (g v e')).
  { intros v e' Hin.
    destruct (Hg v e' Hin) as (x & Hr1 & _).
    assert (Hens : In e' (sch_ens (q_dst Q1))).
    { rewrite <- Hsrc. exact (proj1 Hq2' e b2 Eb2 v e' Hin). }
    destruct (Hro1 e' Hens) as (b1 & Eb1 & Hiff).
    exists b1. split; [exact Eb1|].
    exact (proj1 (proj1 (Hiff (g v e')) Hr1)). }
  destruct (Hsplit e b b2 ps Eb Eb2 Eps Efrom) as (_ & _ & Hsp3).
  destruct (Hsp3 g HG1) as (r & Hfit & Hsub).
  assert (Hf : ecl_f Cls V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 En2_eq_dec En3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec nm y
                 ent1_cmp ent2_cmp entT_cmp Q1 Q2 o1 e r = s).
  { unfold ecl_f. rewrite Eb2, Eps. rewrite Es. f_equal. f_equal.
    apply (onto_map_comb _ (fun x : nat => (inl x : eval_cell V Ty Sym Fk2 Att2 (eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) (talg_gen Sk Att1) Obj)) _ _ fst).
    pose proof (onto_f2_in _ _ _ Hlk) as Hlk2.
    eapply Forall2_impl; [|exact Hlk2].
    intros [v sv] x (Hip & c & Hl & en & Hen & Hc1 & Hc2).
    cbn in Hen, Hl. subst sv. cbn.
    assert (Hs1 := Hsub v en Hip).
    rewrite Hs1. unfold g. rewrite Hl. unfold RID in Hc2. rewrite Hc2. reflexivity. }
  assert (Hh1 : ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
    (qb_from b) w1 r).
  { refine (proj2 (Hw1 e b b2 ps w1 w2 Eb Eb2 Eps Ew1 Ew2 Efrom Ewhere r Hfit) _).
    intros v e' b1 Hin Eb1. rewrite (Hsub v e' Hin).
    destruct (Hg v e' Hin) as (x & Hr1 & _).
    assert (Hens : In e' (sch_ens (q_dst Q1))).
    { rewrite <- Hsrc. exact (proj1 Hq2' e b2 Eb2 v e' Hin). }
    destruct (Hro1 e' Hens) as (b1' & Eb1' & Hiff).
    rewrite Eb1 in Eb1'. injection Eb1' as Eb1e. subst b1'.
    destruct (proj1 (Hiff (g v e')) Hr1) as (_ & [Hem | Hh]).
    - intros eq Hin'. rewrite (proj2 Hq1' e' b1 Eb1 Hem) in Hin'. destruct Hin'.
    - exact Hh. }
  assert (Hh2 : ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
    (qb_from b) w2 r).
  { refine (proj2 (Hw2 e b b2 ps w1 w2 Eb Eb2 Eps Ew1 Ew2 Efrom Ewhere r Hfit _) _).
    - intros v e' Hin. rewrite (Hsub v e' Hin).
      destruct (Hg v e' Hin) as (x & Hr1 & _). exact Hr1.
    - rewrite Hf. destruct Hcase2 as [Hem | Hh].
      + intros eq Hin'. rewrite (proj2 Hq2' e b2 Eb2 Hem) in Hin'. destruct Hin'.
      + exact Hh. }
  assert (Heqs : ecl_eqs_hold V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj V_eq_dec T
    (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.base_saturate_correct.col_theory (inst_collage I)) [])
    (qb_from b) (qb_where b) r).
  { intros eq Hin. rewrite Ewhere in Hin.
    apply in_app_or in Hin. destruct Hin as [H|H]; [apply Hh1; exact H|].
    apply in_app_or in H. destruct H as [H|H]; [apply Hh1; exact H | apply Hh2; exact H]. }
  destruct (Hro e He) as (b0 & Eb0 & Hiff0).
  rewrite Eb in Eb0. injection Eb0 as Eb0e. subst b0.
  exists r. split; [|exact Hf].
  exact (proj2 (Hiff0 r) (conj Hfit (or_intror Heqs))).
Qed.

Print Assumptions ecl_s_onto_proof.
