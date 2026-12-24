(* Step ecl_fkc_fits (see Proofs/eval_comp_law_path_iface.v).
   Plan. A row z = mk_eval_row e' (rev cells) over the composite FROM
   F = qb_from b' fits F (ecl_fits) when (a) every FROM entry of F is an
   entity sort, (b) the cells of z have the names of F in the same order,
   (c) the cell of each entity variable is a row number of its sat_en.
   The generic part (a)-(c) => ecl_fits is proved in this file first
   (ecl_fkc_fits_cells). The specific part gives (a)-(c) from KEYW and
   SUBS (rows of o1 at each Q2 FROM entity) through ecl_l_rows_o1. *)

From Stdlib Require Import List PeanoNat ZArith Permutation.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_typeside
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_term_type Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_instance_check
  Spec.eval_query_check Spec.eval_query_comp Spec.sd_natural.
From CqlCoq Require Proofs.eval_comp_law_path_iface Proofs.eval_comp_law_iface
  Proofs.eval_query_check Proofs.base_term_type Proofs.eval_query_comp_core
  Proofs.eval_comp_law_s_split.
Import CqlCoq.Proofs.eval_comp_law_path_iface.
Import CqlCoq.Proofs.eval_comp_law_iface.
Import CqlCoq.Proofs.eval_comp_law_s_split.
Set Warnings "-register-all".

(* The row number of the cell named w (0 if none or a term). *)
Definition ecl_fkc_fits_fv {V C : Type}
    (dec : forall x y : V, {x = y} + {x <> y})
    (cells : list (V * (nat + C))) (w : V) : nat :=
  match Spec.base_term_type.assoc_lookup dec w cells with
  | Some (inl n) => n
  | _ => 0
  end.

(* In a list with distinct keys, lookup of a member's key gives its value. *)
Lemma ecl_fkc_fits_lookup_in {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) :
  NoDup (map fst l) ->
  forall c, In c l -> Spec.base_term_type.assoc_lookup dec (fst c) l = Some (snd c).
Proof.
  induction l as [|[k x] l IH]; intros Hn c Hc; simpl in *.
  - contradiction.
  - inversion Hn as [|? ? Hk Hn']; subst.
    destruct Hc as [Hc|Hc].
    + subst c. simpl.
      destruct (dec k k) as [_|Hne]; [reflexivity | exfalso; apply Hne; reflexivity].
    + assert (Hne : fst c <> k).
      { intro Heq. apply Hk. rewrite <- Heq. apply (in_map fst l c Hc). }
      destruct (dec (fst c) k) as [Heq|_]; [contradiction|].
      exact (IH Hn' c Hc).
Qed.

Lemma ecl_fkc_fits_f2 {A B : Type} (P : A -> B -> Prop) (f : A -> B) (l : list A) :
  (forall p, In p l -> P p (f p)) -> Forall2 P l (map f l).
Proof.
  induction l as [|a l IH]; simpl; intro H; constructor;
    [apply H; left; reflexivity | apply IH; intros q Hq; apply H; right; exact Hq].
Qed.

(* A cell list whose values sit at the row numbers of ecl_fkc_fits_fv
   is the zip of its keys with those numbers. *)
Lemma ecl_fkc_fits_cells_eq {V C : Type}
    (dec : forall x y : V, {x = y} + {x <> y}) (L : list (V * (nat + C))) :
  forall cs : list (V * (nat + C)),
    (forall c, In c cs -> In c L) ->
    (forall c, In c cs -> snd c = inl (ecl_fkc_fits_fv dec L (fst c))) ->
    cs = combine (map fst cs)
           (map (fun x : nat => (inl x : nat + C))
              (map (ecl_fkc_fits_fv dec L) (map fst cs))).
Proof.
  induction cs as [|c cs IH]; intros Hin Hv; [reflexivity|].
  destruct c as [w s]; simpl in *.
  assert (Hs : s = inl (ecl_fkc_fits_fv dec L w)) by exact (Hv (w, s) (or_introl eq_refl)).
  rewrite Hs. simpl. f_equal.
  apply IH.
  - intros c' Hc'. apply Hin. right. exact Hc'.
  - intros c' Hc'. apply Hv. right. exact Hc'.
Qed.

(* The generic fits lemma. *)
Lemma ecl_fkc_fits_cells {V En1 Ty C : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (S : En1 -> list nat)
    (F : list (V * (En1 + Ty))) (cells : list (V * (nat + C))) :
  NoDup (map fst F) ->
  map fst cells = map fst F ->
  (forall p, In p F -> exists en, snd p = inl en) ->
  (forall w en, In (w, inl en) F ->
     exists n, Spec.base_term_type.assoc_lookup V_eq_dec w cells = Some (inl n)
               /\ In n (S en)) ->
  exists xs : list nat,
    Forall2 (fun (p : V * (En1 + Ty)) (x : nat) =>
               exists en, snd p = inl en /\ In x (S en)) F xs
    /\ cells = combine (map fst F)
                 (map (fun x : nat => (inl x : nat + C)) xs).
Proof.
  intros HND HK HAll HVal.
  assert (HNDc : NoDup (map fst cells)) by (rewrite HK; exact HND).
  assert (HV : forall c, In c cells ->
            snd c = inl (ecl_fkc_fits_fv V_eq_dec cells (fst c))).
  { intros c Hc.
    assert (Hf : In (fst c) (map fst F)) by (rewrite <- HK; apply (in_map fst cells c Hc)).
    apply in_map_iff in Hf. destruct Hf as ([w s] & Hw & Hp). simpl in Hw. subst w.
    destruct (HAll (fst c, s) Hp) as [en Hen]. simpl in Hen. subst s.
    destruct (HVal (fst c) en Hp) as (n & Hl & _).
    pose proof (ecl_fkc_fits_lookup_in V_eq_dec cells HNDc c Hc) as Hc'.
    rewrite Hl in Hc'. injection Hc' as Hc'.
    cbv [ecl_fkc_fits_fv]. rewrite Hl. simpl. symmetry. exact Hc'. }
  exists (map (fun p => ecl_fkc_fits_fv V_eq_dec cells (fst p)) F).
  split.
  - apply ecl_fkc_fits_f2.
    intros [w s] Hp.
    destruct (HAll (w, s) Hp) as [en Hen]. simpl in Hen. subst s.
    destruct (HVal w en Hp) as (n & Hl & Hn).
    exists en. split; [reflexivity|].
    cbv [ecl_fkc_fits_fv]. simpl. rewrite Hl. exact Hn.
  - replace (map (fun p => ecl_fkc_fits_fv V_eq_dec cells (fst p)) F)
      with (map (ecl_fkc_fits_fv V_eq_dec cells) (map fst F))
      by (rewrite map_map; reflexivity).
    rewrite <- HK.
    apply ecl_fkc_fits_cells_eq.
    + intros c Hc. exact Hc.
    + exact HV.
Qed.


(* Structure of the pairs ps of a composite block (copied from the fkc_o_fk
   step's helper, with the sort conclusion HK2 added). *)
Section FkcfiStruct.
  Variables V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls : Type.
  Variable y : V.
  Variable ent1_cmp : V * En1 -> V * En1 -> comparison.
  Variable ent2_cmp : V * En2 -> V * En2 -> comparison.
  Variable entT_cmp : V * Ty -> V * Ty -> comparison.
  Variable V_eq_dec   : forall x z : V,    {x = z} + {x <> z}.
  Variable Ty_eq_dec   : forall x z : Ty,   {x = z} + {x <> z}.
  Variable En2_eq_dec  : forall x z : En2,  {x = z} + {x <> z}.
  Variable En3_eq_dec  : forall x z : En3,  {x = z} + {x <> z}.
  Variable Q1 : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable Q2 : query V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj.

  Lemma fkcfi_struct (e : En3) (b2 : q_block V Ty En2 Sym Fk2 Att2 Obj)
      (ps : list ((V * V) * (En1 + Ty))) :
    (forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
       NoDup (map fst (qb_from b1)) /\ qb_sks_of (qb_from b1) = []) ->
    q_block_of En3_eq_dec Q2 e = Some b2 ->
    Spec.eval_query_comp.qc_block_pairs V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3
      Fk3 Att3 Obj Cls y ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec
      En2_eq_dec En3_eq_dec Q1 Q2 e = inl ps ->
    NoDup (map fst (qb_from b2)) -> qb_sks_of (qb_from b2) = [] ->
    NoDup (map fst ps) /\
    (forall v e' b1, In (v, inl e') (qb_from b2) ->
       q_block_of En2_eq_dec Q1 e' = Some b1 ->
       forall u s, In ((v, u), s) ps <-> In (u, s) (qb_from b1)) /\
    (forall v u s, In ((v, u), s) ps ->
       exists e' b1, In (v, inl e') (qb_from b2) /\ q_block_of En2_eq_dec Q1 e' = Some b1
                     /\ In (u, s) (qb_from b1)).
  Proof.
    intros HQ1 Hb2 Hbp HF2 Hsk2.
    destruct (ecs_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
                ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec
                Q1 Q2 e b2 ps Hb2 Hbp HF2 Hsk2)
      as [gbs [Hpsdef [Hgnd [Hgb Hgc]]]].
    set (F2 := qb_from b2) in *.
    assert (Hq1in : forall e' b1, q_block_of En2_eq_dec Q1 e' = Some b1 ->
              forall u s, In (u, s) (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp
                                       V_eq_dec b1) <-> In (u, s) (qb_from b1)).
    { intros e' b1 Hb1 u s. destruct (HQ1 e' b1 Hb1) as [Hn Hs].
      split; intro H.
      - exact (Permutation_in _ (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec b1 Hn Hs) H).
      - exact (Permutation_in _ (Permutation_sym
                 (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec b1 Hn Hs)) H). }
    assert (Hps : NoDup (map fst ps)).
    { rewrite Hpsdef. apply ecs_psA_nodup; [exact Hgnd|].
      intros pb Hp. destruct (Hgb pb Hp) as [Hq _].
      destruct (HQ1 _ _ Hq) as [Hn Hs].
      apply (Permutation_NoDup (l := map fst (qb_from (snd pb)))).
      - apply Permutation_map. apply Permutation_sym.
        exact (ecs_q1_vars_perm ent1_cmp entT_cmp V_eq_dec _ Hn Hs).
      - exact Hn. }
    assert (Hpin : forall v u s, In ((v, u), s) ps <->
              exists pb, In pb gbs /\ fst (fst pb) = v /\
                In (u, s) (Spec.eval_query_comp.qc_q1_vars ent1_cmp entT_cmp V_eq_dec (snd pb))).
    { intros v u s. rewrite Hpsdef. apply ecs_psA_in. }
    assert (HK2 : forall v0 u0 s0, In ((v0, u0), s0) ps ->
       exists e0 b0, In (v0, inl e0) (qb_from b2) /\ q_block_of En2_eq_dec Q1 e0 = Some b0
                     /\ In (u0, s0) (qb_from b0)).
    { intros v0 u0 s0 H0. apply Hpin in H0 as [pb [Hp [Hv0 Hi]]].
      destruct (Hgb pb Hp) as [Hq Hf].
      exists (snd (fst pb)), (snd pb). rewrite Hv0 in Hf.
      split; [exact Hf|]. split; [exact Hq|].
      exact (proj1 (Hq1in _ _ Hq u0 s0) Hi). }
    split; [exact Hps|]. refine (conj _ HK2).
    intros v e' b1 Hin Hb1 u s. split.
    - intro H. apply Hpin in H as [pb [Hp [Hv Hi]]].
      destruct (Hgb pb Hp) as [Hq Hf]. rewrite Hv in Hf.
      assert (Ee : snd (fst pb) = e').
      { pose proof (ecs_in_nodup_eq F2 v (inl (snd (fst pb))) (inl e') HF2 Hf Hin) as E.
        congruence. }
      rewrite Ee in Hq. pose proof Hb1 as Hb1c. rewrite Hq in Hb1c.
      assert (Eb : snd pb = b1) by congruence.
      rewrite Eb in Hi. exact (proj1 (Hq1in _ _ Hb1 u s) Hi).
    - intro H. apply Hpin.
      destruct (Hgc v e' Hin) as [b1' Hp].
      destruct (Hgb _ Hp) as [Hq _]. simpl in Hq.
      assert (Eb : b1' = b1) by congruence. subst b1'.
      exists ((v, e'), b1). split; [exact Hp|]. split; [reflexivity|].
      exact (proj2 (Hq1in _ _ Hb1 u s) H).
  Qed.
End FkcfiStruct.

Lemma ecl_fkc_fits_assoc_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (x : X) (l : list (K * X)) :
  Spec.base_term_type.assoc_lookup dec k l = Some x -> In (k, x) l.
Proof.
  induction l as [|[k' v] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [E|E]; intro H.
  - injection H as <-. left. rewrite E. reflexivity.
  - right. exact (IH H).
Qed.

Theorem ecl_fkc_fits_proof : ecl_fkc_fits.
Proof.
  unfold ecl_fkc_fits.
  intros Lo1 Sp.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 HC.
  intros e' b' b2' ps' z cells Hb' Hb2' Hps' Hfrom' Hz Hcf KEYW SUBS.
  unfold ecl_pth_ctx in HC.
  destruct HC as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16).
  pose proof (Lo1 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2 o12 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16) as Ho1.
  pose proof H4 as (_ & _ & _ & _ & Hchk2 & Hsks2 & Hnd2).
  destruct (Proofs.eval_query_check.eqc_accepted_built_proof V Ty En2 Sym Fk2 Att2 En3 Fk3 Att3 Obj Cls java_tys java_tys obj_test V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec d_of2 qfuel fk_dv2 false Q2 (or_introl Hchk2)) as (_ & Hsorted & _).
  assert (Hens : forall v e'', In (v, inl e'') (qb_from b2') -> In e'' (sch_ens (q_dst Q1))).
  { intros v e'' Hin.
    destruct (Hsorted e' b2' Hb2') as (Hg & _ & _).
    rewrite <- H1. exact (Hg v e'' (Proofs.eval_comp_law_s_maps.ecl_maps_gens_in _ v e'' Hin)). }
  destruct H3 as (_ & _ & _ & _ & _ & Hs1 & Hn1).
  assert (HQ1 : forall e'' b1, q_block_of En2_eq_dec Q1 e'' = Some b1 ->
            NoDup (map fst (qb_from b1)) /\ qb_sks_of (qb_from b1) = [])
    by (intros e'' b1 H; split; [exact (Hn1 e'' b1 H) | exact (Hs1 e'' b1 H)]).
  destruct (fkcfi_struct V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Obj Cls y
              ent1_cmp ent2_cmp entT_cmp V_eq_dec Ty_eq_dec En2_eq_dec En3_eq_dec
              Q1 Q2 e' b2' ps' HQ1 Hb2' Hps' (Hnd2 e' b2' Hb2') (Hsks2 e' b2' Hb2'))
    as (Hps & HK & HK2).
  pose proof (ecs_names_nodup V Ty En1 nm ps' H2) as Hnd.
  rewrite <- Hfrom' in Hnd.
  assert (HP : forall w s, In (w, s) (qb_from b') ->
    exists v u e'' b1, In ((v, u), s) ps'
      /\ Spec.eval_query_comp.qc_iso_fwd V V_eq_dec (Spec.eval_query_comp.qc_iso_of V Ty En1 nm ps') v u = Some w
      /\ In (v, inl e'') (qb_from b2') /\ q_block_of En2_eq_dec Q1 e'' = Some b1
      /\ In (u, s) (qb_from b1)).
  { intros w s Hi. rewrite Hfrom' in Hi.
    destruct (ecs_pos_bwd V Ty En1 nm V_eq_dec ps' Hps w s Hi) as (v & u & Hp & Hf).
    destruct (HK2 v u s Hp) as (e'' & b1 & Hv & Hb1 & Hu).
    exists v, u, e'', b1. repeat split; assumption. }
  assert (HAll : forall p, In p (qb_from b') -> exists en, snd p = inl en).
  { intros [w s] Hi. destruct (HP w s Hi) as (v & u & e'' & b1 & _ & _ & _ & Hb1 & Hu).
    destruct (HQ1 e'' b1 Hb1) as [_ Hsk].
    exact (ecs_all_inl _ Hsk (u, s) Hu). }
  assert (HNDc : NoDup (map fst cells)) by (rewrite Hcf; exact Hnd).
  assert (HVal : forall w en, In (w, inl en) (qb_from b') ->
    exists n, Spec.base_term_type.assoc_lookup V_eq_dec w cells = Some (inl n)
              /\ In n (sat_en En1_eq_dec T en)).
  { intros w en Hi. destruct (HP w (inl en) Hi) as (v & u & e'' & b1 & _ & Hfw & Hin & Hb1 & Hu).
    destruct (HQ1 e'' b1 Hb1) as [Hnb1 _].
    destruct (KEYW v e'' b1 u Hin Hb1 (in_map fst _ _ Hu)) as (w' & n & Hfw' & Hl).
    rewrite Hfw in Hfw'. injection Hfw' as <-.
    pose proof Hl as Hl0. rewrite Hz in Hl. cbn [er_cells] in Hl.
    pose proof (ecl_fkc_fits_assoc_in V_eq_dec _ _ _ Hl) as Hin2.
    apply in_rev in Hin2.
    pose proof (ecs_lookup_in V_eq_dec w (inl n) cells HNDc Hin2) as Hlc.
    exists n. split; [exact Hlc|].
    destruct (Ho1 e'' (Hens v e'' Hin)) as (b1' & Hb1' & Hiff1).
    rewrite Hb1 in Hb1'. injection Hb1' as <-.
    pose proof (SUBS v e'' Hin) as Hsub.
    destruct (proj1 (Hiff1 _) Hsub) as [Hfit1 _].
    destruct (proj1 (ecs_fits_char V Ty Sym En1 Fk1 Att1 En2 Gen Sk Obj V_eq_dec En1_eq_dec T
                (qb_from b1) e'' _ Hnb1) Hfit1) as [HA _].
    destruct (HA (u, inl en) Hu) as (en' & Hs & Hx). cbn [fst snd] in Hs, Hx.
    injection Hs as <-.
    rewrite (ecs_sub_ca V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En2_eq_dec Q1 nm ps' z v e'' b1 u Hb1 Hnb1 (in_map fst _ _ Hu)), Hfw in Hx.
    assert (Hcell : ecl_cell_at V_eq_dec (er_cells z) w = n)
      by (exact (f_equal (fun o => match o with Some (inl x) => x | _ => 0 end) Hl0)).
    rewrite Hcell in Hx. exact Hx. }
  destruct (ecl_fkc_fits_cells V_eq_dec (sat_en En1_eq_dec T) (qb_from b') cells
              Hnd Hcf HAll HVal) as (xs & HF & Hcells).
  exists xs. split; [exact HF|].
  rewrite Hz. f_equal. f_equal. exact Hcells.
Qed.

Print Assumptions ecl_fkc_fits_proof.
