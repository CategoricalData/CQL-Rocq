(* sbc3_qsks (piece sigma-by-chase).
   Every labelled null of the pushout J' is (chn_C, inj_s s0) for a null
   s0 of J (the fronts and backs have none, by sbc3_parts_shape); isb'
   reads it back as isb s0, and the old clause 6 is transported by
   theta' = up o theta (sq_gsub_ren) and sbc3_rename_lit. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2 Proofs.sigma_by_chase_iface3.
From CqlCoq Require Spec.base_saturate_correct Spec.base_instance_check
  Spec.base_schema_check Spec.base_decide_sound Spec.sigma_pointwise
  Proofs.rel_colimit Proofs.base_term Proofs.base_instance_check.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma sqs_fk_in {K X : Type} (dec : EqDec K) (l : list (K * X)) p :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; cbn; intro H.
  - exact H.
  - destruct H as [H|H]; [left; exact H|right].
    apply filter_In in H as [H _]. exact (IH H).
Qed.


Lemma sqs_nodup_ka {K X : Type} (m : list (K * X)) :
  NoDup (map fst m) -> keys_agree m.
Proof.
  induction m as [|[k0 v0] m IH]; intro HN.
  - exact (@Proofs.base_instance_check.ic_ka_nil K X).
  - cbn [map fst] in HN. inversion HN as [|? ? Hk0 HN']; subst.
    intros k v1 v2 H1 H2.
    destruct H1 as [H1|H1], H2 as [H2|H2].
    + congruence.
    + exfalso. injection H1 as E1 _. subst k0.
      apply Hk0. exact (in_map fst _ _ H2).
    + exfalso. injection H2 as E2 _. subst k0.
      apply Hk0. exact (in_map fst _ _ H1).
    + exact (IH HN' k v1 v2 H1 H2).
Qed.


Lemma sqs_fk_ka {K X : Type} (dec : EqDec K) (l : list (K * X)) :
  keys_agree (first_keys dec l).
Proof.
  apply sqs_nodup_ka. exact (Proofs.rel_colimit.first_keys_nodup K X dec l).
Qed.


Lemma sqs_nodes_C {A : Type} (a b c : A) :
  In (chn_C, c) (first_keys ch_node_eq_dec [(chn_A, a); (chn_B, b); (chn_C, c)]).
Proof.
  apply (@Proofs.rel_colimit.first_keys_in ch_node A ch_node_eq_dec).
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
Qed.


Definition sqs_gsub_go {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G S Obj))
    : list (term V Ty Sym Fk Att Gen Sk Obj) ->
      option (list (term V Ty Sym Fk Att G S Obj)) :=
  fix go (l : list (term V Ty Sym Fk Att Gen Sk Obj))
      : option (list (term V Ty Sym Fk Att G S Obj)) :=
    match l with
    | [] => Some []
    | a :: l' =>
        match sbc2_gsub gi si a, go l' with
        | Some a', Some r => Some (a' :: r)
        | _, _ => None
        end
    end.

Lemma sqs_gsub_sym {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G S Obj)) f args :
  sbc2_gsub gi si (t_sym f args) = option_map (t_sym f) (sqs_gsub_go gi si args).
Proof. reflexivity. Qed.

(* Substituting, then renaming, is substituting renamed images. *)
Lemma sqs_gsub_ren {V Ty Sym Fk Att Gen Sk G1 S1 G2 S2 Obj : Type}
    (R : G1 -> G2) (Rs : S1 -> S2)
    (gi : Gen -> option (term V Ty Sym Fk Att G1 S1 Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G1 S1 Obj))
    (gi' : Gen -> option (term V Ty Sym Fk Att G2 S2 Obj))
    (si' : Sk -> option (term V Ty Sym Fk Att G2 S2 Obj)) :
  (forall g w, gi g = Some w -> gi' g = Some (ch_rename R Rs w)) ->
  (forall s w, si s = Some w -> si' s = Some (ch_rename R Rs w)) ->
  forall t q, sbc2_gsub gi si t = Some q ->
    sbc2_gsub gi' si' t = Some (ch_rename R Rs q).
Proof.
  intros Hg Hs.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
            (fun t => forall q, sbc2_gsub gi si t = Some q ->
               sbc2_gsub gi' si' t = Some (ch_rename R Rs q)) _ _ _ _ _ _ _).
  - intros y q H. cbn in H. injection H as <-. reflexivity.
  - intros f args HF q H.
    assert (H' : option_map (t_sym f) (sqs_gsub_go gi si args) = Some q) by exact H.
    clear H. rename H' into H.
    change (option_map (t_sym f) (sqs_gsub_go gi' si' args) = Some (ch_rename R Rs q)).
    destruct (sqs_gsub_go gi si args) as [qs|] eqn:E; cbn in H; [|discriminate H].
    injection H as <-.
    assert (Hgo : sqs_gsub_go gi' si' args = Some (map (ch_rename R Rs) qs)).
    { revert qs E. induction HF as [|a l Ha HF IH]; intros qs E; cbn in E |- *.
      - injection E as <-. reflexivity.
      - destruct (sbc2_gsub gi si a) as [a'|] eqn:Ea; [|discriminate E].
        destruct (sqs_gsub_go gi si l) as [r|] eqn:El; [|discriminate E].
        injection E as <-.
        rewrite (Ha _ eq_refl). rewrite (IH _ eq_refl). reflexivity. }
    rewrite Hgo. reflexivity.
  - intros a arg IH q H. cbn [sbc2_gsub] in H |- *.
    destruct (sbc2_gsub gi si arg) as [q0|] eqn:E; cbn in H; [|discriminate H].
    injection H as <-. rewrite (IH _ eq_refl). reflexivity.
  - intros a arg IH q H. cbn [sbc2_gsub] in H |- *.
    destruct (sbc2_gsub gi si arg) as [q0|] eqn:E; cbn in H; [|discriminate H].
    injection H as <-. rewrite (IH _ eq_refl). reflexivity.
  - intros g q H. exact (Hg g q H).
  - intros s q H. exact (Hs s q H).
  - intros o ty q H. cbn in H. injection H as <-. reflexivity.
Qed.

Lemma sqs_lookup_inj {G X E R : Type} (dec : EqDec X) (inj : G -> X)
    (gs : list (G * E)) (f : G -> option R) g e :
  (forall a b, inj a = inj b -> a = b) -> In (g, e) gs ->
  sbc3_lookup dec inj gs f (inj g) = f g.
Proof.
  intros Hinj Hin. unfold sbc3_lookup.
  induction gs as [|[a b] gs IH]; [destruct Hin|].
  cbn. destruct (dec (inj a) (inj g)) as [Eq|NE].
  - rewrite (Hinj _ _ Eq). reflexivity.
  - destruct Hin as [Eq|Hin].
    + injection Eq as -> ->. exfalso. exact (NE eq_refl).
    + exact (IH Hin).
Qed.

Lemma sqs_lookup_in {K X : Type} (dec : EqDec K) k (l : list (K * X)) v :
  sbc_lookup dec k l = Some v -> In k (map fst l).
Proof.
  induction l as [|[a b] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k a) as [->|NE]; [left; reflexivity|right; exact (IH H)].
Qed.

Lemma sqs_place_fst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) :
  map fst (inst_gens (sbc_place (En2 := En2) C I)) = map fst (inst_gens I).
Proof.
  unfold sbc_place. cbn [inst_gens]. rewrite map_map. apply map_ext.
  intros [a b]. reflexivity.
Qed.


(* A colimit whose nodes have no labelled nulls has none. *)
Lemma sqs_cop_sks_empty {V Ty En Sym Fk Att Gen Sk Obj N E : Type}
    (N_eq_dec : EqDec N) (E_eq_dec : EqDec E) (Gen_eq_dec : EqDec Gen)
    (Sk_eq_dec : EqDec Sk)
    (S : schema V Ty En Sym Fk Att Obj)
    (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
    (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj) :
  colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
  (forall n I, In (n, I) (dg_insts D) -> inst_sks I = []) ->
  inst_sks P = [].
Proof.
  intros Hp Hn.
  destruct (inst_sks P) as [|[[n s] ty] r] eqn:Es; [reflexivity|exfalso].
  assert (Hin : In ((n, s), ty) (inst_sks P)) by (rewrite Es; left; reflexivity).
  apply (proj1 (Proofs.rel_colimit.colim_pres_sks_iff_proof _ _ _ _ _ _ _ _ _ _ _
          _ _ _ _ _ _ _ _ _ _ Hp)) in Hin as (I0 & HI0 & Hs).
  apply sqs_fk_in in HI0.
  pose proof (Hn _ _ HI0) as E0.
  apply sqs_fk_in in Hs.
  rewrite E0 in Hs. exact Hs.
Qed.

Lemma ch_rename_pres_sks_empty {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type}
    (fg : G1 -> G2) (fs : S1 -> S2)
    (P : inst_pres V Ty En Sym Fk Att G1 S1 Obj) :
  inst_sks P = [] -> inst_sks (ch_rename_pres fg fs P) = [].
Proof. intros H. cbn [ch_rename_pres inst_sks]. rewrite H. reflexivity. Qed.

Ltac sqs_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Lemma sqs_round_out {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u :
  ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
    d_po fuel C I ts = inl (J', u) ->
  exists A B j k op,
    colimit ch_node_eq_dec ch_edge_eq_dec
      (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (ch_sk_eq_dec Sk_eq_dec V_eq_dec)
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec o d_po fuel (cs_schema C)
      (ch_pushout_diagram A B (ch_rename_pres inj_g inj_s (chi_pres I)) j k)
      = cl_ok op /\
    chi_pres J' = cl_out_pres op.
Proof.
  intros H. unfold ch_round in H. cbv zeta in H. sqs_dm H.
  injection H as <- _.
  do 5 eexists. split; [eassumption | reflexivity].
Qed.

Lemma sqs_round_sks {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u ps :
  ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
    d_po fuel C I ts = inl (J', u) ->
  ch_all_parts V_eq_dec inj_g inj_s (chi_tables I) 0
    (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
  (forall p, In p ps -> inst_sks (chp_front p) = [] /\ inst_sks (chp_back p) = []) ->
  forall s' ty, In (s', ty) (inst_sks (chi_pres J')) ->
    exists c, s' = (chn_C, c) /\
      In (c, ty) (inst_sks (ch_rename_pres inj_g inj_s (chi_pres I))).
Proof.
  intros H Hps Hsk s' ty Hin.
  unfold ch_round in H. cbv zeta in H. rewrite Hps in H. cbv iota in H.
  sqs_dm H. injection H as <- _.
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E as (Ha & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E0 as (Hb & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E1 as (Hp & _ & _).
  assert (HA : inst_sks (cl_out_pres o0) = []).
  { refine (sqs_cop_sks_empty _ _ _ _ _ _ _ Ha _).
    cbn [ch_coproduct dg_insts]. intros n I0 HI0.
    apply in_map_iff in HI0 as (p & E2 & Hpp).
    injection E2 as _ <-. exact (proj1 (Hsk p Hpp)). }
  assert (HB : inst_sks (cl_out_pres o1) = []).
  { refine (sqs_cop_sks_empty _ _ _ _ _ _ _ Hb _).
    cbn [ch_coproduct dg_insts]. intros n I0 HI0.
    apply in_map_iff in HI0 as (p & E2 & Hpp).
    injection E2 as _ <-. exact (proj2 (Hsk p Hpp)). }
  cbn [chi_pres] in Hin.
  destruct s' as [nn c].
  apply (proj1 (Proofs.rel_colimit.colim_pres_sks_iff_proof _ _ _ _ _ _ _ _ _ _ _
           _ _ _ _ _ _ _ _ _ _ Hp)) in Hin as (I0 & HI0 & Hs).
  apply sqs_fk_in in HI0. apply sqs_fk_in in Hs.
  cbn [ch_pushout_diagram dg_insts] in HI0.
  destruct HI0 as [E2|[E2|[E2|[]]]]; injection E2 as <- <-.
  - rewrite (ch_rename_pres_sks_empty _ _ _ HA) in Hs. destruct Hs.
  - rewrite (ch_rename_pres_sks_empty _ _ _ HB) in Hs. destruct Hs.
  - exists c. split; [reflexivity | exact Hs].
Qed.

Theorem sbc3_qsks_proof : Proofs.sigma_by_chase_iface3.sbc3_qsks.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_qsks.
  intros Hps Hcomp Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx s' ty Hin.
  pose proof (Hps V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as (ps & Hap & _ & Hshape).
  pose proof (Hcomp V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as HCI.
  pose proof (Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx) as (Cg & Cs & Ce & Ug & Us).
  destruct Hctx as (Hig & His & Hst & Htr & Hr & Hc).
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & Hdec & Hdecl).
  unfold sbc2_shape in Hsh0. cbv zeta in Hsh0.
  destruct Hsh0 as (Sh1 & Sh2 & Sh3 & Sh4 & Sh5 & Sh6 & Sh7 & [Sh8g Sh8s] & Sh9).
  assert (Hsk : forall p, In p ps ->
            inst_sks (chp_front p) = [] /\ inst_sks (chp_back p) = []).
  { intros p Hp. destruct (Hshape p Hp) as (s0 & r & e0 & _ & _ & _ & _ & _ & _ & _ & _ & Hf & _ & _ & Hbk & _).
    rewrite Hf, Hbk. cbn [inst_sks]. split; reflexivity. }
  destruct (sqs_round_sks _ _ _ _ _ _ _ _ _ _ _ inj_g inj_s _ _ _ _ _ _ _ _ _ _ Hr Hap Hsk
              s' ty Hin) as (c & -> & Hc0).
  cbn [ch_rename_pres inst_sks] in Hc0.
  apply in_map_iff in Hc0 as ([s0 ty0] & Eg & Hs0). cbn in Eg.
  injection Eg as E1 E2. subst c. rewrite E2 in Hs0.
  destruct (Sh6 s0 ty Hs0) as (p & Hisb & Hsort & p0 & Hth & HLQ).
  exists p. split.
  - unfold sbc3_isb'. cbn [fst snd]. unfold sbc3_isbC.
    rewrite (sqs_lookup_inj _ inj_s _ isb s0 ty His Hs0). exact Hisb.
  - split; [exact Hsort|].
    exists (sbc3_up inj_g inj_s p0). split.
    + destruct HCI as (_ & HCg & HCs & _).
      refine (sqs_gsub_ren (fun g0 => (chn_C, inj_g g0)) (fun s1 => (chn_C, inj_s s1))
                _ _ _ _ _ _ _ p0 Hth).
      * intros g0 w H. unfold sbc2_ch_gimg in H |- *.
        destruct (sbc_lookup Gen_eq_dec g0 (inst_gens I)) as [e1|] eqn:El; [|discriminate H].
        destruct (tf_gen_img Gen_eq_dec t g0) as [u0|] eqn:Et; [|discriminate H].
        injection H as <-.
        assert (Hin0 : In g0 (map fst (inst_gens (tf_src t)))).
        { rewrite Sh8g, sqs_place_fst. exact (sqs_lookup_in _ _ _ _ El). }
        rewrite (HCg g0 Hin0), Et. reflexivity.
      * intros s1 w H. unfold sbc2_ch_simg, sbc_ch_sn in H |- *.
        destruct (tf_sk_img Sk_eq_dec t s1) as [w0|] eqn:Et; [|discriminate H].
        assert (Hin1 : In s1 (map fst (inst_sks (tf_src t)))).
        { rewrite Sh8s. exact (Sh9 s1 _ Et). }
        rewrite (HCs s1 Hin1), Et.
        destruct w0; cbn in H; try discriminate H.
        injection H as <-. reflexivity.
    + assert (Hs12 : inst_sch (chi_pres J') = inst_sch (chi_pres J)).
      { destruct (sqs_round_out _ _ _ _ _ _ _ _ _ _ _
                    inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
          as (A & B & j & k & op & Hop & HJ').
        apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
        assert (HschJ' : inst_sch (chi_pres J') = C).
        { rewrite HJ'. exact (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                          _ _ _ _ _ _ _ Hp). }
        congruence. }
      destruct (Hrl V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
                  (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                  Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
                  (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
                  (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
                  Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
                  (fun g0 => (chn_C, inj_g g0)) (fun s1 => (chn_C, inj_s s1))
                  (chi_pres J) (chi_pres J') Hs12 Cg Cs Ce Ug Us) as [_ HL].
      exact (HL _ _ HLQ).
Qed.

Print Assumptions sbc3_qsks_proof.
