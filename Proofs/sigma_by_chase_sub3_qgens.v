(* sbc3_qgens (piece sigma-by-chase).
   Each generator of the pushout J' reads back through sbc3_igb' to a
   term of P of the right entity, linked to its theta' image in J'.
   Split by the node of the generator:
   - chn_C (sq_qgens_C, proved): (C, inj_g g) with g a generator of J;
     igb' = igb g by injectivity, theta' = up o theta (sq_gsub_ren with
     sbc3_compose_img), and sbc3_rename_lit carries the old clause 5.
   - chn_A / chn_B: taken as a premise by sq_main_of_AB; split in
     Proofs/sigma_by_chase_iface5.v. *)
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

(* ---------------- generic lemmas ---------------- *)

(* Local copies of the first_keys / round facts (kept here so this file
   does not depend on another proof file). *)
Lemma sq_fk_in {K X : Type} (dec : EqDec K) (l : list (K * X)) p :
  In p (first_keys dec l) -> In p l.
Proof.
  induction l as [|[k v] l IH]; cbn; intro H.
  - exact H.
  - destruct H as [H|H]; [left; exact H|right].
    apply filter_In in H as [H _]. exact (IH H).
Qed.

Lemma sq_nodup_ka {K X : Type} (m : list (K * X)) :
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

Lemma sq_fk_ka {K X : Type} (dec : EqDec K) (l : list (K * X)) :
  keys_agree (first_keys dec l).
Proof.
  apply sq_nodup_ka. exact (Proofs.rel_colimit.first_keys_nodup K X dec l).
Qed.

Ltac sq_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Lemma sq_round_out {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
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
  intros H. unfold ch_round in H. cbv zeta in H. sq_dm H.
  injection H as <- _.
  do 5 eexists. split; [eassumption | reflexivity].
Qed.

Lemma sq_nodes_C {A : Type} (a b c : A) :
  In (chn_C, c) (first_keys ch_node_eq_dec [(chn_A, a); (chn_B, b); (chn_C, c)]).
Proof.
  apply (@Proofs.rel_colimit.first_keys_in ch_node A ch_node_eq_dec).
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
Qed.

Definition sq_gsub_go {V Ty Sym Fk Att Gen Sk G S Obj : Type}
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

Lemma sq_gsub_sym {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G S Obj)) f args :
  sbc2_gsub gi si (t_sym f args) = option_map (t_sym f) (sq_gsub_go gi si args).
Proof. reflexivity. Qed.

(* Substituting, then renaming, is substituting renamed images. *)
Lemma sq_gsub_ren {V Ty Sym Fk Att Gen Sk G1 S1 G2 S2 Obj : Type}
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
    change (option_map (t_sym f) (sq_gsub_go gi si args) = Some q) in H.
    change (option_map (t_sym f) (sq_gsub_go gi' si' args) = Some (ch_rename R Rs q)).
    destruct (sq_gsub_go gi si args) as [qs|] eqn:E; cbn in H; [|discriminate H].
    injection H as <-.
    assert (Hgo : sq_gsub_go gi' si' args = Some (map (ch_rename R Rs) qs)).
    { revert qs E. induction HF as [|a l Ha HF IH]; intros qs E; cbn in E |- *.
      - injection E as <-. reflexivity.
      - destruct (sbc2_gsub gi si a) as [a'|] eqn:Ea; [|discriminate E].
        destruct (sq_gsub_go gi si l) as [r|] eqn:El; [|discriminate E].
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

Lemma sq_lookup_inj {G X E R : Type} (dec : EqDec X) (inj : G -> X)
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

Lemma sq_lookup_in {K X : Type} (dec : EqDec K) k (l : list (K * X)) v :
  sbc_lookup dec k l = Some v -> In k (map fst l).
Proof.
  induction l as [|[a b] l IH]; cbn; intro H; [discriminate H|].
  destruct (dec k a) as [->|NE]; [left; reflexivity|right; exact (IH H)].
Qed.

Lemma sq_place_fst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) :
  map fst (inst_gens (sbc_place (En2 := En2) C I)) = map fst (inst_gens I).
Proof.
  unfold sbc_place. cbn [inst_gens]. rewrite map_map. apply map_ext.
  intros [a b]. reflexivity.
Qed.

Definition sq_qgens_on (Pn : ch_node -> Prop) : Prop :=
  sbc3_parts_shape ->
  sbc3_compose_img ->
  sbc3_c_node ->
  sbc3_rename_lit ->
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel rfuel n fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj)
         (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
         ts J' u t',
    sbc3_ctx java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel
      rfuel fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t' ->
    forall g' (ep : En1 + En2), Pn (fst g') -> In (g', ep) (inst_gens (chi_pres J')) ->
      exists p e2, (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) g' = Some p /\ sbc2_en_back En1_eq_dec M ep = Some e2 /\
        Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) e2 p /\
        exists p', sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t' p = Some p' /\
          sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
        (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) (chi_pres J')
            (match ep with
             | inl e => t_fk (sbcf_link e) (t_gen g')
             | inr _ => t_gen g'
             end) p'.

(* ---------------- the C node ---------------- *)

Ltac sq_intros :=
  intros Hps Hcomp Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx g' ep HPn Hin.

Lemma sq_qgens_C : sq_qgens_on (fun nn => nn = chn_C).
Proof.
  unfold sq_qgens_on. sq_intros.
  destruct g' as [nn c]. cbn [fst] in HPn. subst nn.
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
  (* the generator is (C, inj_g g) for a generator g of J *)
  destruct (sq_round_out _ _ _ _ _ _ _ _ _ _ _
              inj_g inj_s _ _ _ _ _ _ _ _ _ Hr)
    as (A & B & j & k & op & Hop & HJ').
  apply Proofs.rel_colimit.colimit_ok_iff_proof in Hop as (Hp & _ & _).
  assert (HschJ' : inst_sch (chi_pres J') = C).
  { rewrite HJ'. exact (Proofs.rel_colimit.colim_pres_sch_proof _ _ _ _ _ _ _ _ _ _ _
                          _ _ _ _ _ _ _ Hp). }
  pose proof Hin as Hin'.
  rewrite HJ' in Hin'.
  apply (proj1 (Proofs.rel_colimit.colim_pres_gens_iff_proof _ _ _ _ _ _ _ _ _ _ _
                  _ _ _ _ _ _ _ _ _ _ Hp)) in Hin' as (I0 & HI0 & Hg0).
  set (Ic := ch_rename_pres inj_g inj_s (chi_pres J)) in *.
  assert (HC : In (chn_C, Ic) (first_keys ch_node_eq_dec
            (dg_insts (ch_pushout_diagram A B Ic j k)))).
  { cbn [ch_pushout_diagram dg_insts]. apply sq_nodes_C. }
  pose proof (sq_fk_ka ch_node_eq_dec _ chn_C
                I0 Ic HI0 HC) as ->.
  apply sq_fk_in in Hg0.
  unfold Ic, ch_rename_pres in Hg0. cbn [inst_gens] in Hg0.
  apply in_map_iff in Hg0 as ([g e0] & Eg & Hg). cbn in Eg.
  injection Eg as <- <-. rename e0 into ep.
  (* igb' reads back igb g *)
  assert (Higb : sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb
                   isb inj_g inj_s J
                   (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec
                      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
                      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
                      Obj_eq_dec inj_g inj_s J ts) (chn_C, inj_g g) = igb g).
  { unfold sbc3_igb', sbc3_igbC. cbn [fst snd].
    exact (sq_lookup_inj _ inj_g _ igb g ep Hig Hg). }
  rewrite Higb.
  destruct (Sh5 g ep Hg) as (p & e2 & Hp1 & He2 & Hpe & p0 & Hth & HLQ).
  exists p, e2. refine (conj Hp1 (conj He2 (conj Hpe _))).
  exists (sbc3_up inj_g inj_s p0). split.
  - (* theta' = up o theta *)
    destruct HCI as (_ & HCg & HCs & _).
    refine (sq_gsub_ren (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
              _ _ _ _ _ _ _ p0 Hth).
    + intros g0 w H. unfold sbc2_ch_gimg in H |- *.
      destruct (sbc_lookup Gen_eq_dec g0 (inst_gens I)) as [e1|] eqn:El; [|discriminate H].
      destruct (tf_gen_img Gen_eq_dec t g0) as [u0|] eqn:Et; [|discriminate H].
      injection H as <-.
      assert (Hin0 : In g0 (map fst (inst_gens (tf_src t)))).
      { rewrite Sh8g, sq_place_fst. exact (sq_lookup_in _ _ _ _ El). }
      rewrite (HCg g0 Hin0), Et. reflexivity.
    + intros s0 w H. unfold sbc2_ch_simg, sbc_ch_sn in H |- *.
      destruct (tf_sk_img Sk_eq_dec t s0) as [w0|] eqn:Et; [|discriminate H].
      assert (Hin1 : In s0 (map fst (inst_sks (tf_src t)))).
      { rewrite Sh8s. exact (Sh9 s0 _ Et). }
      rewrite (HCs s0 Hin1), Et.
      destruct w0; cbn in H; try discriminate H.
      injection H as <-. reflexivity.
  - (* the old link clause, renamed into the C node *)
    assert (Hs12 : inst_sch (chi_pres J') = inst_sch (chi_pres J)) by congruence.
    destruct (Hrl V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S
                (ch_g Gen V) (ch_s Sk V) Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
                (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
                (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
                Obj_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec)
                (fun g0 => (chn_C, inj_g g0)) (fun s0 => (chn_C, inj_s s0))
                (chi_pres J) (chi_pres J') Hs12 Cg Cs Ce Ug Us) as [_ HL].
    pose proof (HL _ _ HLQ) as HL'.
    destruct ep as [e|e]; exact HL'.
Qed.
Print Assumptions sq_qgens_C.

(* ---------------- the statement, from the A/B half ---------------- *)

(* The A/B half (sq_qgens_on (fun nn => nn <> chn_C)) is split into pieces
   in Proofs/sigma_by_chase_iface5.v and assembled in
   Proofs/sigma_by_chase_assembly5.v (sbc5_qgens_AB). *)
Definition sq_qgens_AB : Prop := sq_qgens_on (fun nn => nn <> chn_C).

Theorem sq_main_of_AB : sq_qgens_AB -> Proofs.sigma_by_chase_iface3.sbc3_qgens.
Proof.
  intros HAB.
  unfold Proofs.sigma_by_chase_iface3.sbc3_qgens.
  intros Hps Hcomp Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx g' ep Hin.
  destruct (ch_node_eq_dec (fst g') chn_C) as [E|E].
  - exact (sq_qgens_C Hps Hcomp Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
      Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po
      d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t'
      Hctx g' ep E Hin).
  - exact (HAB Hps Hcomp Hcn Hrl V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
      Sk G S Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o o_s d_in d_co d_po
      d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t inj_g inj_s ts J' u t'
      Hctx g' ep E Hin).
Qed.

Print Assumptions sq_main_of_AB.
