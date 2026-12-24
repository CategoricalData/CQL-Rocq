(* sbc5_eqs_cls (piece sigma-by-chase):
   every equation of the pushout J' is a renamed J equation, a frozen
   conclusion at (B, k x), or one of the two edge equations.  A generic
   lemma on ch_round (se_round_eqs) does the work; the piece instantiates
   it with sbc3_parts_shape. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Spec.rel_colimit.
From CqlCoq Require Proofs.base_term Proofs.rel_colimit
  Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface5
  Proofs.sigma_by_chase_sub3_qsks.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma se_tag_ren {V Ty Sym Fk Att G S Obj N : Type} (n : N)
    (w : term V Ty Sym Fk Att G S Obj) :
  tag_term n w
  = ch_rename (fun g => (n, g)) (fun s => (n, s)) w.
Proof.
  revert w.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G S Obj
            (fun w => tag_term n w = ch_rename (fun g => (n, g)) (fun s => (n, s)) w) _ _ _ _ _ _ _).
  - intros y. reflexivity.
  - intros f args HF. unfold tag_term, ch_rename in *. cbn [term_fold].
    f_equal; try (apply map_ext_in; intros a Ha;
      exact (proj1 (Forall_forall _ _) HF a Ha)).
  - intros a arg IH. unfold tag_term, ch_rename in *. cbn [term_fold]. f_equal; try exact IH.
  - intros a arg IH. unfold tag_term, ch_rename in *. cbn [term_fold]. f_equal; try exact IH.
  - intros g. reflexivity.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

Lemma se_ren_comp {V Ty Sym Fk Att G1 S1 G2 S2 G3 S3 Obj : Type}
    (f1 : G1 -> G2) (s1 : S1 -> S2) (f2 : G2 -> G3) (s2 : S2 -> S3)
    (w : term V Ty Sym Fk Att G1 S1 Obj) :
  ch_rename f2 s2 (ch_rename f1 s1 w)
  = ch_rename (fun g => f2 (f1 g)) (fun s => s2 (s1 s)) w.
Proof.
  revert w.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
            (fun w => ch_rename f2 s2 (ch_rename f1 s1 w)
                      = ch_rename (fun g => f2 (f1 g)) (fun s => s2 (s1 s)) w) _ _ _ _ _ _ _).
  - intros y. reflexivity.
  - intros f args HF. unfold ch_rename in *. cbn [term_fold].
    f_equal. rewrite map_map. apply map_ext_in. intros a Ha.
    exact (proj1 (Forall_forall _ _) HF a Ha).
  - intros a arg IH. unfold ch_rename in *. cbn [term_fold]. f_equal; try exact IH.
  - intros a arg IH. unfold ch_rename in *. cbn [term_fold]. f_equal; try exact IH.
  - intros g. reflexivity.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

Lemma se_lookup {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (dec : EqDec (ch_gen Gen V)) (x : V)
    (ps : list (ch_parts V Ty En Sym Fk Att Gen Sk Obj))
    (f : ch_parts V Ty En Sym Fk Att Gen Sk Obj ->
         list (ch_gen Gen V * term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj)) :
  NoDup (map chp_pos ps) ->
  (forall q, In q ps -> exists r', f q = [(chg_new (chp_pos q) x, r')]) ->
  forall p v, In p ps -> f p = [(chg_new (chp_pos p) x, v)] ->
  assoc_lookup dec (chg_new (chp_pos p) x) (flat_map f ps) = Some v.
Proof.
  induction ps as [|q ps IH]; intros Hnd Hall p v Hin Hp; [destruct Hin|].
  cbn [flat_map map] in *.
  apply NoDup_cons_iff in Hnd as [Hq Hnd].
  destruct (Hall q (or_introl eq_refl)) as [r' Hr'].
  destruct Hin as [->|Hin].
  - rewrite Hp. cbn [app assoc_lookup].
    destruct (dec (chg_new (chp_pos p) x) (chg_new (chp_pos p) x)) as [_|NE];
      [reflexivity|exfalso; exact (NE eq_refl)].
  - rewrite Hr'. cbn [app assoc_lookup].
    destruct (dec (chg_new (chp_pos p) x) (chg_new (chp_pos q) x)) as [E|_].
    + exfalso. injection E as E. apply Hq. rewrite <- E.
      apply in_map. exact Hin.
    + apply IH; [exact Hnd | intros q' Hq'; apply Hall; right; exact Hq' | exact Hin | exact Hp].
Qed.

Ltac se_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Lemma se_round_eqs {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (En_eq_dec : EqDec En)
    (Sym_eq_dec : EqDec Sym) (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    o d_co d_po fuel (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj) ts J' u ps (x : V)
    (Pt : ch_parts V Ty En Sym Fk Att Gen Sk Obj -> term V Ty Sym Fk Att G S Obj -> Prop) :
  ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
    d_po fuel C I ts = inl (J', u) ->
  ch_all_parts V_eq_dec inj_g inj_s (chi_tables I) 0
    (dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                 Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec) ts) = inl ps ->
  NoDup (map chp_pos ps) ->
  (forall p, In p ps -> exists e r, Pt p r /\
     chp_xxx p = [(chg_new (chp_pos p) x, t_gen (chg_new (chp_pos p) x))] /\
     chp_aaa p = [(chg_new (chp_pos p) x, ch_rename inj_g inj_s r)] /\
     inst_gens (chp_front p) = [(x, e)] /\ inst_sks (chp_front p) = [] /\
     inst_eqs (chp_front p) = []) ->
  forall q, In q (inst_eqs (chi_pres J')) ->
    (exists q0, In q0 (inst_eqs (chi_pres I)) /\
       q = Build_inst_eq (Proofs.sigma_by_chase_iface3.sbc3_up inj_g inj_s (ieq_lhs q0))
                         (Proofs.sigma_by_chase_iface3.sbc3_up inj_g inj_s (ieq_rhs q0))) \/
    (exists p q0, In p ps /\ In q0 (inst_eqs (chp_back p)) /\
       q = Build_inst_eq (Proofs.sigma_by_chase_iface5.sbc5_atB (chp_pos p) (ieq_lhs q0))
                         (Proofs.sigma_by_chase_iface5.sbc5_atB (chp_pos p) (ieq_rhs q0))) \/
    (exists p, In p ps /\
       q = Build_inst_eq (t_gen (chn_A, chg_new (chp_pos p) x))
                         (t_gen (chn_B, chg_new (chp_pos p) x))) \/
    (exists p r, In p ps /\ Pt p r /\
       chp_aaa p = [(chg_new (chp_pos p) x, ch_rename inj_g inj_s r)] /\
       q = Build_inst_eq (t_gen (chn_A, chg_new (chp_pos p) x))
                         (Proofs.sigma_by_chase_iface3.sbc3_up inj_g inj_s r)).
Proof.
  intros Hr Hps Hnd Hsh q Hq.
  unfold ch_round in Hr. cbv zeta in Hr. rewrite Hps in Hr. cbv iota in Hr.
  se_dm Hr. injection Hr as <- _.
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E as (Ha & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E0 as (Hb & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E1 as (Hp & _ & _).
  cbn [chi_pres] in Hq.
  lazymatch type of Ha with colim_pres _ _ _ _ _ _ = inl ?P => set (OA := P) in * end.
  lazymatch type of Hb with colim_pres _ _ _ _ _ _ = inl ?P => set (OE := P) in * end.
  lazymatch type of Hp with colim_pres _ _ _ _ _ ?D = inl ?P => set (D0 := D) in *; set (OP := P) in * end.
  assert (HAsk : inst_sks OA = []).
  { refine (Proofs.sigma_by_chase_sub3_qsks.sqs_cop_sks_empty _ _ _ _ _ _ _ Ha _).
    cbn [ch_coproduct dg_insts]. intros n I0 HI0.
    apply in_map_iff in HI0 as (p & E2 & Hpp).
    injection E2 as _ <-. destruct (Hsh p Hpp) as (e1 & r1 & _ & _ & _ & _ & H1 & _). exact H1. }
  (* generators of the A node *)
  assert (HAg : forall g en, In (g, en) (inst_gens OA) ->
            exists p, In p ps /\ g = (chp_pos p, x)).
  { intros [n0 g] en Hg.
    apply (proj1 (Proofs.rel_colimit.colim_pres_gens_iff_proof _ _ _ _ _ _ _ _ _ _ _
             _ _ _ _ _ _ _ _ _ _ Ha)) in Hg as (I1 & HI1 & Hg1).
    apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in HI1.
    cbn [ch_coproduct dg_insts] in HI1.
    apply in_map_iff in HI1 as (p & E3 & Hp0). injection E3 as <- <-.
    apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hg1.
    destruct (Hsh p Hp0) as (e1 & r1 & _ & _ & _ & H1 & _). rewrite H1 in Hg1.
    destruct Hg1 as [Hg1|[]]. injection Hg1 as <- _.
    exists p. split; [exact Hp0|reflexivity]. }
  destruct (proj1 (Proofs.rel_colimit.colim_pres_eqs_iff_proof _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ q Hp) Hq) as
    [(n & I0 & q0 & HI0 & Hq0 & ->) | [(e & a & b & h & g & en & u0 & Hin & Hk & Hg & Himg & ->)
                                      | (e & a & b & h & s0 & ty & u0 & Hin & Hk & Hs & Himg & ->)]].
  - apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in HI0.
    cbn [ch_pushout_diagram dg_insts] in HI0. subst D0.
    cbn [dg_insts] in HI0.
    destruct HI0 as [E2|[E2|[E2|[]]]]; injection E2 as <- <-.
    + exfalso. cbn [ch_rename_pres inst_eqs] in Hq0.
      apply in_map_iff in Hq0 as (q1 & _ & Hq1).
      apply (proj1 (Proofs.rel_colimit.colim_pres_eqs_iff_proof _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ q1 Ha)) in Hq1.
      destruct Hq1 as [(n' & I1 & q2 & HI1 & Hq2 & _) | [(e & a & b & h & g & en & u1 & Hin & _)
                                                     | (e & a & b & h & s0 & ty & u1 & Hin & _)]].
      * apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in HI1.
        cbn [ch_coproduct dg_insts] in HI1.
        apply in_map_iff in HI1 as (p & E3 & Hp0). injection E3 as <- <-.
        destruct (Hsh p Hp0) as (e1 & r1 & _ & _ & _ & _ & _ & H1). rewrite H1 in Hq2. destruct Hq2.
      * apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hin.
        cbn [ch_coproduct dg_edges] in Hin. destruct Hin.
      * apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hin.
        cbn [ch_coproduct dg_edges] in Hin. destruct Hin.
    + right; left.
      cbn [ch_rename_pres inst_eqs] in Hq0.
      apply in_map_iff in Hq0 as (q1 & <- & Hq1).
      apply (proj1 (Proofs.rel_colimit.colim_pres_eqs_iff_proof _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ q1 Hb)) in Hq1.
      destruct Hq1 as [(n' & I1 & q2 & HI1 & Hq2 & ->) | [(e & a & b & h & g & en & u1 & Hin & _)
                                                     | (e & a & b & h & s0 & ty & u1 & Hin & _)]].
      * apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in HI1.
        cbn [ch_coproduct dg_insts] in HI1.
        apply in_map_iff in HI1 as (p & E3 & Hp0). injection E3 as <- <-.
        exists p, q2. split; [exact Hp0|]. split; [exact Hq2|].
        unfold Proofs.sigma_by_chase_iface5.sbc5_atB, tag_eq. cbn [ieq_lhs ieq_rhs].
        f_equal; rewrite !se_tag_ren, !se_ren_comp; reflexivity.
      * apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hin.
        cbn [ch_coproduct dg_edges] in Hin. destruct Hin.
      * apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hin.
        cbn [ch_coproduct dg_edges] in Hin. destruct Hin.
    + left. cbn [ch_rename_pres inst_eqs] in Hq0.
      apply in_map_iff in Hq0 as (q1 & <- & Hq1).
      exists q1. split; [exact Hq1|].
      unfold Proofs.sigma_by_chase_iface3.sbc3_up, tag_eq. cbn [ieq_lhs ieq_rhs].
      f_equal; rewrite !se_tag_ren, !se_ren_comp; reflexivity.
  - right; right.
    apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hin.
    subst D0. cbn [ch_pushout_diagram dg_edges dg_trans] in Hin, Hk.
    destruct Hin as [E2|[E2|[]]]; injection E2 as <- <- <-.
    + (* edge che_A *)
      cbn in Hk.
      destruct (ch_edge_eq_dec che_A che_A) as [_|NE]; [|exfalso; exact (NE eq_refl)].
      injection Hk as <-.
      cbn [tf_src] in Hg.
      apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hg.
      cbn [ch_rename_pres inst_gens] in Hg.
      apply in_map_iff in Hg as ([g0 en0] & E3 & Hg0). cbn in E3.
      injection E3 as <- <-.
      destruct (HAg _ _ Hg0) as (p & Hp0 & ->).
      destruct (Hsh p Hp0) as (e1 & r1 & HP & Hxx & Haa & _).
      left. exists p. split; [exact Hp0|].
      unfold tf_gen_img in Himg. cbn [tf_gens] in Himg.
      rewrite (se_lookup _ x ps chp_xxx Hnd
                 (fun q Hq' => match Hsh q Hq' with ex_intro _ e2 (ex_intro _ r2 (conj _ (conj H2 _))) =>
                    ex_intro _ _ H2 end) p _ Hp0 Hxx) in Himg.
      injection Himg as <-. reflexivity.
    + (* edge che_B *)
      cbn in Hk.
      destruct (ch_edge_eq_dec che_B che_A) as [E4|_]; [discriminate E4|].
      destruct (ch_edge_eq_dec che_B che_B) as [_|NE]; [|exfalso; exact (NE eq_refl)].
      injection Hk as <-.
      cbn [tf_src] in Hg.
      apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hg.
      cbn [ch_rename_pres inst_gens] in Hg.
      apply in_map_iff in Hg as ([g0 en0] & E3 & Hg0). cbn in E3.
      injection E3 as <- <-.
      destruct (HAg _ _ Hg0) as (p & Hp0 & ->).
      destruct (Hsh p Hp0) as (e1 & r1 & HP & Hxx & Haa & _).
      right. exists p, r1. split; [exact Hp0|]. split; [exact HP|]. split; [exact Haa|].
      unfold tf_gen_img in Himg. cbn [tf_gens] in Himg.
      rewrite (se_lookup _ x ps chp_aaa Hnd
                 (fun q Hq' => match Hsh q Hq' with ex_intro _ e2 (ex_intro _ r2 (conj _ (conj _ (conj H2 _)))) =>
                    ex_intro _ _ H2 end) p _ Hp0 Haa) in Himg.
      injection Himg as <-.
      unfold Proofs.sigma_by_chase_iface3.sbc3_up.
      f_equal. rewrite se_tag_ren, se_ren_comp. reflexivity.
  - exfalso.
    apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hin.
    subst D0. cbn [ch_pushout_diagram dg_edges dg_trans] in Hin, Hk.
    destruct Hin as [E2|[E2|[]]]; injection E2 as <- <- <-;
    cbn in Hk;
    [ destruct (ch_edge_eq_dec che_A che_A) as [_|NE]; [|exact (NE eq_refl)]
    | destruct (ch_edge_eq_dec che_B che_A) as [E4|_]; [discriminate E4|];
      destruct (ch_edge_eq_dec che_B che_B) as [_|NE]; [|exact (NE eq_refl)] ];
    injection Hk as <-; cbn [tf_src] in Hs;
    apply Proofs.sigma_by_chase_sub3_qsks.sqs_fk_in in Hs;
    cbn [ch_rename_pres inst_sks] in Hs; rewrite HAsk in Hs; destruct Hs.
Qed.

Theorem sbc5_eqs_cls_proof : Proofs.sigma_by_chase_iface5.sbc5_eqs_cls.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_eqs_cls.
  intros Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps q Hq.
  destruct (Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (ps' & Hps' & Hpos & Hall).
  rewrite Hps in Hps'. injection Hps' as <-.
  destruct Hctx as (_ & _ & _ & _ & Hr & _).
  assert (Hnd : NoDup (map chp_pos ps)) by (rewrite Hpos; apply seq_NoDup).
  set (Pt := fun (p : ch_parts V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Gen Sk Obj)
                 (r : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) =>
               exists s e0, Proofs.sigma_by_chase_iface5.sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec
        Obj_eq_dec x M C eds0 J inj_g inj_s p s r e0).
  assert (Hpt : forall p, In p ps -> exists s r e0,
            Proofs.sigma_by_chase_iface5.sbc5_part V_eq_dec Ty_eq_dec Sym_eq_dec
        En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec G_eq_dec S_eq_dec
        Obj_eq_dec x M C eds0 J inj_g inj_s p s r e0).
  { intros p Hp. destruct (Hall p Hp) as (s & r & e0 & H). exists s, r, e0.
    unfold Proofs.sigma_by_chase_iface5.sbc5_part.
    exact H. }
  assert (Hsh : forall p, In p ps -> exists e r, Pt p r /\
     chp_xxx p = [(chg_new (chp_pos p) x, t_gen (chg_new (chp_pos p) x))] /\
     chp_aaa p = [(chg_new (chp_pos p) x, ch_rename inj_g inj_s r)] /\
     inst_gens (chp_front p) = [(x, e)] /\ inst_sks (chp_front p) = [] /\
     inst_eqs (chp_front p) = []).
  { intros p Hp. destruct (Hpt p Hp) as (s & r & e0 & Hpart).
    exists (inl s), r. split; [exists s, e0; exact Hpart|].
    unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart.
    destruct Hpart as (_ & _ & _ & _ & Hxx & Haa & _ & _ & Hf & _).
    rewrite Hf. cbn [inst_gens inst_sks inst_eqs].
    split; [exact Hxx|]. split; [exact Haa|]. repeat split. }
  destruct (se_round_eqs V_eq_dec Ty_eq_dec _ Sym_eq_dec _ _ Gen_eq_dec Sk_eq_dec Obj_eq_dec
              G_eq_dec S_eq_dec inj_g inj_s o d_co d_po fuel _ _ ts J' u ps x Pt
              Hr Hps Hnd Hsh q Hq)
    as [H1 | [H2 | [H3 | H4]]].
  - left. exact H1.
  - right; left.
    destruct H2 as (p & q0 & Hp & Hq0 & ->).
    destruct (Hpt p Hp) as (s & r & e0 & Hpart).
    pose proof Hpart as Hpart0.
    unfold Proofs.sigma_by_chase_iface5.sbc5_part in Hpart0.
    destruct Hpart0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hiff).
    destruct (proj1 (Hiff q0) Hq0) as (l & r' & Hl & ->).
    exists p, s, r, e0, l, r'. split; [exact Hp|]. split; [exact Hpart|]. split; [exact Hl|]. reflexivity.
  - right; right; left.
    destruct H3 as (p & Hp & ->).
    destruct (Hpt p Hp) as (s & r & e0 & Hpart).
    exists p, s, r, e0. split; [exact Hp|]. split; [exact Hpart|]. reflexivity.
  - right; right; right.
    destruct H4 as (p & r & Hp & (s & e0 & Hpart) & Haa & ->).
    exists p, s, r, e0. split; [exact Hp|]. split; [exact Hpart|]. reflexivity.
Qed.
Print Assumptions sbc5_eqs_cls_proof.
