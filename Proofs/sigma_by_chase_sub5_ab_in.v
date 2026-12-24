(* sbc5_ab_in (piece sigma-by-chase):
   each part puts its generators, its edge equations and its frozen
   conclusions into the round's pushout J'.  Route: the "<-" directions of
   colim_pres_gens_iff / colim_pres_eqs_iff on the pushout diagram and on
   the two coproducts; first_keys keeps the entries because the positions
   are distinct (map chp_pos ps = seq 0 _). *)
From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_saturate Spec.base_transform Spec.rel_sigma_eds
  Spec.rel_chase Spec.rel_colimit.
From CqlCoq Require Proofs.base_term Proofs.rel_colimit Proofs.sigma_by_chase_iface3
  Proofs.sigma_by_chase_iface5 Proofs.sigma_by_chase_sub3_qgens.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---------------- renaming fusion ---------------- *)

Lemma ab_ren_ren {V Ty Sym Fk Att G1 S1 G2 S2 G3 S3 Obj : Type}
    (f1 : G1 -> G2) (g1 : S1 -> S2) (f2 : G2 -> G3) (g2 : S2 -> S3)
    (t : term V Ty Sym Fk Att G1 S1 Obj) :
  ch_rename f2 g2 (ch_rename f1 g1 t)
  = ch_rename (fun g => f2 (f1 g)) (fun s => g2 (g1 s)) t.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
            (fun t => ch_rename f2 g2 (ch_rename f1 g1 t)
                      = ch_rename (fun g => f2 (f1 g)) (fun s => g2 (g1 s)) t)
            _ _ _ _ _ _ _ t).
  - intros y. reflexivity.
  - intros f args HF.
    change (t_sym f (map (ch_rename f2 g2) (map (ch_rename f1 g1) args))
            = t_sym f (map (ch_rename (fun g => f2 (f1 g)) (fun s => g2 (g1 s))) args)).
    rewrite map_map. f_equal. apply map_ext_in.
    intros a Ha. exact (proj1 (Forall_forall _ _) HF a Ha).
  - intros a arg IH.
    change (t_att a (ch_rename f2 g2 (ch_rename f1 g1 arg))
            = t_att a (ch_rename (fun g => f2 (f1 g)) (fun s => g2 (g1 s)) arg)).
    rewrite IH. reflexivity.
  - intros a arg IH.
    change (t_fk a (ch_rename f2 g2 (ch_rename f1 g1 arg))
            = t_fk a (ch_rename (fun g => f2 (f1 g)) (fun s => g2 (g1 s)) arg)).
    rewrite IH. reflexivity.
  - intros g. reflexivity.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

(* ---------------- first_keys ---------------- *)

Lemma ab_fk_unique {K X : Type} (dec : EqDec K) (l : list (K * X)) k v :
  In (k, v) l -> (forall v', In (k, v') l -> v' = v) ->
  In (k, v) (first_keys dec l).
Proof.
  induction l as [|[k0 v0] l IH]; intros Hin Hu; [destruct Hin|].
  cbn [first_keys].
  destruct (dec k k0) as [->|NE].
  - left. f_equal. exact (Hu v0 (or_introl eq_refl)).
  - right. apply filter_In. split.
    + apply IH.
      * destruct Hin as [E|Hin]; [injection E as E; congruence | exact Hin].
      * intros v' Hv'. apply Hu. right. exact Hv'.
    + cbn. destruct (dec k k0) as [E|_]; [exfalso; exact (NE E)|reflexivity].
Qed.

(* ---------------- assoc lookup in flat_map of singletons ---------------- *)

Lemma ab_lookup_flat {A K X : Type} (dec : EqDec K) (pos : A -> nat)
    (kf : nat -> K) (f : A -> list (K * X)) (ps : list A) :
  (forall a b, kf a = kf b -> a = b) ->
  NoDup (map pos ps) ->
  (forall q, In q ps -> exists w, f q = [(kf (pos q), w)]) ->
  forall p w, In p ps -> f p = [(kf (pos p), w)] ->
  assoc_lookup dec (kf (pos p)) (flat_map f ps) = Some w.
Proof.
  intros Hinj. induction ps as [|q ps IH]; intros Hnd Hall p w Hin Hp; [destruct Hin|].
  cbn [flat_map map] in *.
  apply NoDup_cons_iff in Hnd as [Hq Hnd].
  destruct (Hall q (or_introl eq_refl)) as [wq Hwq].
  destruct Hin as [->|Hin].
  - rewrite Hp. cbn [app assoc_lookup].
    destruct (dec (kf (pos p)) (kf (pos p))) as [_|NE];
      [reflexivity|exfalso; exact (NE eq_refl)].
  - rewrite Hwq. cbn [app assoc_lookup].
    destruct (dec (kf (pos p)) (kf (pos q))) as [E|_].
    + exfalso. apply Hinj in E. apply Hq. rewrite <- E.
      apply in_map. exact Hin.
    + apply IH; [exact Hnd | intros q' Hq'; apply Hall; right; exact Hq' | exact Hin | exact Hp].
Qed.

(* ---------------- the pushout diagram ---------------- *)

Section Push.
Context {V Ty En Sym Fk Att G S Obj : Type}.
Variables (Gd : EqDec G) (Sd : EqDec S)
  (Sch : schema V Ty En Sym Fk Att Obj)
  (A B C : inst_pres V Ty En Sym Fk Att G S Obj)
  (j k : transform V Ty En Sym Fk Att G S G S Obj)
  (P : inst_pres V Ty En Sym Fk Att (ch_node * G) (ch_node * S) Obj).
Hypothesis HP : colim_pres ch_node_eq_dec ch_edge_eq_dec Gd Sd Sch
                  (ch_pushout_diagram A B C j k) = inl P.

Hypothesis Hj : tf_src j = A.
Hypothesis Hk : tf_src k = A.

Lemma ab_po_nodes :
  In (chn_A, A) (first_keys ch_node_eq_dec [(chn_A, A); (chn_B, B); (chn_C, C)]) /\
  In (chn_B, B) (first_keys ch_node_eq_dec [(chn_A, A); (chn_B, B); (chn_C, C)]).
Proof.
  split; apply (@Proofs.rel_colimit.first_keys_in ch_node _ ch_node_eq_dec).
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
Qed.

Lemma ab_po_edges :
  In (che_A, (chn_A, chn_B)) (first_keys ch_edge_eq_dec
        [(che_A, (chn_A, chn_B)); (che_B, (chn_A, chn_C))]) /\
  In (che_B, (chn_A, chn_C)) (first_keys ch_edge_eq_dec
        [(che_A, (chn_A, chn_B)); (che_B, (chn_A, chn_C))]).
Proof.
  split; apply (@Proofs.rel_colimit.first_keys_in ch_edge _ ch_edge_eq_dec).
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - cbn. tauto.
Qed.

Lemma ab_po_gen_A g en :
  In (g, en) (first_keys Gd (inst_gens A)) -> In ((chn_A, g), en) (inst_gens P).
Proof.
  intro H. apply (proj2 (Proofs.rel_colimit.colim_pres_gens_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  exists A. split; [exact (proj1 ab_po_nodes) | exact H].
Qed.

Lemma ab_po_gen_B g en :
  In (g, en) (first_keys Gd (inst_gens B)) -> In ((chn_B, g), en) (inst_gens P).
Proof.
  intro H. apply (proj2 (Proofs.rel_colimit.colim_pres_gens_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  exists B. split; [exact (proj2 ab_po_nodes) | exact H].
Qed.

Lemma ab_po_eq_B q0 :
  In q0 (inst_eqs B) -> In (tag_eq chn_B q0) (inst_eqs P).
Proof.
  intro H. apply (proj2 (Proofs.rel_colimit.colim_pres_eqs_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  left. exists chn_B, B, q0. split; [exact (proj2 ab_po_nodes)|split; [exact H|reflexivity]].
Qed.

Lemma ab_po_edge_A g en u :
  In (g, en) (first_keys Gd (inst_gens A)) -> tf_gen_img Gd j g = Some u ->
  In (Build_inst_eq (t_gen (chn_A, g)) (tag_term chn_B u)) (inst_eqs P).
Proof.
  intros Hg Hu. apply (proj2 (Proofs.rel_colimit.colim_pres_eqs_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  right. left. exists che_A, chn_A, chn_B, j, g, en, u.
  refine (conj (proj1 ab_po_edges) (conj _ (conj _ (conj Hu eq_refl)))).
  2: { rewrite Hj. exact Hg. }
  cbn [ch_pushout_diagram dg_trans]. cbn.
  reflexivity.
Qed.

Lemma ab_po_edge_B g en u :
  In (g, en) (first_keys Gd (inst_gens A)) -> tf_gen_img Gd k g = Some u ->
  In (Build_inst_eq (t_gen (chn_A, g)) (tag_term chn_C u)) (inst_eqs P).
Proof.
  intros Hg Hu. apply (proj2 (Proofs.rel_colimit.colim_pres_eqs_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  right. left. exists che_B, chn_A, chn_C, k, g, en, u.
  refine (conj (proj2 ab_po_edges) (conj _ (conj _ (conj Hu eq_refl)))).
  2: { rewrite Hk. exact Hg. }
  cbn [ch_pushout_diagram dg_trans]. cbn.
  reflexivity.
Qed.

End Push.

(* ---------------- the coproducts ---------------- *)

Section Cop.
Context {V Ty En Sym Fk Att Obj Gen Sk : Type}.
Variables (Vd : EqDec V) (Sch : schema V Ty En Sym Fk Att Obj)
  (F : ch_parts V Ty En Sym Fk Att Gen Sk Obj -> inst_pres V Ty En Sym Fk Att V V Obj)
  (ps : list (ch_parts V Ty En Sym Fk Att Gen Sk Obj))
  (P : inst_pres V Ty En Sym Fk Att (nat * V) (nat * V) Obj).
Hypothesis HP : colim_pres Nat.eq_dec Spec.rel_sigma_eds.empty_set_eq_dec Vd Vd Sch
                  (ch_coproduct (map (fun p => (chp_pos p, F p)) ps)) = inl P.
Hypothesis Hnd : NoDup (map chp_pos ps).

Lemma ab_cop_node p :
  In p ps -> In (chp_pos p, F p)
    (first_keys Nat.eq_dec (dg_insts (ch_coproduct (map (fun p => (chp_pos p, F p)) ps)))).
Proof.
  intro Hp. cbn [ch_coproduct dg_insts].
  apply (@Proofs.rel_colimit.first_keys_in nat _ Nat.eq_dec).
  - rewrite map_map. cbn [fst]. exact Hnd.
  - apply in_map_iff. exists p. split; [reflexivity | exact Hp].
Qed.

Lemma ab_cop_gen_back p n y e' :
  In p ps -> In ((n, y), e') (inst_gens P) -> n = chp_pos p ->
  In (y, e') (first_keys Vd (inst_gens (F p))).
Proof.
  intros Hp Hg ->.
  apply (proj1 (Proofs.rel_colimit.colim_pres_gens_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)) in Hg as (I0 & HI0 & Hy).
  pose proof (Proofs.sigma_by_chase_sub3_qgens.sq_fk_ka Nat.eq_dec _ (chp_pos p)
                I0 (F p) HI0 (ab_cop_node p Hp)) as ->.
  exact Hy.
Qed.

Lemma ab_cop_gen_in p x e :
  In p ps -> inst_gens (F p) = [(x, e)] -> In ((chp_pos p, x), e) (inst_gens P).
Proof.
  intros Hp Hg.
  apply (proj2 (Proofs.rel_colimit.colim_pres_gens_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  exists (F p). split; [exact (ab_cop_node p Hp)|].
  rewrite Hg. cbn. left. reflexivity.
Qed.

Lemma ab_cop_eq_in p q2 :
  In p ps -> In q2 (inst_eqs (F p)) -> In (tag_eq (chp_pos p) q2) (inst_eqs P).
Proof.
  intros Hp Hq.
  apply (proj2 (Proofs.rel_colimit.colim_pres_eqs_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HP)).
  left. exists (chp_pos p), (F p), q2.
  split; [exact (ab_cop_node p Hp)|split; [exact Hq|reflexivity]].
Qed.

(* Renamed into the round's generator type: the generator of the
   single-generator block of part p is kept by first_keys. *)
Lemma ab_cop_gen_renamed (up : nat * V -> ch_gen Gen V) (us : nat * V -> ch_sk Sk V)
    (Hup : forall n v, up (n, v) = chg_new n v)
    (gdec : EqDec (ch_gen Gen V)) p x e :
  In p ps -> inst_gens (F p) = [(x, e)] ->
  In (chg_new (chp_pos p) x, e) (first_keys gdec (inst_gens (ch_rename_pres up us P))).
Proof.
  intros Hp Hg. apply ab_fk_unique.
  - cbn [ch_rename_pres inst_gens]. apply in_map_iff.
    exists ((chp_pos p, x), e). split.
    + cbn. rewrite Hup. reflexivity.
    + exact (ab_cop_gen_in p x e Hp Hg).
  - intros v' Hv'. cbn [ch_rename_pres inst_gens] in Hv'.
    apply in_map_iff in Hv' as ([[n y] e'] & E & Hin). cbn in E.
    rewrite Hup in E. injection E as E1 E2 E3.
    subst n y e'.
    pose proof (ab_cop_gen_back p _ _ _ Hp Hin eq_refl) as H.
    rewrite Hg in H. cbn in H. destruct H as [H|[]].
    injection H as H. first [exact H | exact (eq_sym H)].
Qed.

End Cop.

(* ---------------- the statement ---------------- *)

Ltac ab_dm H :=
  repeat (match type of H with
          | context [match ?x with _ => _ end] =>
              let E := fresh "E" in destruct x eqn:E
          end; try discriminate H).

Theorem sbc5_ab_in_proof : Proofs.sigma_by_chase_iface5.sbc5_ab_in.
Proof.
  unfold Proofs.sigma_by_chase_iface5.sbc5_ab_in.
  intros Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx ps Hps p s r e0 Hin Hpart.
  destruct (Hshape V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t
    inj_g inj_s ts J' u t' Hctx) as (ps' & Hps' & Hpos & Hall).
  rewrite Hps in Hps'. injection Hps' as <-.
  destruct Hctx as (Hig & His & _ & _ & Hr & _).
  unfold ch_round in Hr. cbv zeta in Hr. rewrite Hps in Hr. cbv iota in Hr.
  ab_dm Hr.
  injection Hr as <- _.
  cbn [chi_pres].
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E as (Hp0 & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E0 as (Hp1 & _ & _).
  apply Proofs.rel_colimit.colimit_ok_iff_proof in E1 as (Hp2 & _ & _).
  assert (Hnd : NoDup (map chp_pos ps)) by (rewrite Hpos; apply seq_NoDup).
  destruct Hpart as (_ & _ & _ & _ & Hxx & Haa & _ & _ & Hfr & _ & Hbg & _ & Hbe).
  pose (up_g := fun p0 : nat * V => @chg_new Gen V (fst p0) (snd p0)).
  pose (up_s := fun p0 : nat * V => @chk_new Sk V (fst p0) (snd p0)).
  assert (Hfg : inst_gens (chp_front p) = [(x, inl s)]) by (rewrite Hfr; reflexivity).
  pose proof (ab_cop_gen_renamed _ _ _ _ _ Hp0 Hnd up_g up_s (fun n v => eq_refl)
    (ch_gen_eq_dec Gen_eq_dec V_eq_dec) p x (inl s) Hin Hfg) as HAg.
  pose proof (ab_cop_gen_renamed _ _ _ _ _ Hp1 Hnd up_g up_s (fun n v => eq_refl)
    (ch_gen_eq_dec Gen_eq_dec V_eq_dec) p x (inl s) Hin Hbg) as HBg.
  assert (Hxl : assoc_lookup (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (chg_new (chp_pos p) x)
                  (flat_map chp_xxx ps) = Some (t_gen (chg_new (chp_pos p) x))).
  { refine (ab_lookup_flat (ch_gen_eq_dec Gen_eq_dec V_eq_dec) chp_pos
              (fun n => @chg_new Gen V n x) chp_xxx ps _ Hnd _ p _ Hin Hxx).
    - intros a b E. injection E as E. exact E.
    - intros q Hq. destruct (Hall q Hq) as (s0 & r0 & e1 & _ & _ & _ & _ & Hq1 & _).
      eexists. exact Hq1. }
  assert (Hal : assoc_lookup (ch_gen_eq_dec Gen_eq_dec V_eq_dec) (chg_new (chp_pos p) x)
                  (flat_map chp_aaa ps) = Some (ch_rename inj_g inj_s r)).
  { refine (ab_lookup_flat (ch_gen_eq_dec Gen_eq_dec V_eq_dec) chp_pos
              (fun n => @chg_new Gen V n x) chp_aaa ps _ Hnd _ p _ Hin Haa).
    - intros a b E. injection E as E. exact E.
    - intros q Hq. destruct (Hall q Hq) as (s0 & r0 & e1 & _ & _ & _ & _ & _ & Hq1 & _).
      eexists. exact Hq1. }
  refine (conj (ab_po_gen_A _ _ _ _ _ _ _ _ _ Hp2 _ _ HAg) (conj (ab_po_gen_B _ _ _ _ _ _ _ _ _ Hp2 _ _ HBg) (conj _ (conj _ _)))).
  - exact (ab_po_edge_A _ _ _ _ _ _ _ _ _ Hp2 eq_refl _ _ _ HAg Hxl).
  - assert (Hup : tag_term chn_C (ch_rename inj_g inj_s r)
                  = Proofs.sigma_by_chase_iface3.sbc3_up inj_g inj_s r).
    { change (ch_rename (fun g => (chn_C, g)) (fun s0 => (chn_C, s0)) (ch_rename inj_g inj_s r)
              = ch_rename (fun g => (chn_C, inj_g g)) (fun s0 => (chn_C, inj_s s0)) r).
      apply ab_ren_ren. }
    pose proof (ab_po_edge_B _ _ _ _ _ _ _ _ _ Hp2 eq_refl _ _ _ HAg Hal) as H.
    rewrite Hup in H. exact H.
  - intros l r' Hlr.
    assert (Hat : forall w : term V Ty Sym (Spec.sigma_by_chase.sbc_fk En1 Fk1 Fk2)
                                  (Att1 + Att2) V V Obj,
                tag_term chn_B (ch_rename up_g up_s (tag_term (chp_pos p) w))
                            = Proofs.sigma_by_chase_iface5.sbc5_atB (chp_pos p) w).
    { intro w.
      change (ch_rename (fun g => (chn_B, g)) (fun s0 => (chn_B, s0))
                (ch_rename up_g up_s (ch_rename (fun g => (chp_pos p, g)) (fun s0 => (chp_pos p, s0)) w))
              = ch_rename (fun v => (chn_B, @chg_new Gen V (chp_pos p) v))
                  (fun v => (chn_B, @chk_new Sk V (chp_pos p) v)) w).
      rewrite !ab_ren_ren. reflexivity. }
    set (fl := ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] l).
    set (fr := ch_freeze_term V_eq_dec [(x, @s_en Ty (En1 + En2) (inl s))] r').
    assert (Hq2 : In (Build_inst_eq fl fr) (inst_eqs (chp_back p))).
    { apply Hbe. exists l, r'. split; [exact Hlr | reflexivity]. }
    pose proof (ab_cop_eq_in _ _ _ _ _ Hp1 Hnd p _ Hin Hq2) as H1.
    assert (H2 : In (Build_inst_eq
                       (ch_rename up_g up_s (tag_term (chp_pos p) fl))
                       (ch_rename up_g up_s (tag_term (chp_pos p) fr)))
                    (inst_eqs (ch_rename_pres up_g up_s (cl_out_pres o1)))).
    { cbn [ch_rename_pres inst_eqs]. apply in_map_iff.
      exists (tag_eq (chp_pos p) (Build_inst_eq fl fr)). split; [reflexivity | exact H1]. }
    pose proof (ab_po_eq_B _ _ _ _ _ _ _ _ _ Hp2 _ H2) as H3.
    replace (Build_inst_eq (Proofs.sigma_by_chase_iface5.sbc5_atB (chp_pos p) fl)
                           (Proofs.sigma_by_chase_iface5.sbc5_atB (chp_pos p) fr))
      with (tag_eq chn_B (Build_inst_eq
                           (ch_rename up_g up_s (tag_term (chp_pos p) fl))
                           (ch_rename up_g up_s (tag_term (chp_pos p) fr)))).
    + exact H3.
    + exact (f_equal2 (fun a b => Build_inst_eq a b) (Hat fl) (Hat fr)).
Qed.
Print Assumptions sbc5_ab_in_proof.
