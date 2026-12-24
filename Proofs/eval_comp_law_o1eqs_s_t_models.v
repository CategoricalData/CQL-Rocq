(* Step ecl_oe_t_models of eval-comp-law.
   T satisfies the path equations of the source schema: for an equation
   seq of q_src Q1 and a row n of its entity, the two sides read in T
   (ecl_oe_tval) are equal.  Route: n's representative u is an en-term
   of I (sat_presents); the equation, as a collage equation, instantiated
   at u (pv_ax + pv_subst) makes the two sides provably equal; the
   sat_nf of each side is ecl_oe_tval n of it; provably equal en-terms
   have one row. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_decide_free
  Spec.base_schema Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.rel_query Spec.eval_inst Spec.eval_comp_law.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_cong Spec.base_schema_check Spec.base_typeside Spec.base_sig.
From CqlCoq Require Proofs.base_term_type Proofs.base_decide_sound
  Proofs.eval_inst_valid_parta Proofs.sort_with_check_agree
  Proofs.eval_comp_law_s_where_q_sat.
From CqlCoq Require Import Proofs.eval_comp_law_iface Proofs.eval_comp_law_o12_iface
  Proofs.eval_comp_law_path_iface Proofs.eval_comp_law_o1eqs_iface.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Lemma oe_t_models_maps_nil {K X : Type} (k : K) (v : X) : ~ maps_to [] k v.
Proof.
  intros (l1 & l2 & E & _). destruct l1; discriminate E.
Qed.

Lemma oe_t_models_maps_single {K X : Type} (k y : K) (e f : X) :
  maps_to [(k, e)] y f -> y = k /\ f = e.
Proof.
  intros (l1 & l2 & E & _). destruct l1 as [|p l1].
  - cbn in E. injection E as E1 E2 _. subst. split; reflexivity.
  - cbn in E. injection E as _ E2. destruct l1; discriminate E2.
Qed.

(* sat_nf of an instantiated side is the read of the side from row n. *)
Lemma oe_t_models_nf {V Ty Sym En Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (n : nat)
    (u : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T u = Some n ->
  forall t : sch_term V Ty Sym Fk Att Obj,
    Spec.base_saturate_correct.sat_nf Fk_eq_dec Gen_eq_dec T
      (Spec.base_decide_sound.tm_subst (fun _ => u) (col_sch_lift t))
    = ecl_oe_tval Fk_eq_dec T n t.
Proof.
  intros Hu t. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty].
  - cbn. exact Hu.
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn [col_sch_lift Spec.base_decide_sound.tm_subst
          Spec.base_saturate_correct.sat_nf ecl_oe_tval term_fold].
    rewrite IH. reflexivity.
  - destruct g.
  - destruct s.
  - cbn. reflexivity.
Qed.

Section Sorts.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable I : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Hypothesis Hat : sch_atts (inst_sch I) = [].
  Hypothesis Hso : Spec.base_sig.sig_sorts
                     (Spec.base_typeside.ts_sig (sch_ts (inst_sch I))) = [].

  (* In the context of an equation, a side of entity sort in the schema
     has the same sort in the theory of the instance's collage. *)
  Lemma oe_t_models_sort (seq : sch_eq V Ty En Sym Fk Att Obj) :
    forall (t : sch_term V Ty Sym Fk Att Obj) srt,
      Spec.base_schema_check.sch_has_sort java_tys obj_test (inst_sch I) seq t srt ->
      exists e', srt = s_en e' /\
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          (Spec.base_saturate_correct.col_theory (inst_collage I))
          [(sch_eq_var seq, inr (sch_eq_en seq))] (col_sch_lift t) = Some (inr e').
  Proof.
    intros t. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros srt H.
    - unfold Spec.base_schema_check.sch_has_sort in H. inversion H; subst.
      + match goal with M : maps_to _ _ _ |- _ => cbn in M; exact (False_ind _ (oe_t_models_maps_nil _ _ M)) end.
      + match goal with M : maps_to _ _ _ |- _ =>
          cbn in M; destruct (oe_t_models_maps_single _ _ _ _ M) as [-> ->] end.
        exists (sch_eq_en seq). split; [reflexivity|].
        unfold Spec.base_decide_sound.sort_of; cbn.
        destruct (V_eq_dec (sch_eq_var seq) (sch_eq_var seq)) as [_|n];
          [reflexivity|exfalso; apply n; reflexivity].
    - unfold Spec.base_schema_check.sch_has_sort in H. inversion H; subst.
      match goal with D : Spec.base_term_type.sort_declared _ _ |- _ =>
        cbn in D; unfold Spec.base_sig.sig_has_sort in D; cbn in D;
        rewrite Hso in D; destruct D end.
    - unfold Spec.base_schema_check.sch_has_sort in H. inversion H; subst.
      match goal with M : maps_to _ _ _ |- _ =>
        cbn in M; rewrite Hat in M; exact (False_ind _ (oe_t_models_maps_nil _ _ M)) end.
    - unfold Spec.base_schema_check.sch_has_sort in H. inversion H; subst.
      match goal with A : has_sort _ _ _ _ _ (s_en _) |- _ => rename A into Ha end.
      destruct (IH _ Ha) as (e' & Ee & Hs).
      rename H2 into Mk;
      match goal with |- _ =>
        assert (Eab : en1 = e') by (injection Ee as Ee; exact Ee);
        rewrite Eab in Mk;
        exists en2; split; [reflexivity|];
        assert (Hlk : Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                (h_fk Ty Sym Fk Att Gen Sk Obj k)
                (kb_syms_of (inst_collage I)) = Some ([inr e'], inr en2));
        [ rewrite (Proofs.sort_with_check_agree.swc_lk_fk Ty_eq_dec Sym_eq_dec Fk_eq_dec
                   Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_collage I) k);
          cbn [Spec.base_term_type.td_fks Spec.base_schema_check.sch_decls] in Mk;
          assert (Hal : Spec.base_term_type.assoc_lookup Fk_eq_dec k
                        (col_fks (inst_collage I)) = Some (e', en2));
          [ change (col_fks (inst_collage I)) with (sch_fks (inst_sch I));
            exact (proj2 (Proofs.base_term_type.assoc_lookup_correct_proof _ _ Fk_eq_dec _ _ _) Mk)
          | rewrite Hal; reflexivity ]
        | unfold Spec.base_decide_sound.sort_of in Hs |- *;
          cbn [col_sch_lift Spec.base_decide_cong.kb_sort];
          unfold Spec.base_saturate_correct.col_theory, col_to_kb in *; cbn [kb_syms] in *;
          rewrite Hlk, Hs; cbn;
          destruct (En_eq_dec e' e') as [_|n]; [reflexivity|exfalso; apply n; reflexivity] ]
      end.
    - destruct g.
    - destruct s.
    - unfold Spec.base_schema_check.sch_has_sort in H. inversion H; subst.
      match goal with D : Spec.base_term_type.sort_declared _ _ |- _ =>
        cbn in D; unfold Spec.base_sig.sig_has_sort in D; cbn in D;
        rewrite Hso in D; destruct D end.
  Qed.
End Sorts.

Theorem ecl_oe_t_models_proof : ecl_oe_t_models.
Proof.
  unfold ecl_oe_t_models.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec java_tys obj_test nm y ent1_cmp ent2_cmp entT_cmp
    hs_order d_of1 d_of2 qfuel fk_dv1 fk_dv2 d fuel I T A q Q1 Q2 Q o o1 T2 A2
    o12 Hctx seq n Hseq Hn.
  destruct Hctx as (_ & _ & Hqok1 & _ & _ & Hts1 & _ & _ & _ & Hsch & Hinst & _).
  unfold ecl_query_ok in Hqok1.
  destruct Hqok1 as (_ & Hwf & _).
  unfold Spec.base_schema_check.sch_wf in Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & Hweq).
  destruct Hts1 as [Hts Hatts].
  rewrite <- Hsch in Hweq, Hts, Hatts, Hseq.
  destruct (Proofs.eval_comp_law_s_where_q_sat.ecl_where_q_sat_presents java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              d fuel I T A Hinst) as (Hnd & Hen & Hcov & Hinj & _).
  destruct (Hweq seq Hseq) as (Hens & s & Hl & Hr).
  assert (Hso : Spec.base_sig.sig_sorts
                  (Spec.base_typeside.ts_sig (sch_ts (inst_sch I))) = [])
    by (rewrite Hts; reflexivity).
  destruct (oe_t_models_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I Hatts Hso
              seq _ _ Hl) as (e1 & Es1 & Sl).
  destruct (oe_t_models_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
              Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I Hatts Hso
              seq _ _ Hr) as (e2 & Es2 & Sr).
  rewrite Es1 in Es2. injection Es2 as <-.
  (* the representative of n *)
  destruct (Proofs.eval_inst_valid_parta.evp_sat_en_row En1_eq_dec T _ n Hn)
    as [u Hrow].
  pose proof (Hen n _ u Hrow) as Hpres.
  destruct (Hcov _ u Hpres) as (x0 & r0 & Hnf0 & Hrow0 & Hpv0).
  pose proof (Hinj n x0 _ _ u r0 Hrow Hrow0 Hpv0) as Hnx. subst x0.
  (* the equation instantiated at u *)
  set (th := Spec.base_saturate_correct.col_theory (inst_collage I)) in *.
  set (ctx0 := [(sch_eq_var seq, @inr Ty En1 (sch_eq_en seq))]).
  assert (Hax : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th ctx0
                  (col_sch_lift (sch_eq_lhs seq)) (col_sch_lift (sch_eq_rhs seq))).
  { eapply Spec.base_decide_sound.pv_ax with (s := inr e1).
    - subst th. unfold Spec.base_saturate_correct.col_theory, col_to_kb. cbn [kb_eqs].
      apply in_map_iff. exists (sch_eq_to_col seq). split; [reflexivity|].
      unfold inst_collage, sch_collage. cbn [col_eqs].
      apply in_app_iff. left. apply in_app_iff. left.
      apply in_map. exact Hseq.
    - intros z sz Hz. subst th. unfold Spec.base_saturate_correct.col_theory, col_to_kb.
      cbn [kb_tys]. destruct Hz as [Hz|[]]. injection Hz as _ <-.
      unfold kb_tys_of. apply in_app_iff. right. apply in_map.
      cbn. exact Hens.
    - exact Sl.
    - exact Sr. }
  assert (Hm : Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th []
                 ctx0 (fun _ => u)).
  { intros z sz Hz. unfold Spec.base_decide_sound.sort_of in Hz. cbn in Hz.
    destruct (V_eq_dec z (sch_eq_var seq)) as [_|N]; [|discriminate Hz].
    injection Hz as <-. exact Hpres. }
  assert (Hpv : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th []
                  (Spec.base_decide_sound.tm_subst (fun _ => u) (col_sch_lift (sch_eq_lhs seq)))
                  (Spec.base_decide_sound.tm_subst (fun _ => u) (col_sch_lift (sch_eq_rhs seq)))).
  { eapply Spec.base_decide_sound.pv_subst.
    - exact Hax.
    - intros z sz Hz. destruct Hz.
    - exact Hm. }
  (* the sorts of the two instantiated sides *)
  assert (SL : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th []
                 (Spec.base_decide_sound.tm_subst (fun _ => u) (col_sch_lift (sch_eq_lhs seq)))
               = Some (inr e1)).
  { refine (eq_trans (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
               Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] ctx0
               (fun _ => u) Hm (col_sch_lift (sch_eq_lhs seq)) _) Sl).
    unfold ctx0; rewrite Sl; discriminate. }
  assert (SR : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                 Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th []
                 (Spec.base_decide_sound.tm_subst (fun _ => u) (col_sch_lift (sch_eq_rhs seq)))
               = Some (inr e1)).
  { refine (eq_trans (Proofs.base_decide_sound.sort_subst _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
               Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] ctx0
               (fun _ => u) Hm (col_sch_lift (sch_eq_rhs seq)) _) Sr).
    unfold ctx0; rewrite Sr. discriminate. }
  destruct (Hcov e1 _ SL) as (x1 & r1 & Hn1 & Hrow1 & Hp1).
  destruct (Hcov e1 _ SR) as (x2 & r2 & Hn2 & Hrow2 & Hp2).
  assert (Hrr : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                  Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th [] r1 r2).
  { unfold Spec.base_saturate_correct.pres_provable in Hp1, Hp2.
    eapply Spec.base_decide_sound.pv_trans;
      [apply Spec.base_decide_sound.pv_symm; exact Hp1|].
    eapply Spec.base_decide_sound.pv_trans; [exact Hpv|exact Hp2]. }
  pose proof (Hinj x1 x2 e1 e1 r1 r2 Hrow1 Hrow2 Hrr) as Hx. subst x2.
  rewrite (oe_t_models_nf Fk1_eq_dec Gen_eq_dec T n u Hnf0) in Hn1, Hn2.
  rewrite Hn1, Hn2. reflexivity.
Qed.

Print Assumptions ecl_oe_t_models_proof.
