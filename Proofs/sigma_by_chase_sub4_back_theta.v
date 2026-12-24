(* Proof of sbc4_back_theta (Proofs/sigma_by_chase_iface4.v), a piece of
   the R4 sub-step of Spec.sigma_by_chase.sigma_by_chase_iso
   (piece sigma-by-chase).
   Claim: a P-term p with theta image q, q well sorted in J, reads back by
   beta to a term P-provably equal to p.
   Proof: induction on p (the Section Main below), given
     HA: a well sorted theta image of p means p is well sorted in P
         (the sort-transfer step), and the shape clauses for generators
         and nulls. *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2
  Proofs.sigma_by_chase_iface4.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_cong Spec.sigma_pointwise Spec.base_translate
  Proofs.lit_bridge Proofs.base_term.
From CqlCoq Require Proofs.sort_with_check_agree Proofs.lit_bridge_b3
  Proofs.sigma_by_chase_sub_read_r1 Proofs.base_schema_check Proofs.base_instance_check
  Proofs.sigma_by_chase_step_sig_pres Proofs.sigma_pres.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---------------- the inner list of sbc2_gsub and sbc2_back ---------------- *)

Definition bt_gsub_go {V Ty Sym Fk Att Gen Sk G S Obj : Type}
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

Lemma bt_gsub_sym {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G S Obj)) f args :
  sbc2_gsub gi si (t_sym f args) = option_map (t_sym f) (bt_gsub_go gi si args).
Proof. reflexivity. Qed.

Lemma bt_gsub_go_F2 {V Ty Sym Fk Att Gen Sk G S Obj : Type}
    (gi : Gen -> option (term V Ty Sym Fk Att G S Obj))
    (si : Sk -> option (term V Ty Sym Fk Att G S Obj)) args qs :
  bt_gsub_go gi si args = Some qs ->
  Forall2 (fun a b => sbc2_gsub gi si a = Some b) args qs.
Proof.
  revert qs. induction args as [|a l IH]; intros qs H; cbn in H.
  - injection H as <-. constructor.
  - destruct (sbc2_gsub gi si a) as [a'|] eqn:Ea; [|discriminate].
    destruct (bt_gsub_go gi si l) as [r|] eqn:El; [|discriminate].
    injection H as <-. constructor; [exact Ea|exact (IH _ eq_refl)].
Qed.

Definition bt_back_go {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    : list (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) ->
      option (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :=
  fix go (l : list (term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj))
      : option (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :=
    match l with
    | [] => Some []
    | a :: l' =>
        match sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb a, go l' with
        | Some a', Some r => Some (a' :: r)
        | _, _ => None
        end
    end.

Lemma bt_back_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)) f args :
  sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb (t_sym f args)
  = option_map (t_sym f) (bt_back_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb args).
Proof. reflexivity. Qed.

Lemma bt_back_go_of_F2 {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)) qs ls :
  Forall2 (fun q l => sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb q = Some l) qs ls ->
  bt_back_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb qs = Some ls.
Proof.
  intro H. induction H as [|q l qs ls Hq _ IH]; [reflexivity|].
  cbn. rewrite Hq. rewrite IH. reflexivity.
Qed.

(* ---------------- sort inversion ---------------- *)

Section Inv.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variables (V_eq_dec : EqDec V) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (Fk_eq_dec : EqDec Fk) (Att_eq_dec : EqDec Att) (Gen_eq_dec : EqDec Gen)
    (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj) (En_eq_dec : EqDec En).

  Local Notation ksort := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma bt_args_ok syms c (args : list (term V Ty Sym Fk Att Gen Sk Obj))
      (ss : list (Ty + En)) (b : bool)
      (Hb : (fix args_ok (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
                  (ss : list (Ty + En)) {struct ts} : bool :=
               match ts, ss with
               | [], [] => true
               | u :: ts', s :: ss' =>
                   match ksort syms c u with
                   | Some s' => andb (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s') (args_ok ts' ss')
                   | None => false
                   end
               | _, _ => false
               end) args ss = true) :
    Forall (fun u => exists s, ksort syms c u = Some s) args.
  Proof.
    revert ss Hb. induction args as [|u ts IH]; intros ss Hb; [constructor|].
    destruct ss as [|s ss]; [discriminate|].
    destruct (ksort syms c u) as [s'|] eqn:E; [|discriminate].
    apply andb_true_iff in Hb as [_ Hb].
    constructor; [exists s'; exact E|exact (IH _ Hb)].
  Qed.
  Lemma bt_srt_eqb_true (s1 s2 : Ty + En) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s1 s2 = true -> s1 = s2.
  Proof.
    destruct s1 as [a|a], s2 as [b|b]; cbn; try discriminate;
      [destruct (Ty_eq_dec a b)|destruct (En_eq_dec a b)]; congruence.
  Qed.

  Lemma bt_srt_eqb_refl (s : Ty + En) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; cbn; [destruct (Ty_eq_dec a a)|destruct (En_eq_dec a a)];
      congruence.
  Qed.

  Local Notation SLk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation lent := (Proofs.lit_bridge_b3.lb3_lent Ty En Sym Fk Att Gen Sk Obj).

  (* the literal entries never answer a head that is not a value *)
  Lemma bt_lent_skip (h : head Ty Sym Fk Att Gen Sk Obj) S L :
    (forall o ty, h <> h_obj o ty) -> SLk h (S ++ lent L) = SLk h S.
  Proof.
    intro Hh. rewrite Proofs.lit_bridge_b3.lb3_sl_app.
    destruct (SLk h S) as [e|]; [reflexivity|].
    destruct (SLk h (lent L)) as [e|] eqn:E; [|reflexivity].
    apply Proofs.lit_bridge_b3.lb3_sl_lent_some in E.
    destruct E as (o & ty & -> & _). exfalso. exact (Hh o ty eq_refl).
  Qed.
End Inv.

Ltac bt_nobj := let o := fresh in let y := fresh in let E := fresh in
  intros o y E; discriminate E.

Definition bt_trs {Ty E1 E2 : Type} (s : Ty + (E1 + E2)) : option (Ty + E2) :=
  match s with
  | inl ty => Some (inl ty)
  | inr (inr e) => Some (inr e)
  | inr (inl _) => None
  end.

(* ---------------- the main induction ---------------- *)

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}.
  Variables (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S).
  Variables
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (P : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj).

  Let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec.
  Let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec.
  Let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec.
  Let LP := sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P.
  Let back := sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb.
  Let th := sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t.
  Let sortJ (L : list (Obj * Ty))
        (q : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :=
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits
         (Spec.base_saturate_correct.col_theory (inst_collage Q)) L) [] q.
  Let sortP (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) (s : Ty + En2) :=
    Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage P))
      (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)) [] p s.

  Hypothesis Hgen : forall g e, In (g, e) (inst_gens I) ->
    exists u p, tf_gen_img Gen_eq_dec t g = Some u /\ back u = Some p /\ LP p (t_gen g).
  Hypothesis Hsk : forall s ty, In (s, ty) (inst_sks I) ->
    exists s' p, sbc_ch_sn Sk_eq_dec t s = Some s' /\ isb s' = Some p /\ LP p (t_sk s).
  Hypothesis Hdom : forall s u, tf_sk_img Sk_eq_dec t s = Some u -> In s (map fst (inst_sks I)).

  Lemma bt_th_var y q : th (t_var y) = Some q -> q = t_var y.
  Proof. intro H. unfold th, sbc2_theta in H. cbn in H. injection H as <-. reflexivity. Qed.

  Lemma bt_th_att a e q : th (t_att a e) = Some q ->
    exists q1, th e = Some q1 /\ q = t_att (inr a) q1.
  Proof.
    intro H. unfold th, sbc2_theta, sbc_lift_dst in H. cbn [sbc_term_map sbc2_gsub] in H.
    destruct (sbc2_gsub _ _ (sbc_term_map _ _ e)) as [q1|] eqn:E; cbn in H; [|discriminate].
    injection H as <-. exists q1. split; [|reflexivity].
    unfold th, sbc2_theta, sbc_lift_dst. exact E.
  Qed.

  Lemma bt_th_fk k e q : th (t_fk k e) = Some q ->
    exists q1, th e = Some q1 /\ q = t_fk (sbcf_dst k) q1.
  Proof.
    intro H. unfold th, sbc2_theta, sbc_lift_dst in H. cbn [sbc_term_map sbc2_gsub] in H.
    destruct (sbc2_gsub _ _ (sbc_term_map _ _ e)) as [q1|] eqn:E; cbn in H; [|discriminate].
    injection H as <-. exists q1. split; [|reflexivity].
    unfold th, sbc2_theta, sbc_lift_dst. exact E.
  Qed.

  Lemma bt_th_obj o ty q : th (t_obj o ty) = Some q -> q = t_obj o ty.
  Proof. intro H. unfold th, sbc2_theta in H. cbn in H. injection H as <-. reflexivity. Qed.

  Lemma bt_th_sym f args q : th (t_sym f args) = Some q ->
    exists qs, q = t_sym f qs /\ Forall2 (fun a b => th a = Some b) args qs.
  Proof.
    intro H. unfold th, sbc2_theta, sbc_lift_dst in H. cbn [sbc_term_map] in H.
    rewrite bt_gsub_sym in H.
    destruct (bt_gsub_go _ _ (map _ args)) as [qs|] eqn:E; cbn in H; [|discriminate].
    injection H as <-. exists qs. split; [reflexivity|].
    apply bt_gsub_go_F2 in E.
    revert qs E. induction args as [|a l IH]; intros qs E; cbn in E.
    - inversion E; constructor.
    - inversion E as [|a' b' l' qs' Hab Hrest]; subst. constructor.
      + exact Hab.
      + exact (IH _ Hrest).
  Qed.

  Lemma bt_th_gen g q : th (t_gen g) = Some q ->
    exists e u, sbc_lookup Gen_eq_dec g (inst_gens I) = Some e /\
      tf_gen_img Gen_eq_dec t g = Some u /\ q = t_fk (sbcf_link e) u.
  Proof.
    intro H. unfold th, sbc2_theta in H. cbn in H. unfold sbc2_ch_gimg in H.
    destruct (sbc_lookup Gen_eq_dec g (inst_gens I)) as [e|] eqn:E1; [|discriminate].
    destruct (tf_gen_img Gen_eq_dec t g) as [u|] eqn:E2; [|discriminate].
    injection H as <-. exists e, u. split; [reflexivity|split; reflexivity].
  Qed.

  Lemma bt_th_sk s q : th (t_sk s) = Some q ->
    exists s', sbc_ch_sn Sk_eq_dec t s = Some s' /\ q = t_sk s'.
  Proof.
    intro H. unfold th, sbc2_theta in H. cbn in H. unfold sbc2_ch_simg in H.
    destruct (sbc_ch_sn Sk_eq_dec t s) as [s'|] eqn:E; [|discriminate].
    injection H as <-. exists s'. split; reflexivity.
  Qed.

  Lemma bt_back_att a q1 l :
    back (t_att (inr a) q1) = Some l -> exists l1, back q1 = Some l1 /\ l = t_att a l1.
  Proof.
    intro H. unfold back in H. cbn [sbc2_back] in H.
    destruct (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb q1) as [l1|] eqn:E;
      cbn in H; [|discriminate].
    injection H as <-. exists l1. split; [exact E|reflexivity].
  Qed.
  (* ---- the sort transfer and the read back, by induction on p ---- *)

  Local Notation CQ := (inst_collage Q).
  Local Notation CP := (inst_collage P).
  Local Notation KQ T q := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec T [] q).
  Local Notation KP T p := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec T [] p).
  Local Notation lentQ := (Proofs.lit_bridge_b3.lb3_lent Ty (En1 + En2) Sym
    (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj).
  Local Notation lentP := (Proofs.lit_bridge_b3.lb3_lent Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Notation lokQ := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch Q)).
  Local Notation lokP := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)).
  Local Notation SLQ := (Spec.base_decide_cong.sym_lookup Ty (En1 + En2) Sym
    (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec).
  Local Notation SLP := (Spec.base_decide_cong.sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation ARGQ := (Proofs.lit_bridge_b3.lb3_args V Ty (En1 + En2) Sym
    (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation ARGP := (Proofs.lit_bridge_b3.lb3_args V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En2_eq_dec).

  Hypothesis Hsig : col_sig CQ = col_sig CP.
  Hypothesis Hfk : forall k x y,
    assoc_lookup Fk_eq_dec (sbcf_dst k) (col_fks CQ) = Some (x, y) ->
    exists a b, x = inr a /\ y = inr b /\ assoc_lookup Fk2_eq_dec k (col_fks CP) = Some (a, b).
  Hypothesis Hatt : forall a x ty,
    assoc_lookup Att_eq_dec (inr a) (col_atts CQ) = Some (x, ty) ->
    exists e, x = inr e /\ assoc_lookup Att2_eq_dec a (col_atts CP) = Some (e, ty).
  Hypothesis Hlink : forall g e,
    sbc_lookup Gen_eq_dec g (inst_gens I) = Some e ->
    exists e2, assoc_lookup Fk_eq_dec (sbcf_link e) (col_fks CQ) = Some (inl e, inr e2) /\
      assoc_lookup Gen_eq_dec g (col_gens CP) = Some e2.
  Hypothesis Hobj : forall o ty,
    In (o, ty) (Proofs.sort_with_check_agree.swc_eq_objs (col_eqs CQ)) -> lokP (o, ty).
  Hypothesis Hlok : forall p, lokQ p -> lokP p.
  Hypothesis Hsks : forall s' ty,
    assoc_lookup S_eq_dec s' (col_sks CQ) = Some ty ->
    exists p, isb s' = Some p /\ KP (kb_syms_of CP) p = Some (inl ty).

  (* LP and sortP, through Proofs.lit_bridge *)
  Lemma bt_LP_sym a b : LP a b -> LP b a.
  Proof.
    unfold LP, sbc2_litp. intro H.
    pose proof Proofs.lit_bridge.lit_provable_sym_proof as W.
    unfold Spec.lit_bridge.lit_provable_sym in W. eapply W. exact H.
  Qed.

  Lemma bt_sortP_intro L p s :
    Forall lokP L -> KP (kb_syms_of CP ++ lentP L) p = Some s -> sortP p s.
  Proof. intros H1 H2. exists L. split; [exact H1|exact H2]. Qed.

  Lemma bt_LP_refl p s : sortP p s -> LP p p.
  Proof.
    unfold LP, sortP, sbc2_litp. intro H.
    pose proof Proofs.lit_bridge.lit_provable_refl_proof as W.
    unfold Spec.lit_bridge.lit_provable_refl in W. eapply W; [|exact H].
    intros x0 s0 [].
  Qed.

  Lemma bt_LP_ws a b : LP a b -> exists s, sortP a s /\ sortP b s.
  Proof.
    unfold LP, sortP, sbc2_litp. intro H.
    pose proof Proofs.lit_bridge.lit_provable_well_sorted_proof as W.
    unfold Spec.lit_bridge.lit_provable_well_sorted in W.
    destruct (W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as (_ & s & H1 & H2).
    exists s. split; assumption.
  Qed.

  Lemma bt_LP_cong_att a u u' s : LP u u' -> sortP (t_att a u) s ->
    LP (t_att a u) (t_att a u').
  Proof.
    unfold LP, sortP, sbc2_litp. intros H1 H2.
    pose proof Proofs.lit_bridge.lit_provable_cong_att_proof as W.
    unfold Spec.lit_bridge.lit_provable_cong_att in W. eapply W; eassumption.
  Qed.

  Lemma bt_LP_cong_fk k u u' s : LP u u' -> sortP (t_fk k u) s ->
    LP (t_fk k u) (t_fk k u').
  Proof.
    unfold LP, sortP, sbc2_litp. intros H1 H2.
    pose proof Proofs.lit_bridge.lit_provable_cong_fk_proof as W.
    unfold Spec.lit_bridge.lit_provable_cong_fk in W. eapply W; eassumption.
  Qed.

  Lemma bt_LP_cong_sym f ts us s : Forall2 LP ts us -> sortP (t_sym f ts) s ->
    LP (t_sym f ts) (t_sym f us).
  Proof.
    unfold LP, sortP, sbc2_litp. intros H1 H2.
    pose proof Proofs.lit_bridge.lit_provable_cong_sym_proof as W.
    unfold Spec.lit_bridge.lit_provable_cong_sym in W. eapply W; [|exact H1|exact H2].
    intros x0 s0 [].
  Qed.

  Definition bt_P (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) : Prop :=
    forall q s L, Forall lokQ L -> th p = Some q ->
      KQ (kb_syms_of CQ ++ lentQ L) q = Some s ->
      exists l s' L', back q = Some l /\ LP l p /\ Forall lokP L' /\
        bt_trs s = Some s' /\ KP (kb_syms_of CP ++ lentP L') p = Some s'.

  Lemma bt_case_var y : bt_P (t_var y).
  Proof.
    intros q s L HL Hth HK. apply bt_th_var in Hth. subst q. cbn in HK. discriminate.
  Qed.

  Lemma bt_case_att a e0 : bt_P e0 -> bt_P (t_att a e0).
  Proof.
    intros IH q s L HL Hth HK.
    destruct (bt_th_att a e0 q Hth) as (q1 & Hq1 & ->).
    cbn [Spec.base_decide_cong.kb_sort] in HK.
    rewrite bt_lent_skip in HK by bt_nobj.
    rewrite Proofs.sort_with_check_agree.swc_lk_att in HK.
    destruct (assoc_lookup Att_eq_dec (inr a) (col_atts CQ)) as [[x ty]|] eqn:Ea;
      cbn [option_map fst snd] in HK; [|discriminate].
    destruct (Hatt a x ty Ea) as (e & -> & HPa).
    destruct (KQ (kb_syms_of CQ ++ lentQ L) q1) as [s1|] eqn:Es1; [|discriminate].
    match type of HK with context [if ?b then _ else _] => destruct b eqn:Eb end;
      [|discriminate].
    apply bt_srt_eqb_true in Eb. subst s1. injection HK as <-.
    destruct (IH q1 _ L HL Hq1 Es1) as (l1 & s' & L' & Hb1 & HLP1 & HL' & Ht & HK1).
    cbn in Ht. injection Ht as <-.
    assert (HKa : KP (kb_syms_of CP ++ lentP L') (t_att a e0) = Some (inl ty)).
    { cbn [Spec.base_decide_cong.kb_sort].
      rewrite bt_lent_skip by bt_nobj.
      rewrite Proofs.sort_with_check_agree.swc_lk_att, HPa.
      cbn [option_map fst snd]. rewrite HK1. rewrite bt_srt_eqb_refl. reflexivity. }
    exists (t_att a l1), (inl ty), L'. split.
    { unfold back in *. cbn [sbc2_back]. rewrite Hb1. reflexivity. }
    split.
    { apply bt_LP_sym. apply (bt_LP_cong_att a e0 l1 (inl ty)).
      - apply bt_LP_sym. exact HLP1.
      - exact (bt_sortP_intro L' _ _ HL' HKa). }
    split; [exact HL'|]. split; [reflexivity|exact HKa].
  Qed.
  Lemma bt_case_fk k e0 : bt_P e0 -> bt_P (t_fk k e0).
  Proof.
    intros IH q s L HL Hth HK.
    destruct (bt_th_fk k e0 q Hth) as (q1 & Hq1 & ->).
    cbn [Spec.base_decide_cong.kb_sort] in HK.
    rewrite bt_lent_skip in HK by bt_nobj.
    rewrite Proofs.sort_with_check_agree.swc_lk_fk in HK.
    destruct (assoc_lookup Fk_eq_dec (sbcf_dst k) (col_fks CQ)) as [[x y]|] eqn:Ek;
      cbn [option_map fst snd] in HK; [|discriminate].
    destruct (Hfk k x y Ek) as (a & b & -> & -> & HPk).
    destruct (KQ (kb_syms_of CQ ++ lentQ L) q1) as [s1|] eqn:Es1; [|discriminate].
    match type of HK with context [if ?b then _ else _] => destruct b eqn:Eb end;
      [|discriminate].
    apply bt_srt_eqb_true in Eb. subst s1. injection HK as <-.
    destruct (IH q1 _ L HL Hq1 Es1) as (l1 & s' & L' & Hb1 & HLP1 & HL' & Ht & HK1).
    cbn in Ht. injection Ht as <-.
    assert (HKa : KP (kb_syms_of CP ++ lentP L') (t_fk k e0) = Some (inr b)).
    { cbn [Spec.base_decide_cong.kb_sort].
      rewrite bt_lent_skip by bt_nobj.
      rewrite Proofs.sort_with_check_agree.swc_lk_fk, HPk.
      cbn [option_map fst snd]. rewrite HK1. rewrite bt_srt_eqb_refl. reflexivity. }
    exists (t_fk k l1), (inr b), L'. split.
    { unfold back in *. cbn [sbc2_back]. rewrite Hb1. reflexivity. }
    split.
    { apply bt_LP_sym. apply (bt_LP_cong_fk k e0 l1 (inr b)).
      - apply bt_LP_sym. exact HLP1.
      - exact (bt_sortP_intro L' _ _ HL' HKa). }
    split; [exact HL'|]. split; [reflexivity|exact HKa].
  Qed.

  Lemma bt_case_gen g : bt_P (t_gen g).
  Proof.
    intros q s L HL Hth HK.
    destruct (bt_th_gen g q Hth) as (e & u & Hl & Hu & ->).
    destruct (Hlink g e Hl) as (e2 & HQl & HPg).
    cbn [Spec.base_decide_cong.kb_sort] in HK.
    rewrite bt_lent_skip in HK by bt_nobj.
    rewrite Proofs.sort_with_check_agree.swc_lk_fk, HQl in HK.
    cbn [option_map fst snd] in HK.
    destruct (KQ (kb_syms_of CQ ++ lentQ L) u) as [s1|]; [|discriminate].
    match type of HK with context [if ?b then _ else _] => destruct b end;
      [|discriminate].
    injection HK as <-.
    destruct (Hgen g e (Proofs.sigma_by_chase_sub_read_r1.r1_sbc_lookup_in
      Gen_eq_dec g _ e Hl)) as (u' & p & Hu' & Hb & HLPp).
    rewrite Hu in Hu'. injection Hu' as <-.
    exists p, (inr e2), []. split.
    { unfold back in *. cbn [sbc2_back]. exact Hb. }
    split; [exact HLPp|]. split; [constructor|]. split; [reflexivity|].
    cbn [Spec.base_decide_cong.kb_sort].
    rewrite bt_lent_skip by bt_nobj.
    rewrite Proofs.sort_with_check_agree.swc_lk_gen, HPg. reflexivity.
  Qed.

  Lemma bt_case_sk s0 : bt_P (t_sk s0).
  Proof.
    intros q s L HL Hth HK.
    destruct (bt_th_sk s0 q Hth) as (s' & Hs' & ->).
    cbn [Spec.base_decide_cong.kb_sort] in HK.
    rewrite bt_lent_skip in HK by bt_nobj.
    rewrite Proofs.sort_with_check_agree.swc_lk_sk in HK.
    destruct (assoc_lookup S_eq_dec s' (col_sks CQ)) as [ty1|] eqn:Esk;
      cbn [option_map fst snd] in HK; [|discriminate].
    injection HK as <-.
    destruct (Hsks s' ty1 Esk) as (p & Hp & HKp).
    assert (Hin : In s0 (map fst (inst_sks I))).
    { unfold sbc_ch_sn in Hs'.
      destruct (tf_sk_img Sk_eq_dec t s0) as [u|] eqn:Eu; [|discriminate].
      exact (Hdom s0 u Eu). }
    apply in_map_iff in Hin. destruct Hin as ([s1 ty0] & Es1 & Hin).
    cbn in Es1. subst s1.
    destruct (Hsk s0 ty0 Hin) as (s'' & p' & Hs'' & Hp' & HLP).
    rewrite Hs' in Hs''. injection Hs'' as <-. rewrite Hp in Hp'. injection Hp' as <-.
    destruct (bt_LP_ws _ _ HLP) as (s2 & (L1 & HL1 & HK1) & (L2 & HL2 & HK2)).
    assert (HKp1 : KP (kb_syms_of CP ++ lentP L1) p = Some (inl ty1)).
    { eapply Proofs.lit_bridge_b3.lb3_KSm;
        [apply Proofs.lit_bridge_b3.lb3_ext_app|exact HKp]. }
    change (KP (kb_syms_of CP ++ lentP L1) p = Some s2) in HK1.
    rewrite HKp1 in HK1. injection HK1 as <-.
    exists p, (inl ty1), L2. split.
    { unfold back. cbn [sbc2_back]. exact Hp. }
    split; [exact HLP|]. split; [exact HL2|]. split; [reflexivity|exact HK2].
  Qed.

  Lemma bt_case_obj o ty : bt_P (t_obj o ty).
  Proof.
    intros q s L HL Hth HK.
    apply bt_th_obj in Hth. subst q.
    assert (Hs : s = inl ty /\ lokP (o, ty)).
    { cbn [Spec.base_decide_cong.kb_sort] in HK.
      rewrite Proofs.lit_bridge_b3.lb3_sl_app in HK.
      destruct (SLQ (h_obj o ty) (kb_syms_of CQ)) as [e|] eqn:E1.
      - apply Proofs.sort_with_check_agree.swc_lk_obj in E1. destruct E1 as [-> Hin].
        cbn in HK. injection HK as <-. split; [reflexivity|]. exact (Hobj o ty Hin).
      - destruct (SLQ (h_obj o ty) (lentQ L)) as [e|] eqn:E2; [|discriminate].
        apply Proofs.lit_bridge_b3.lb3_sl_lent_some in E2.
        destruct E2 as (o' & ty' & Eh & Hin & ->).
        injection Eh as E3 E4. subst o' ty'.
        cbn in HK. injection HK as <-. split; [reflexivity|].
        apply Hlok. rewrite Forall_forall in HL. exact (HL _ Hin). }
    destruct Hs as [-> Hok].
    assert (HKo : KP (kb_syms_of CP ++ lentP [(o, ty)]) (t_obj o ty) = Some (inl ty)).
    { cbn [Spec.base_decide_cong.kb_sort].
      rewrite Proofs.lit_bridge_b3.lb3_sl_app.
      destruct (SLP (h_obj o ty) (kb_syms_of CP)) as [e|] eqn:E1.
      - apply Proofs.sort_with_check_agree.swc_lk_obj in E1. destruct E1 as [-> _].
        reflexivity.
      - rewrite Proofs.lit_bridge_b3.lb3_sl_lent_in by (left; reflexivity).
        reflexivity. }
    assert (HLo : Forall lokP [(o, ty)]) by (constructor; [exact Hok|constructor]).
    exists (t_obj o ty), (inl ty), [(o, ty)]. split; [reflexivity|].
    split; [exact (bt_LP_refl _ _ (bt_sortP_intro _ _ _ HLo HKo))|].
    split; [exact HLo|]. split; [reflexivity|exact HKo].
  Qed.

  Lemma bt_args L (HL : Forall lokQ L) args : Forall bt_P args ->
    forall qs dom, Forall2 (fun a b => th a = Some b) args qs ->
      ARGQ (kb_syms_of CQ ++ lentQ L) [] qs (map inl dom) = true ->
      exists ls L', Forall2 (fun q l => back q = Some l) qs ls /\ Forall2 LP args ls /\
        Forall lokP L' /\ ARGP (kb_syms_of CP ++ lentP L') [] args (map inl dom) = true.
  Proof.
    intro HF. induction HF as [|a args Ha HF IH]; intros qs dom H2 HA.
    - inversion H2; subst. exists [], [].
      split; [constructor|]. split; [constructor|]. split; [constructor|].
      destruct dom as [|d dom]; cbn in HA |- *; [reflexivity|discriminate].
    - inversion H2 as [|a' q args' qs' Hq H2' E1 E2]; subst.
      destruct dom as [|d dom]; [cbn in HA; discriminate|].
      cbn [Proofs.lit_bridge_b3.lb3_args map] in HA.
      destruct (KQ (kb_syms_of CQ ++ lentQ L) q) as [s1|] eqn:Es1; [|discriminate].
      apply andb_true_iff in HA as [Hb HA].
      apply bt_srt_eqb_true in Hb. subst s1.
      destruct (Ha q _ L HL Hq Es1) as (l & s' & L1 & Hbq & HLP & HL1 & Ht & HK1).
      cbn in Ht. injection Ht as <-.
      destruct (IH qs' dom H2' HA) as (ls & L2 & Hbs & HLPs & HL2 & HA2).
      exists (l :: ls), (L1 ++ L2).
      split; [constructor; assumption|].
      split; [constructor; [apply bt_LP_sym; exact HLP|exact HLPs]|].
      split; [apply Forall_app; split; assumption|].
      cbn [Proofs.lit_bridge_b3.lb3_args map].
      assert (HK1' : KP (kb_syms_of CP ++ lentP (L1 ++ L2)) a = Some (inl d)).
      { eapply Proofs.lit_bridge_b3.lb3_KSm; [|exact HK1].
        apply Proofs.lit_bridge_b3.lb3_ext_incl. apply incl_appl, incl_refl. }
      rewrite HK1'. rewrite bt_srt_eqb_refl. cbn [andb].
      eapply Proofs.lit_bridge_b3.lb3_args_mono; [| |exact HA2].
      + apply Forall_forall. intros x _. apply Proofs.lit_bridge_b3.lb3_KS_mono.
      + apply Proofs.lit_bridge_b3.lb3_ext_incl. apply incl_appr, incl_refl.
  Qed.

  Lemma bt_case_sym f args : Forall bt_P args -> bt_P (t_sym f args).
  Proof.
    intros HF q s L HL Hth HK.
    destruct (bt_th_sym f args q Hth) as (qs & -> & H2).
    rewrite Proofs.lit_bridge_b3.lb3_KS_sym in HK.
    rewrite bt_lent_skip in HK by bt_nobj.
    rewrite Proofs.sort_with_check_agree.swc_lk_sym in HK.
    match type of HK with context [Spec.base_sig.sym_lookup ?a ?b ?c ?d ?e] =>
      destruct (Spec.base_sig.sym_lookup a b c d e) as [[dom cod]|] eqn:Ef end;
      cbn [option_map fst snd] in HK; [|discriminate].
    match type of HK with context [if ?b then _ else _] => destruct b eqn:EA end;
      [|discriminate].
    injection HK as <-.
    destruct (bt_args L HL args HF qs dom H2 EA) as (ls & L' & Hbs & HLPs & HL' & HA').
    assert (HKs : KP (kb_syms_of CP ++ lentP L') (t_sym f args) = Some (inl cod)).
    { rewrite Proofs.lit_bridge_b3.lb3_KS_sym.
      rewrite bt_lent_skip by bt_nobj.
      rewrite Proofs.sort_with_check_agree.swc_lk_sym.
      rewrite <- Hsig, Ef. cbn [option_map fst snd]. rewrite HA'. reflexivity. }
    exists (t_sym f ls), (inl cod), L'. split.
    { unfold back. rewrite bt_back_sym.
      rewrite (bt_back_go_of_F2 V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb qs ls Hbs).
      reflexivity. }
    split.
    { apply bt_LP_sym. exact (bt_LP_cong_sym f args ls _ HLPs (bt_sortP_intro _ _ _ HL' HKs)). }
    split; [exact HL'|]. split; [reflexivity|exact HKs].
  Qed.

  Lemma bt_main p : bt_P p.
  Proof.
    pose proof Proofs.base_term.term_induction_proof as W.
    unfold Spec.base_term.term_induction in W.
    apply (W V Ty Sym Fk2 Att2 Gen Sk Obj bt_P).
    - exact bt_case_var.
    - exact bt_case_sym.
    - exact bt_case_att.
    - exact bt_case_fk.
    - exact bt_case_gen.
    - exact bt_case_sk.
    - exact bt_case_obj.
  Qed.

  Lemma bt_final p q : th p = Some q ->
    sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec Q q q ->
    exists l, back q = Some l /\ LP l p.
  Proof.
    intros Hth HQ. unfold sbc2_litp in HQ.
    pose proof Proofs.lit_bridge.lit_provable_well_sorted_proof as W.
    unfold Spec.lit_bridge.lit_provable_well_sorted in W.
    apply W in HQ. destruct HQ as (_ & s & (L & HL & HK) & _).
    destruct (bt_main p q s L HL Hth HK) as (l & _ & _ & Hb & HLP & _).
    exists l. split; assumption.
  Qed.
End Main.

(* the converse of r1_gen_back: an I-generator's P-image *)
Lemma bt_gen_fwd {Gen E1 E2 : Type} (Gd : forall x y : Gen, {x = y} + {x <> y})
    (f : E1 -> option E2) (L1 : list (Gen * E1)) (L2 : list (Gen * E2)) :
  Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) L1 L2 ->
  forall g e, sbc_lookup Gd g L1 = Some e ->
  exists e', assoc_lookup Gd g L2 = Some e' /\ f e = Some e'.
Proof.
  intro HF.
  induction HF as [|[g1 e1] [g2 e2] L1' L2' [Hf Hm] _ IH]; intros g e H;
    cbn in H; [discriminate|].
  cbn in Hf, Hm. subst g2. cbn.
  destruct (Gd g g1) as [->|n].
  - injection H as <-. exists e2. split; [reflexivity | exact Hm].
  - exact (IH g e H).
Qed.

(* ---------------- the piece ---------------- *)

Theorem sbc4_back_theta_proof : Proofs.sigma_by_chase_iface4.sbc4_back_theta.
Proof.
  unfold Proofs.sigma_by_chase_iface4.sbc4_back_theta.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t Hok.
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_ok in Hok.
  destruct Hok as [Hpre _].
  unfold Proofs.sigma_by_chase_iface2.sbc2_stage_pre in Hpre. cbv zeta in Hpre.
  destruct Hpre as [Hhyps [HC [_ [Hshape [Hsat _]]]]].
  unfold Proofs.sigma_by_chase_iface.sbc_hyps in Hhyps. cbv zeta in Hhyps.
  destruct Hhyps as (_ & _ & _ & _ & _ & Hsrc & _ & _ & _ & Hichk & _ & Hsig).
  unfold Proofs.sigma_by_chase_iface2.sbc2_shape in Hshape. cbv zeta in Hshape.
  destruct Hshape as (HQsch & Hgens & Hsks & _ & _ & Hsks6 & _ & _ & Hdom).
  destruct Hsat as (HschQ & HinstQ & _).
  destruct (Proofs.sigma_by_chase_step_sig_pres.sbc_step_sig_pres_proof
    V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec o_s d_s fuel_s M I out Hsig) as [Hsp Hdst].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I _) Hsp)
    as (_ & _ & Hfa & _).
  pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
    En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec I) Hichk)
    as Hwf.
  destruct Hwf as (_ & _ & Hens & _).
  pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) (inst_sch (chi_pres J))) HschQ) as HswfQ.
  pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type G S Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec (sbc_sum_eq_dec En1_eq_dec En2_eq_dec) Sym_eq_dec
    (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
    (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec (chi_pres J)) HinstQ)
    as HiwfQ.
  assert (HtsC : sch_ts C = sch_ts (map_dst M)).
  { unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)));
      [|discriminate].
    injection HC as <-. reflexivity. }
  assert (HattsC : sch_atts C =
    map (fun p => (@inl Att1 Att2 (fst p), (@inl En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_src M))
    ++ map (fun p => (@inr Att1 Att2 (fst p), (@inr En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_dst M))).
  { unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)));
      [|discriminate].
    injection HC as <-. reflexivity. }
  assert (Hts : sch_ts (inst_sch (chi_pres J)) = sch_ts (inst_sch (sgt_out_pres out))).
  { rewrite HQsch, Hdst. exact HtsC. }
  intros p q Hth HLQ.
  refine (bt_final java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec M I igb isb (chi_pres J) (sgt_out_pres out) t
    _ _ _ _ _ _ _ _ _ _ p q Hth HLQ).
  - (* Hgen *)
    intros g e Hin. destruct (Hgens g e Hin) as (u & Hu & _ & p0 & Hb & HLP).
    exists u, p0. split; [exact Hu|split; assumption].
  - (* Hsk *)
    intros s0 ty Hin. destruct (Hsks s0 ty Hin) as (s' & Hs' & _ & p0 & Hp & HLP).
    exists s', p0. split; [exact Hs'|split; assumption].
  - (* Hdom *)
    exact Hdom.
  - (* Hsig *)
    change (Spec.base_typeside.ts_sig (sch_ts (inst_sch (chi_pres J)))
            = Spec.base_typeside.ts_sig (sch_ts (inst_sch (sgt_out_pres out)))).
    rewrite Hts. reflexivity.
  - (* Hfk *)
    intros k x0 y Hl.
    change (col_fks (inst_collage (chi_pres J))) with (sch_fks (inst_sch (chi_pres J))) in Hl.
    rewrite HQsch in Hl.
    destruct (Proofs.sigma_by_chase_sub_read_r1.r1_schema_fks En1_eq_dec M C HC) as (links & El & Hf).
    rewrite Hf in Hl.
    rewrite Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Hl.
    rewrite (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_none
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
      (@sbcf_src En1 Fk1 Fk2)
      (fun v : En1 * En1 => (@inl En1 En2 (fst v), @inl En1 En2 (snd v)))
      (sbcf_dst k) (sch_fks (map_src M))) in Hl.
    2:{ intros a0 E. discriminate. }
    rewrite Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Hl.
    pose proof (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_some
      (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) Fk2_eq_dec
      (@sbcf_dst En1 Fk1 Fk2)
      (fun v : En2 * En2 => (@inr En1 En2 (fst v), @inr En1 En2 (snd v)))
      (fun a b E => ltac:(injection E as E; exact E)) k
      (sch_fks (map_dst M))) as H1.
    cbn beta in H1. rewrite H1 in Hl.
    destruct (assoc_lookup Fk2_eq_dec k (sch_fks (map_dst M))) as [[a b]|] eqn:Ek;
      cbn [option_map fst snd] in Hl.
    + injection Hl as <- <-. exists a, b. split; [reflexivity|split; [reflexivity|]].
      change (col_fks (inst_collage (sgt_out_pres out)))
        with (sch_fks (inst_sch (sgt_out_pres out))).
      rewrite Hdst. exact Ek.
    + exfalso. apply Proofs.sigma_by_chase_sub_read_r1.r1_assoc_in in Hl.
      destruct (Proofs.sigma_by_chase_sub_read_r1.r1_links_keys En1_eq_dec M _ _ El _ _ Hl)
        as (e & E). discriminate E.
  - (* Hatt *)
    intros a x0 ty Hl.
    change (col_atts (inst_collage (chi_pres J))) with (sch_atts (inst_sch (chi_pres J))) in Hl.
    rewrite HQsch, HattsC in Hl.
    rewrite Proofs.sigma_by_chase_sub_read_r1.r1_assoc_app in Hl.
    rewrite (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_none
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec)
      (@inl Att1 Att2)
      (fun v : En1 * Ty => (@inl En1 En2 (fst v), snd v))
      (inr a) (sch_atts (map_src M))) in Hl.
    2:{ intros a0 E. discriminate. }
    pose proof (Proofs.sigma_by_chase_sub_read_r1.r1_assoc_map_some
      (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) Att2_eq_dec
      (@inr Att1 Att2)
      (fun v : En2 * Ty => (@inr En1 En2 (fst v), snd v))
      (fun a b E => ltac:(injection E as E; exact E)) a
      (sch_atts (map_dst M))) as H1.
    cbn beta in H1. rewrite H1 in Hl.
    destruct (assoc_lookup Att2_eq_dec a (sch_atts (map_dst M))) as [[e ty']|] eqn:Ea;
      cbn [option_map fst snd] in Hl; [|discriminate].
    injection Hl as <- <-. exists e. split; [reflexivity|].
    change (col_atts (inst_collage (sgt_out_pres out)))
      with (sch_atts (inst_sch (sgt_out_pres out))).
    rewrite Hdst. exact Ea.
  - (* Hlink *)
    intros g e Hl.
    destruct (bt_gen_fwd Gen_eq_dec (map_en_img En1_eq_dec M) _ _ Hfa g e Hl)
      as (e2 & HPg & Hm).
    pose proof (Hens g e (Proofs.sigma_by_chase_sub_read_r1.r1_sbc_lookup_in _ _ _ _ Hl))
      as Hin'.
    rewrite Hsrc in Hin'.
    exists e2. split.
    + change (col_fks (inst_collage (chi_pres J))) with (sch_fks (inst_sch (chi_pres J))).
      rewrite HQsch.
      exact (Proofs.sigma_by_chase_sub_read_r1.r1_C_link En1_eq_dec Fk1_eq_dec Fk2_eq_dec
        M C HC e e2 Hin' Hm).
    + change (col_gens (inst_collage (sgt_out_pres out)))
        with ([] ++ inst_gens (sgt_out_pres out)).
      exact HPg.
  - (* Hobj *)
    intros o0 ty Hin.
    destruct (Proofs.sort_with_check_agree.swc_inst_objs java_tys obj_test
      (chi_pres J) (o0, ty) HswfQ HiwfQ Hin) as (c & Hm & Ho & Hs).
    cbn [fst snd] in Hm, Ho, Hs.
    econstructor; [exact Hm|exact Ho|].
    change (In ty (Spec.base_sig.sig_sorts
      (Spec.base_typeside.ts_sig (sch_ts (inst_sch (sgt_out_pres out)))))).
    rewrite <- Hts. exact Hs.
  - (* Hlok *)
    intros p0 H0.
    pose proof Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof as W.
    unfold Spec.lit_bridge.lit_bridge_lit_ok_iff in W.
    apply (proj2 (W V Ty En2 Sym Fk2 Att2 Obj Cls java_tys obj_test Ty_eq_dec
      (inst_sch (sgt_out_pres out)) p0)).
    rewrite <- Hts.
    exact (proj1 (W V Ty (En1 + En2)%type Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)%type Obj Cls
      java_tys obj_test Ty_eq_dec (inst_sch (chi_pres J)) p0) H0).
  - (* Hsks *)
    intros s' ty Hl.
    change (col_sks (inst_collage (chi_pres J))) with ([] ++ inst_sks (chi_pres J)) in Hl.
    apply Proofs.sigma_by_chase_sub_read_r1.r1_assoc_in in Hl. cbn [app] in Hl.
    destruct (Hsks6 s' ty Hl) as (p0 & Hp & Hs & _).
    exists p0. split; [exact Hp|exact Hs].
Qed.

Print Assumptions sbc4_back_theta_proof.

