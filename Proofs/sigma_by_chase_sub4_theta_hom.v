(* Proof of Proofs.sigma_by_chase_iface4.sbc4_theta_hom (piece sigma-by-chase).
   Route: the generic transfer Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_main
   instantiated with
     th1  = P's collage theory with the literal list L of the LP witness
            (P = sgt_out_pres out),
     th2  = J's collage theory (Q = chi_pres J),
     lok  = literals accepted on Q's schema,
     eb   = inr (an entity of T is the entity inr of the one schema),
     back = theta.
   The local facts HD HS HAX HSYM HATT HFK HSUB are proved below. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise Spec.base_decide_free.
From CqlCoq Require Proofs.sigma_by_chase_iface4 Proofs.base_mapping_check
  Proofs.sigma_tables Proofs.sigma_pres
  Spec.base_mapping_check
  Proofs.sigma_by_chase_sub4_theta_hom_tr Proofs.sigma_by_chase_sub4_theta_hom_cong
  Proofs.lit_bridge Proofs.lit_bridge_b3 Spec.base_translate.
From CqlCoq Require Import Spec.base_collage Spec.base_decide_cong Spec.base_sig.
From CqlCoq Require Proofs.sigma_by_chase_sub4_theta_hom_hs
  Proofs.map_trans_respects_tables Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_onto
  Proofs.base_schema_check Proofs.base_instance_check
  Proofs.base_decide_completion Proofs.sigma_by_chase_sub_read_r2.
Set Warnings "-register-all,-notation-for-abbreviation".

Local Notation EqDec X := (forall x y : X, {x = y} + {x <> y}).

(* ---------------- theta, one constructor at a time ---------------- *)

Definition ti_go {V Ty Sym Fk Att Gen Sk G S Obj : Type}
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

Lemma ti_lookup_in {K X : Type} (d : EqDec K) k (l : list (K * X)) v :
  sbc_lookup d k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (d k k') as [<-|_].
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH H).
Qed.

Section ThetaEqs.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}.
  Variables (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj).
  Local Abbreviation th := (sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t).
  Local Abbreviation gi := (sbc2_ch_gimg Gen_eq_dec I t).
  Local Abbreviation si := (sbc2_ch_simg Sk_eq_dec t).
  Local Abbreviation go := (ti_go gi si).

  Lemma ti_th_sym f (args : list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) :
    th (t_sym f args) =
      option_map (t_sym f) (go (map (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)) args)).
  Proof. reflexivity. Qed.

  Lemma ti_go_F2 (qs : list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) ls :
    Forall2 (fun q l => th q = Some l) qs ls ->
    go (map (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)) qs) = Some ls.
  Proof.
    intro H. induction H as [|q l qs ls Hq _ IH]; [reflexivity|].
    cbn [map]. change (match th q, go (map sbc_lift_dst qs) with
      | Some a', Some r => Some (a' :: r) | _, _ => None end = Some (l :: ls)).
    rewrite Hq, IH. reflexivity.
  Qed.

  Lemma ti_go_inv (qs : list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) ls :
    go (map (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1)) qs) = Some ls ->
    Forall2 (fun q l => th q = Some l) qs ls.
  Proof.
    revert ls. induction qs as [|q qs IH]; intros ls H.
    - cbn in H. injection H as <-. constructor.
    - change (match th q, go (map sbc_lift_dst qs) with
        | Some a', Some r => Some (a' :: r) | _, _ => None end = Some ls) in H.
      destruct (th q) as [l|] eqn:Eq; [|discriminate].
      destruct (go (map sbc_lift_dst qs)) as [r|] eqn:Er; [|discriminate].
      injection H as <-. constructor; [exact Eq | exact (IH _ eq_refl)].
  Qed.

  Lemma ti_th_att a (u : term V Ty Sym Fk2 Att2 Gen Sk Obj) :
    th (t_att a u) = option_map (t_att (@inr Att1 Att2 a)) (th u).
  Proof. reflexivity. Qed.

  Lemma ti_th_fk k (u : term V Ty Sym Fk2 Att2 Gen Sk Obj) :
    th (t_fk k u) = option_map (t_fk (@sbcf_dst En1 Fk1 Fk2 k)) (th u).
  Proof. reflexivity. Qed.

  Lemma ti_th_gen g : th (t_gen g) = gi g.
  Proof. reflexivity. Qed.

  Lemma ti_th_sk s : th (t_sk s) = si s.
  Proof. reflexivity. Qed.
End ThetaEqs.

(* ---------------- the open part, as a closed proposition ----------------
   An equation of P (an equation of I translated along M) goes, through
   theta, to terms provably equal in Q = chi_pres J. This is the one case
   of HAX the transfer below does not prove itself; it is proved in
   Proofs.sigma_by_chase_sub4_theta_hom_inst. *)
Definition sbc4_theta_hom_inst_goal : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
         (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
         (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
         (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
         (G_eq_dec : EqDec G) (S_eq_dec : EqDec S)
         (x : V) (o_s : diverge_opts)
         (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
         (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
         (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                  (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel_s : nat)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
         (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
         (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
         (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
         (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
         (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                Gen Sk G S Obj),
    let En_eq_dec := sbc_sum_eq_dec En1_eq_dec En2_eq_dec in
    let Fk_eq_dec := sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec in
    let Att_eq_dec := sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec in
    let P := sgt_out_pres out in
    let Q := chi_pres J in
    let th := sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t in
    sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
      C eds0 igb isb J t ->
    forall L : list (Obj * Ty),
    Forall (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)) L ->
    forall q s, In q (inst_eqs P) ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_pointwise.with_lits
         (Spec.base_saturate_correct.col_theory (inst_collage P)) L) [] (ieq_lhs q)
      = Some s ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.sigma_pointwise.with_lits
         (Spec.base_saturate_correct.col_theory (inst_collage P)) L) [] (ieq_rhs q)
      = Some s ->
    exists l r, th (ieq_lhs q) = Some l /\ th (ieq_rhs q) = Some r /\
      Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
        (Spec.base_saturate_correct.col_theory (inst_collage Q))
        (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch Q)) [] l r.

Section Inst.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variables (V_eq_dec : EqDec V) (En1_eq_dec : EqDec En1) (Fk1_eq_dec : EqDec Fk1)
    (Att1_eq_dec : EqDec Att1) (Ty_eq_dec : EqDec Ty) (Sym_eq_dec : EqDec Sym)
    (En2_eq_dec : EqDec En2) (Fk2_eq_dec : EqDec Fk2) (Att2_eq_dec : EqDec Att2)
    (Gen_eq_dec : EqDec Gen) (Sk_eq_dec : EqDec Sk) (Obj_eq_dec : EqDec Obj)
    (G_eq_dec : EqDec G) (S_eq_dec : EqDec S).
  Variables (x : V) (o_s : diverge_opts)
    (d_in : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (d_co : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (nat * V) (nat * V) Obj)
    (d_po : sbc_dec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 (ch_g Gen V) (ch_s Sk V) Obj)
    (d_s : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
             (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
    (fuel_s : nat)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (out : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj)
    (C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj)
    (eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj))
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (J : ch_inst V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
    (t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
           Gen Sk G S Obj).

  Local Abbreviation En_eq_dec := (sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  Local Abbreviation Fk_eq_dec := (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation Att_eq_dec := (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  Local Abbreviation P := (sgt_out_pres out).
  Local Abbreviation Q := (chi_pres J).
  Local Abbreviation thP := (Spec.base_saturate_correct.col_theory (inst_collage P)).
  Local Abbreviation th2 := (Spec.base_saturate_correct.col_theory (inst_collage Q)).
  Local Abbreviation lokP := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch P)).
  Local Abbreviation lokQ := (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch Q)).
  Local Abbreviation th := (sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t).
  Local Abbreviation eb := (fun e : En2 => Some (@inr En1 En2 e)).

  Hypothesis Hok : sbc2_stage_ok java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out
    C eds0 igb isb J t.

  Variable L : list (Obj * Ty).
  Hypothesis HL : Forall lokP L.

  Local Abbreviation th1 := (Spec.sigma_pointwise.with_lits thP L).
  Local Abbreviation SO1 := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation SO2 := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation LS2 := (Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation LP2 := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation sb := (Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_sb
    Ty En2 (En1 + En2) eb).
  Local Abbreviation cb := (Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_cb
    V Ty En2 (En1 + En2) eb).
  Local Abbreviation rel := (Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_rel
    V Ty Sym Obj Fk2 Att2 Gen Sk
    (En1 + En2) (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S
    V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec th2 lokQ th).

  (* ---------------- facts read off the stage ---------------- *)

  Lemma ti_PT : inst_sch P = map_dst M.
  Proof using Hok.
    destruct Hok as [[Hh _] _]. unfold sbc_hyps in Hh. cbv zeta in Hh.
    destruct Hh as (_&_&_&_&_&_&_&_&_&_&_&Htab).
    destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _].
    exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp)).
  Qed.

  Lemma ti_QC : inst_sch Q = C.
  Proof using Hok.
    destruct Hok as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs. exact (proj1 Hs).
  Qed.

  Lemma ti_C : sch_ts C = sch_ts (map_dst M) /\
    (forall e2, In e2 (sch_ens (map_dst M)) -> In (@inr En1 En2 e2) (sch_ens C)).
  Proof using Hok.
    destruct Hok as [[_ [HC _]] _].
    unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err]; [|discriminate].
    injection HC as <-. split; [reflexivity|].
    cbn [sch_ens]. intros e2 He. apply in_or_app. right. apply in_map. exact He.
  Qed.

  Lemma ti_gen2 g e : In (g, e) (inst_gens I) ->
    exists u, tf_gen_img Gen_eq_dec t g = Some u /\
      SO2 th2 [] u = Some (inr (inl e)).
  Proof using Hok.
    intro Hin. destruct Hok as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs.
    destruct Hs as (_&H2&_).
    destruct (H2 g e Hin) as (u & Eu & Hu & _).
    exists u. split; [exact Eu | exact Hu].
  Qed.

  (* ---------------- HD: sorts carried over ---------------- *)

  Lemma ti_HD : forall s, In s (Spec.base_decide_free.kb_tys th1) ->
    exists s', sb s = Some s' /\ In s' (Spec.base_decide_free.kb_tys th2).
  Proof using Hok.
    intros s Hs.
    change (In s (kb_tys_of (inst_collage P))) in Hs.
    change (exists s', sb s = Some s' /\ In s' (kb_tys_of (inst_collage Q))).
    unfold kb_tys_of in Hs |- *.
    cbn [col_sig col_ens inst_collage sch_collage] in Hs |- *.
    rewrite ti_PT in Hs. rewrite ti_QC.
    destruct ti_C as [Hts Hens].
    rewrite in_app_iff, !in_map_iff in Hs.
    destruct Hs as [(ty & <- & Hty)|(e & <- & He)].
    - exists (inl ty). split; [reflexivity|].
      apply in_app_iff. left. apply in_map. rewrite Hts. exact Hty.
    - exists (inr (inr e)). split; [reflexivity|].
      apply in_app_iff. right. apply in_map. exact (Hens e He).
  Qed.

  (* ---------------- HS: sorts carried over ---------------- *)

  Local Ltac ti_get_sp HJ Hsk Hg Heqs :=
    let Hh := fresh "Hh" in let Htab := fresh "Htab" in let Hsp := fresh "Hsp" in
    let Hk := fresh "Hk" in pose proof Hok as Hk;
    destruct Hk as [[Hh _] _]; unfold sbc_hyps in Hh; cbv zeta in Hh;
    destruct Hh as (_&_&_&_&_&_&_&_&_&_&_&Htab);
    destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _];
    destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp) as (HJ & Hsk & Hg & Heqs).

  Local Ltac ti_get_wf Hsch Hts HwT HwM HwI :=
    let Hh := fresh "Hh" in let HchkT := fresh "HchkT" in
    let Hichk := fresh "Hichk" in let HchkM := fresh "HchkM" in
    let Hk := fresh "Hk" in pose proof Hok as Hk;
    destruct Hk as [[Hh _] _]; unfold sbc_hyps in Hh; cbv zeta in Hh;
    destruct Hh as (_&_&_&_&_&Hsch&Hts&_&HchkT&Hichk&HchkM&_);
    pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkT) as HwT;
    pose proof (proj1 (Proofs.base_mapping_check.map_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkM) as HwM;
    pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hichk) as HwI.

  Local Ltac ti_get_Q HwQ HiwQ :=
    let Hsat := fresh "Hsat" in let HchkQ := fresh "HchkQ" in
    let HichkQ := fresh "HichkQ" in
    let Hk := fresh "Hk" in pose proof Hok as Hk;
    destruct Hk as [[_ [_ [_ [_ [Hsat _]]]]] _];
    destruct Hsat as (HchkQ & HichkQ & _);
    pose proof (proj1 (Proofs.base_schema_check.sch_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkQ) as HwQ;
    pose proof (proj1 (Proofs.base_instance_check.inst_check_correct_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HichkQ) as HiwQ.

  Lemma ti_assoc_in {K X : Type} (d : EqDec K) k (l : list (K * X)) v :
    assoc_lookup d k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [discriminate|].
    destruct (d k k') as [<-|_].
    - intro H. injection H as <-. left. reflexivity.
    - intro H. right. exact (IH H).
  Qed.

  Lemma ti_assoc_ka {K X : Type} (d : EqDec K) k (l : list (K * X)) v :
    keys_agree l -> In (k, v) l -> assoc_lookup d k l = Some v.
  Proof.
    intros HK Hin.
    assert (Hex : exists v', assoc_lookup d k l = Some v').
    { clear HK. induction l as [|[k' v'] l IH]; cbn in *; [destruct Hin|].
      destruct (d k k') as [_|Hne]; [eexists; reflexivity|].
      destruct Hin as [Heq|Hin]; [injection Heq as -> _; congruence|].
      exact (IH Hin). }
    destruct Hex as [v' E]. rewrite E. f_equal.
    exact (HK k v' v (ti_assoc_in d k l v' E) Hin).
  Qed.

  Lemma ti_f2_gen (l1 : list (Gen * En1)) (l2 : list (Gen * En2)) g e2 :
    Forall2 (fun p p' => fst p' = fst p /\
      map_en_img En1_eq_dec M (snd p) = Some (snd p')) l1 l2 ->
    assoc_lookup Gen_eq_dec g l2 = Some e2 ->
    exists e1, sbc_lookup Gen_eq_dec g l1 = Some e1 /\
      map_en_img En1_eq_dec M e1 = Some e2.
  Proof.
    intro HF. induction HF as [|[g1 e1] [g2 e2'] l1 l2 [Hf Hm] _ IH];
      cbn; [discriminate|].
    cbn in Hf, Hm. subst g2.
    destruct (Gen_eq_dec g g1) as [_|_].
    - intro H. injection H as <-. exists e1. split; [reflexivity | exact Hm].
    - exact IH.
  Qed.

  Definition ti_sf (s : Ty + En2) : Ty + (En1 + En2) :=
    match s with inl ty => inl ty | inr e => inr (inr e) end.

  Lemma ti_sb s : sb s = Some (ti_sf s).
  Proof. destruct s; reflexivity. Qed.

  Local Abbreviation L2 :=
    (L ++ Proofs.map_trans_respects_tables.col_objs (inst_collage P)).
  Local Abbreviation KS1 := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec).
  Local Abbreviation KS2 := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation LK1 := (Spec.base_decide_cong.sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation LK2 := (Spec.base_decide_cong.sym_lookup Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2)
    (Att1 + Att2) G S Obj
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec).
  Local Abbreviation syms1 := (Spec.base_decide_free.kb_syms th1).
  Local Abbreviation syms2 :=
    (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th2 L2)).

  Lemma ti_L2 : Forall lokQ L2.
  Proof using Hok HL.
    assert (ETQ : sch_ts (inst_sch Q) = sch_ts (map_dst M)).
    { rewrite ti_QC. exact (proj1 ti_C). }
    apply Forall_app. split.
    - eapply Forall_impl; [|exact HL]. intros p Hp.
      refine (Proofs.sigma_pointwise_types_lpa.lok_ts java_tys obj_test
          (inst_sch P) (inst_sch Q) p _ Hp).
      rewrite ti_PT, ETQ. reflexivity.
    - apply Forall_forall. intros p Hp.
      pose proof ETQ as ETQ'.
      ti_get_sp HJ Hsk Hg Heqs.
      ti_get_wf Hsch Hts HwT HwM HwI.
      pose proof (Proofs.sigma_pointwise_types_onto.lok1_J (Vd := V_eq_dec)
        (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec) java_tys obj_test x M I P
        HwT Hts HwM HwI Hsch HJ Heqs p Hp) as H1.
      refine (Proofs.sigma_pointwise_types_lpa.lok_ts java_tys obj_test
          (inst_sch I) (inst_sch Q) p _ H1).
      rewrite Hsch, Hts. exact (eq_sym ETQ').
  Qed.

  Lemma ti_lift2 p s' c' :
    SO2 th2 [] p = Some s' -> KS2 syms2 c' p = Some s'.
  Proof.
    intro H.
    apply (Proofs.base_decide_completion.kcp_closed_sort
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ [] p s' H).
    intros h e E. cbn [Spec.sigma_pointwise.with_lits Spec.base_decide_free.kb_syms].
    rewrite Proofs.map_trans_respects_tables.lk_app. rewrite E. reflexivity.
  Qed.

  Lemma ti_hvar c c' : cb c = Some c' -> forall v s,
    KS1 syms1 c (t_var v) = Some s ->
    exists p, th (t_var v) = Some p /\ KS2 syms2 c' p = Some (ti_sf s).
  Proof.
    intros Hc v s H. exists (t_var v). split; [reflexivity|].
    revert c' Hc H. induction c as [|[y s0] c IH]; intros c' Hc H;
      cbn [kb_sort ctx_lookup] in H |- *; [discriminate|].
    cbn [Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_cb] in Hc.
    rewrite ti_sb in Hc.
    destruct (Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_cb V Ty En2 (En1 + En2) eb c)
      as [r|] eqn:Er; [|discriminate].
    injection Hc as <-. cbn [ctx_lookup].
    destruct (V_eq_dec v y) as [_|_].
    - injection H as <-. reflexivity.
    - exact (IH r eq_refl H).
  Qed.

  Lemma ti_hobj c c' : forall o ty s,
    KS1 syms1 c (t_obj o ty) = Some s ->
    exists p, th (t_obj o ty) = Some p /\ KS2 syms2 c' p = Some (ti_sf s).
  Proof.
    intros o ty s H. exists (t_obj o ty). split; [reflexivity|].
    apply Proofs.map_trans_respects_tables.ksort_obj_inv in H.
    unfold Spec.base_saturate_correct.col_theory in H.
    destruct (Proofs.sigma_pointwise_types_lpa.lkO_out _ _ _ _ _ H) as [Es Hin].
    injection Es as ->.
    apply Proofs.map_trans_respects_tables.ksort_obj_intro.
    unfold Spec.base_saturate_correct.col_theory.
    apply Proofs.sigma_pointwise_types_lpa.lkO_in.
    apply in_or_app. destruct Hin as [Hin|Hin]; [right; exact Hin | left; exact Hin].
  Qed.

  Lemma ti_hgen c c' : forall g s,
    KS1 syms1 c (t_gen g) = Some s ->
    exists p, th (t_gen g) = Some p /\ KS2 syms2 c' p = Some (ti_sf s).
  Proof using Hok.
    intros g s H.
    change (match LK1 (@h_gen _ _ _ _ _ _ _ g) syms1 with Some ([], r) => Some r | _ => None end
      = Some s) in H.
    destruct (LK1 (@h_gen _ _ _ _ _ _ _ g) syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
    injection H as <-.
    rewrite Proofs.sigma_pointwise_types_lpa.lkX in E by (intros ? ? Hh; discriminate Hh).
    unfold Spec.base_saturate_correct.col_theory in E.
    rewrite Proofs.sigma_pw_trans_sort.ks_gen in E.
    cbn [inst_collage col_gens sch_collage app] in E.
    destruct (assoc_lookup Gen_eq_dec g (inst_gens P)) as [e2|] eqn:Ea;
      [|discriminate].
    injection E as <-.
    pose proof ti_QC as HQC.
    destruct (ti_f2_gen (inst_gens I) (inst_gens P) g e2
      ltac:(ti_get_sp HJ Hsk Hg Heqs; exact Hg) Ea) as [e1 [El Hm]].
    destruct (ti_gen2 g e1 (ti_lookup_in Gen_eq_dec g _ e1 El)) as [u [Eu Su]].
    exists (t_fk (sbcf_link e1) u). split.
    { change (sbc2_ch_gimg Gen_eq_dec I t g = Some (t_fk (sbcf_link e1) u)).
      unfold sbc2_ch_gimg. rewrite El, Eu. reflexivity. }
    apply ti_lift2.
    assert (He : In e1 (sch_ens (map_src M))).
    { ti_get_wf Hsch Hts HwT HwM HwI.
      destruct HwI as (_ & _ & Hge & _).
      rewrite <- Hsch. exact (Hge g e1 (ti_lookup_in Gen_eq_dec g _ e1 El)). }
    assert (Hin : In (sbcf_link e1, (inl e1, inr e2)) (sch_fks C)).
    { pose proof Hok as Hk. destruct Hk as [[_ [HC _]] _].
      exact (Proofs.sigma_by_chase_sub_read_r2.rr_C_link En1_eq_dec M C e1 e2 HC He Hm). }
    ti_get_Q HwQ HiwQ.
    destruct HwQ as (_ & HKQ & _).
    rewrite HQC in HKQ.
    refine (Proofs.sigma_by_chase_sub_read_r2.rr_fk_sort V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec En_eq_dec
      (inst_collage Q) (sbcf_link e1) u (inl e1) (inr e2) _ _ Su).
    - cbn [inst_collage col_fks sch_collage]. rewrite HQC. exact HKQ.
    - cbn [inst_collage col_fks sch_collage]. rewrite HQC. exact Hin.
  Qed.

  Lemma ti_hsk c c' : forall k s,
    KS1 syms1 c (t_sk k) = Some s ->
    exists p, th (t_sk k) = Some p /\ KS2 syms2 c' p = Some (ti_sf s).
  Proof using Hok.
    intros k s H.
    change (match LK1 (@h_sk _ _ _ _ _ _ _ k) syms1 with Some ([], r) => Some r | _ => None end
      = Some s) in H.
    destruct (LK1 (@h_sk _ _ _ _ _ _ _ k) syms1) as [[[|s1 ss] r]|] eqn:E; try discriminate.
    injection H as <-.
    rewrite Proofs.sigma_pointwise_types_lpa.lkX in E by (intros ? ? Hh; discriminate Hh).
    unfold Spec.base_saturate_correct.col_theory in E.
    rewrite Proofs.sigma_pointwise_types_lpa.ks_sk in E.
    cbn [inst_collage col_sks sch_collage app] in E.
    destruct (assoc_lookup Sk_eq_dec k (inst_sks P)) as [ty|] eqn:Ea; [|discriminate].
    injection E as <-.
    apply ti_assoc_in in Ea.
    assert (Ea' : In (k, ty) (inst_sks I)).
    { ti_get_sp HJ Hsk Hg Heqs. rewrite <- Hsk. exact Ea. }
    pose proof Hok as Hk. destruct Hk as [[_ [_ [_ [Hs _]]]] _].
    unfold sbc2_shape in Hs. cbv zeta in Hs.
    destruct Hs as (_ & _ & H3 & _).
    destruct (H3 k ty Ea') as (k' & Ek & Hin & _).
    exists (t_sk k'). split.
    { change (sbc2_ch_simg Sk_eq_dec t k = Some (t_sk k')).
      unfold sbc2_ch_simg. rewrite Ek. reflexivity. }
    ti_get_Q HwQ HiwQ. destruct HiwQ as (_ & HKs & _).
    change (match LK2 (@h_sk _ _ _ _ _ _ _ k') syms2 with Some ([], r) => Some r | _ => None end
      = Some (@inl Ty (En1 + En2) ty)).
    rewrite Proofs.sigma_pointwise_types_lpa.lkX by (intros ? ? Hh; discriminate Hh).
    unfold Spec.base_saturate_correct.col_theory.
    rewrite Proofs.sigma_pointwise_types_lpa.ks_sk.
    cbn [inst_collage col_sks sch_collage app].
    rewrite (ti_assoc_ka S_eq_dec k' (inst_sks Q) ty HKs Hin). reflexivity.
  Qed.

  Lemma ti_sig : col_sig (inst_collage Q) = col_sig (inst_collage P).
  Proof using Hok.
    cbn [inst_collage col_sig sch_collage]. rewrite ti_QC, ti_PT.
    rewrite (proj1 ti_C). reflexivity.
  Qed.

  Lemma ti_hsym : forall f ss r,
    LK1 (@h_sym _ _ _ _ _ _ _ f) syms1 = Some (ss, r) ->
    LK2 (@h_sym _ _ _ _ _ _ _ f) syms2 = Some (map ti_sf ss, ti_sf r).
  Proof using Hok.
    intros f ss r E.
    rewrite Proofs.sigma_pointwise_types_lpa.lkX in E by (intros ? ? Hh; discriminate Hh).
    rewrite Proofs.sigma_pointwise_types_lpa.lkX by (intros ? ? Hh; discriminate Hh).
    unfold Spec.base_saturate_correct.col_theory in E |- *.
    rewrite Proofs.sigma_pointwise_types_lpa.lk_symI in E.
    rewrite Proofs.sigma_pointwise_types_lpa.lk_symI.
    rewrite ti_sig.
    destruct (assoc_lookup Sym_eq_dec f (sig_syms (col_sig (inst_collage P))))
      as [[d c0]|]; [|discriminate].
    injection E as <- <-. rewrite map_map. reflexivity.
  Qed.

  Lemma ti_atts_C : sch_atts C =
    map (fun p => (@inl Att1 Att2 (fst p), (@inl En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_src M))
    ++ map (fun p => (@inr Att1 Att2 (fst p), (@inr En1 En2 (fst (snd p)), snd (snd p))))
        (sch_atts (map_dst M)).
  Proof using Hok.
    pose proof Hok as Hk. destruct Hk as [[_ [HC _]] _].
    unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)));
      [|discriminate].
    injection HC as <-. reflexivity.
  Qed.

  Lemma ti_dstfk_C k a b : In (k, (a, b)) (sch_fks (map_dst M)) ->
    In (@sbcf_dst En1 Fk1 Fk2 k, (@inr En1 En2 a, @inr En1 En2 b)) (sch_fks C).
  Proof using Hok.
    intro Hin.
    pose proof Hok as Hk. destruct Hk as [[_ [HC _]] _].
    unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)));
      [|discriminate].
    injection HC as <-. cbn [sch_fks].
    apply in_or_app. right. apply in_or_app. left.
    exact (in_map (fun p => (@sbcf_dst En1 Fk1 Fk2 (fst p),
                        (@inr En1 En2 (fst (snd p)), @inr En1 En2 (snd (snd p)))))
                  _ (k, (a, b)) Hin).
  Qed.

  Lemma ti_hatt : forall a s0 r,
    LK1 (@h_att _ _ _ _ _ _ _ a) syms1 = Some ([s0], r) ->
    LK2 (@h_att _ _ _ _ _ _ _ (@inr Att1 Att2 a)) syms2 = Some ([ti_sf s0], ti_sf r).
  Proof using Hok.
    intros a s0 r E.
    rewrite Proofs.sigma_pointwise_types_lpa.lkX in E by (intros ? ? Hh; discriminate Hh).
    rewrite Proofs.sigma_pointwise_types_lpa.lkX by (intros ? ? Hh; discriminate Hh).
    unfold Spec.base_saturate_correct.col_theory in E |- *.
    rewrite Proofs.sigma_pointwise_types_lpa.lk_attI in E.
    rewrite Proofs.sigma_pointwise_types_lpa.lk_attI.
    cbn [inst_collage col_atts sch_collage] in E |- *.
    rewrite ti_PT in E.
    destruct (assoc_lookup Att2_eq_dec a (sch_atts (map_dst M))) as [[e ty]|] eqn:Ea;
      [|discriminate].
    injection E as <- <-.
    apply ti_assoc_in in Ea.
    ti_get_Q HwQ HiwQ. destruct HwQ as (_ & _ & HKA & _).
    rewrite ti_QC in HKA |- *.
    rewrite (ti_assoc_ka Att_eq_dec (@inr Att1 Att2 a) (sch_atts C)
      (@inr En1 En2 e, ty) HKA).
    - reflexivity.
    - rewrite ti_atts_C. apply in_or_app. right.
      exact (in_map (fun p => (@inr Att1 Att2 (fst p), (@inr En1 En2 (fst (snd p)), snd (snd p))))
               _ (a, (e, ty)) Ea).
  Qed.

  Lemma ti_hfk : forall k s0 r,
    LK1 (@h_fk _ _ _ _ _ _ _ k) syms1 = Some ([s0], r) ->
    LK2 (@h_fk _ _ _ _ _ _ _ (@sbcf_dst En1 Fk1 Fk2 k)) syms2 = Some ([ti_sf s0], ti_sf r).
  Proof using Hok.
    intros k s0 r E.
    rewrite Proofs.sigma_pointwise_types_lpa.lkX in E by (intros ? ? Hh; discriminate Hh).
    rewrite Proofs.sigma_pointwise_types_lpa.lkX by (intros ? ? Hh; discriminate Hh).
    unfold Spec.base_saturate_correct.col_theory in E |- *.
    rewrite Proofs.sigma_pw_trans_sort.ks_fk in E.
    rewrite Proofs.sigma_pw_trans_sort.ks_fk.
    cbn [inst_collage col_fks sch_collage] in E |- *.
    rewrite ti_PT in E.
    destruct (assoc_lookup Fk2_eq_dec k (sch_fks (map_dst M))) as [[a b]|] eqn:Ea;
      [|discriminate].
    injection E as <- <-.
    apply ti_assoc_in in Ea.
    ti_get_Q HwQ HiwQ. destruct HwQ as (_ & HKF & _).
    rewrite ti_QC in HKF |- *.
    rewrite (ti_assoc_ka Fk_eq_dec (@sbcf_dst En1 Fk1 Fk2 k) (sch_fks C)
      (@inr En1 En2 a, @inr En1 En2 b) HKF (ti_dstfk_C k a b Ea)).
    reflexivity.
  Qed.

  Lemma ti_HSc c c' tm s : cb c = Some c' -> SO1 th1 c tm = Some s ->
    exists p, th tm = Some p /\ KS2 syms2 c' p = Some (ti_sf s).
  Proof using Hok.
    intros Hc Hs.
    exact (Proofs.sigma_by_chase_sub4_theta_hom_hs.hs_main
      V Ty Sym Obj En2 Fk2 Att2 Gen Sk (En1 + En2) (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S
      V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
      ti_sf (@inr Att1 Att2) (@sbcf_dst En1 Fk1 Fk2) th syms1 syms2 c c'
      (ti_hvar c c' Hc) (ti_hgen c c') (ti_hsk c c') (ti_hobj c c')
      ti_hsym
      (fun f args ps H => f_equal (option_map (t_sym f)) (ti_go_F2 Gen_eq_dec Sk_eq_dec I t args ps H))
      ti_hatt
      (fun a u p H => f_equal (option_map (t_att (@inr Att1 Att2 a))) H)
      ti_hfk
      (fun k u p H => f_equal (option_map (t_fk (@sbcf_dst En1 Fk1 Fk2 k))) H)
      tm s Hs).
  Qed.

  Lemma ti_HS : forall c c' tm s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' -> SO1 th1 c tm = Some s ->
    exists p s', th tm = Some p /\ sb s = Some s' /\ LS2 th2 lokQ c' p s'.
  Proof using Hok HL.
    intros c c' tm s _ Hc Hs.
    destruct (ti_HSc c c' tm s Hc Hs) as [p [Ep Sp]].
    exists p, (ti_sf s). split; [exact Ep|]. split; [apply ti_sb|].
    exists L2. split; [exact ti_L2 | exact Sp].
  Qed.

  Lemma ti_decl c c' : Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    Spec.base_decide_sound.ctx_declared th2 c'.
  Proof.
    intros Hd Hc.
    eapply Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_cb_decl;
      [exact ti_HD | exact Hd | exact Hc].
  Qed.

  (* ---------------- HAX: the axioms of P's collage ---------------- *)

  Lemma ti_th_schlift (u : term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj) :
    th (col_sch_lift (Gen := Gen) (Sk := Sk) u) =
      Some (col_sch_lift (Gen := G) (Sk := S)
        (sbc_term_map (@sbcf_dst En1 Fk1 Fk2) (@inr Att1 Att2) u)).
  Proof.
    induction u as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - reflexivity.
    - cbn [col_sch_lift sbc_term_map]. rewrite ti_th_sym.
      rewrite (ti_go_F2 Gen_eq_dec Sk_eq_dec I t (map col_sch_lift args)
        (map (fun a => col_sch_lift (sbc_term_map (@sbcf_dst En1 Fk1 Fk2) (@inr Att1 Att2) a)) args)).
      + cbn. rewrite map_map. reflexivity.
      + induction IHa as [|a0 args0 Ha _ IH]; cbn [map]; constructor; [exact Ha | exact IH].
    - cbn [col_sch_lift sbc_term_map]. rewrite ti_th_att, IH. reflexivity.
    - cbn [col_sch_lift sbc_term_map]. rewrite ti_th_fk, IH. reflexivity.
    - destruct g.
    - destruct sk0.
    - reflexivity.
  Qed.

  Lemma ti_th_tslift (u : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj) :
    th (col_ts_lift (Fk := Fk2) (Att := Att2) (Gen := Gen) (Sk := Sk) u) =
      Some (col_ts_lift u).
  Proof.
    induction u as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind.
    - reflexivity.
    - cbn [col_ts_lift]. rewrite ti_th_sym.
      rewrite (ti_go_F2 Gen_eq_dec Sk_eq_dec I t (map col_ts_lift args)
        (map col_ts_lift args)).
      + reflexivity.
      + induction IHa as [|a0 args0 Ha _ IH]; cbn [map]; constructor; [exact Ha | exact IH].
    - destruct a.
    - destruct k.
    - destruct g.
    - destruct sk0.
    - reflexivity.
  Qed.

  Lemma ti_cb_ts (ctx : list (V * Ty)) :
    cb (ts_ctx_to_col (En := En2) ctx) = Some (ts_ctx_to_col ctx).
  Proof.
    induction ctx as [|[y ty] ctx IH]; [reflexivity|].
    unfold ts_ctx_to_col in *.
    cbn [Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_cb map fst snd].
    rewrite IH. reflexivity.
  Qed.

  Lemma ti_dsteq_C q : In q (sch_eqs (map_dst M)) ->
    In (Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
          (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_lhs q))
          (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_rhs q)))
       (sch_eqs C).
  Proof using Hok.
    intro Hin.
    pose proof Hok as Hk. destruct Hk as [[_ [HC _]] _].
    unfold sbc_schema in HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)));
      [|discriminate].
    injection HC as <-. cbn [sch_eqs].
    apply in_or_app. right.
    exact (in_map (fun q => Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
                         (sbc_lift_dst (sch_eq_lhs q)) (sbc_lift_dst (sch_eq_rhs q)))
                  _ q Hin).
  Qed.

  Hypothesis Hgoal : sbc4_theta_hom_inst_goal.

  (* The instance equations of P, from the closed goal above. *)
  Lemma ti_HAX_inst : forall q s, In q (inst_eqs P) ->
    SO1 th1 [] (ieq_lhs q) = Some s -> SO1 th1 [] (ieq_rhs q) = Some s ->
    rel [] (ieq_lhs q) (ieq_rhs q).
  Proof using Hok HL Hgoal.
    exact (Hgoal V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
      Hok L HL).
  Qed.

  Lemma ti_HAX : forall c l r s,
    In (c, l, r) (Spec.base_decide_free.kb_eqs th1) ->
    Spec.base_decide_sound.ctx_declared th1 c ->
    SO1 th1 c l = Some s -> SO1 th1 c r = Some s ->
    forall c', cb c = Some c' -> rel c' l r.
  Proof using Hok HL Hgoal.
    intros c l r s Hin Hd Hl Hr c' Hc.
    pose proof (ti_decl c c' Hd Hc) as Hdecl.
    change (In (c, l, r) (map col_eq_to_kb (col_eqs (inst_collage P)))) in Hin.
    cbn [inst_collage col_eqs sch_collage] in Hin. rewrite ti_PT in Hin.
    apply in_map_iff in Hin as (e & Ee & He).
    rewrite !in_app_iff in He.
    destruct He as [[He|He]|He]; apply in_map_iff in He as (q & <- & Hq);
      cbn [col_eq_to_kb sch_eq_to_col ts_eq_to_col inst_eq_to_col
           ceq_ctx ceq_lhs ceq_rhs] in Ee;
      injection Ee as <- <- <-.
    - cbn in Hc. injection Hc as <-.
      destruct (ti_HSc [(sch_eq_var q, inr (sch_eq_en q))]
        [(sch_eq_var q, @inr Ty (En1 + En2) (@inr En1 En2 (sch_eq_en q)))]
        _ s eq_refl Hl) as [l' [El Sl]].
      destruct (ti_HSc [(sch_eq_var q, inr (sch_eq_en q))]
        [(sch_eq_var q, @inr Ty (En1 + En2) (@inr En1 En2 (sch_eq_en q)))]
        _ s eq_refl Hr) as [r' [Er Sr]].
      exists l', r'. split; [exact El|]. split; [exact Er|].
      exists L2. split; [exact ti_L2|].
      eapply Spec.base_decide_sound.pv_ax; [|exact Hdecl|exact Sl|exact Sr].
      rewrite ti_th_schlift in El. injection El as <-.
      rewrite ti_th_schlift in Er. injection Er as <-.
      unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory,
        col_to_kb.
      cbn [Spec.base_decide_free.kb_eqs].
      cbn [inst_collage col_eqs sch_collage]. rewrite ti_QC.
      apply in_map_iff.
      exists (sch_eq_to_col (Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
          (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_lhs q))
          (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_rhs q)))).
      split; [reflexivity|].
      apply in_or_app. left. apply in_or_app. left. apply in_map.
      exact (ti_dsteq_C q Hq).
    - rewrite ti_cb_ts in Hc. injection Hc as <-.
      destruct (ti_HSc _ _ _ s (ti_cb_ts _) Hl) as [l' [El Sl]].
      destruct (ti_HSc _ _ _ s (ti_cb_ts _) Hr) as [r' [Er Sr]].
      exists l', r'. split; [exact El|]. split; [exact Er|].
      exists L2. split; [exact ti_L2|].
      eapply Spec.base_decide_sound.pv_ax; [|exact Hdecl|exact Sl|exact Sr].
      rewrite ti_th_tslift in El. injection El as <-.
      rewrite ti_th_tslift in Er. injection Er as <-.
      unfold Spec.sigma_pointwise.with_lits, Spec.base_saturate_correct.col_theory,
        col_to_kb.
      cbn [Spec.base_decide_free.kb_eqs].
      cbn [inst_collage col_eqs sch_collage]. rewrite ti_QC, (proj1 ti_C).
      apply in_map_iff.
      exists (ts_eq_to_col q). split; [reflexivity|].
      apply in_or_app. left. apply in_or_app. right. apply in_map. exact Hq.
    - cbn in Hc. injection Hc as <-.
      exact (ti_HAX_inst q s Hq Hl Hr).
  Qed.

  Lemma ti_rel_F2 c' ts us : Forall2 (rel c') ts us ->
    exists ls rs, Forall2 (fun q l => th q = Some l) ts ls /\
      Forall2 (fun q l => th q = Some l) us rs /\ Forall2 (LP2 th2 lokQ c') ls rs.
  Proof.
    intro H. induction H as [|t1 u1 ts us [l [r [El [Er HLP]]]] _ [ls [rs [H1 [H2 H3]]]]].
    - exists [], []. split; [constructor|]. split; constructor.
    - exists (l :: ls), (r :: rs). split; [constructor; assumption|].
      split; constructor; assumption.
  Qed.

  Lemma ti_HSYM : forall c c' f ts us s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c (t_sym f ts) = Some s ->
    SO1 th1 c (t_sym f us) = Some s ->
    Forall2 (rel c') ts us ->
    rel c' (t_sym f ts) (t_sym f us).
  Proof.
    intros c c' f ts us s Hd Hc Hs1 _ HF.
    destruct (ti_HS c c' (t_sym f ts) s Hd Hc Hs1) as [p [s' [Ep [_ Hls]]]].
    destruct (ti_rel_F2 c' ts us HF) as [ls [rs [H1 [H2 H3]]]].
    rewrite ti_th_sym, (ti_go_F2 _ _ _ _ _ _ H1) in Ep. cbn in Ep. injection Ep as <-.
    exists (t_sym f ls), (t_sym f rs).
    rewrite !ti_th_sym, (ti_go_F2 _ _ _ _ _ _ H1), (ti_go_F2 _ _ _ _ _ _ H2).
    split; [reflexivity|]. split; [reflexivity|].
    exact (Proofs.lit_bridge.lit_provable_cong_sym_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
      Obj_eq_dec En_eq_dec th2 lokQ c' f ls rs s' (ti_decl c c' Hd Hc) H3 Hls).
  Qed.

  Lemma ti_HATT : forall c c' a u u' s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c (t_att a u) = Some s ->
    SO1 th1 c (t_att a u') = Some s ->
    rel c' u u' -> rel c' (t_att a u) (t_att a u').
  Proof.
    intros c c' a u u' s Hd Hc Hs1 _ [l [r [El [Er HLP]]]].
    destruct (ti_HS c c' (t_att a u) s Hd Hc Hs1) as [p [s' [Ep [_ Hls]]]].
    rewrite ti_th_att, El in Ep. cbn in Ep. injection Ep as <-.
    exists (t_att (inr a) l), (t_att (inr a) r). rewrite !ti_th_att, El, Er.
    split; [reflexivity|]. split; [reflexivity|].
    exact (Proofs.lit_bridge.lit_provable_cong_att_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
      Obj_eq_dec En_eq_dec th2 lokQ c' (inr a) l r s' HLP Hls).
  Qed.

  Lemma ti_HFK : forall c c' k u u' s,
    Spec.base_decide_sound.ctx_declared th1 c -> cb c = Some c' ->
    SO1 th1 c (t_fk k u) = Some s ->
    SO1 th1 c (t_fk k u') = Some s ->
    rel c' u u' -> rel c' (t_fk k u) (t_fk k u').
  Proof.
    intros c c' k u u' s Hd Hc Hs1 _ [l [r [El [Er HLP]]]].
    destruct (ti_HS c c' (t_fk k u) s Hd Hc Hs1) as [p [s' [Ep [_ Hls]]]].
    rewrite ti_th_fk, El in Ep. cbn in Ep. injection Ep as <-.
    exists (t_fk (sbcf_dst k) l), (t_fk (sbcf_dst k) r). rewrite !ti_th_fk, El, Er.
    split; [reflexivity|]. split; [reflexivity|].
    exact (Proofs.lit_bridge.lit_provable_cong_fk_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
      Obj_eq_dec En_eq_dec th2 lokQ c' (sbcf_dst k) l r s' HLP Hls).
  Qed.

  (* ---------------- HSUB: theta commutes with substitution ---------------- *)

  Lemma ti_HSUB : forall theta tm s sg sg' p,
    SO1 th1 theta tm = Some s ->
    (forall y s0, SO1 th1 theta (t_var y) = Some s0 ->
       th (sg y) = Some (sg' y)) ->
    th tm = Some p ->
    th (Spec.base_decide_sound.tm_subst sg tm) =
      Some (Spec.base_decide_sound.tm_subst sg' p).
  Proof using Hok.
    intros theta tm.
    induction tm as [y|f args IHa|a u IH|k u IH|g|sk0|o ty]
      using Proofs.lit_bridge_b3.lb3_term_ind; intros s sg sg' p Hs Hv Hb.
    - cbn in Hb. injection Hb as <-. exact (Hv y s Hs).
    - rewrite ti_th_sym in Hb.
      destruct (ti_go _ _ (map _ args)) as [ls|] eqn:Eg; [|discriminate].
      cbn in Hb. injection Hb as <-. apply ti_go_inv in Eg.
      unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_sym in Hs.
      rewrite !Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_tm_subst_sym, ti_th_sym.
      assert (HF : Forall2 (fun q l => th q = Some l)
        (map (Spec.base_decide_sound.tm_subst sg) args)
        (map (Spec.base_decide_sound.tm_subst sg') ls)).
      { revert IHa Hs. induction Eg as [|q l qs ls' Hq _ IHE]; intros IHa Hs;
          [constructor|].
        inversion IHa as [|? ? IHq IHa']; subst.
        inversion Hs as [|? ? [s1 Hs1] Hs']; subst.
        cbn [map]. constructor; [exact (IHq s1 sg sg' l Hs1 Hv Hq) | exact (IHE IHa' Hs')]. }
      rewrite (ti_go_F2 _ _ _ _ _ _ HF). reflexivity.
    - unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_att in Hs as [s1 Hs1].
      rewrite ti_th_att in Hb.
      destruct (th u) as [pu|] eqn:Eu; cbn in Hb; [|discriminate].
      injection Hb as <-.
      cbn [Spec.base_decide_sound.tm_subst].
      rewrite ti_th_att, (IH s1 sg sg' pu Hs1 Hv ltac:(first [exact Eu | reflexivity])). reflexivity.
    - unfold Spec.base_decide_sound.sort_of in Hs.
      apply Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_KS_fk in Hs as [s1 Hs1].
      rewrite ti_th_fk in Hb.
      destruct (th u) as [pu|] eqn:Eu; cbn in Hb; [|discriminate].
      injection Hb as <-.
      cbn [Spec.base_decide_sound.tm_subst].
      rewrite ti_th_fk, (IH s1 sg sg' pu Hs1 Hv ltac:(first [exact Eu | reflexivity])). reflexivity.
    - cbn [Spec.base_decide_sound.tm_subst]. rewrite Hb.
      rewrite ti_th_gen in Hb. unfold sbc2_ch_gimg in Hb.
      destruct (sbc_lookup Gen_eq_dec g (inst_gens I)) as [e|] eqn:E1; [|discriminate].
      destruct (tf_gen_img Gen_eq_dec t g) as [u|] eqn:E2; [|discriminate].
      injection Hb as <-.
      destruct (ti_gen2 g e (ti_lookup_in _ _ _ _ E1)) as (u0 & Eu0 & Hu0).
      rewrite E2 in Eu0. injection Eu0 as <-.
      cbn [Spec.base_decide_sound.tm_subst].
      unfold Spec.base_decide_sound.sort_of in Hu0.
      rewrite (Proofs.sigma_by_chase_sub4_theta_hom_cong.tc_closed _ _ _ _ _ _ _ _ _
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
        Obj_eq_dec En_eq_dec _ sg' u _ Hu0).
      reflexivity.
    - cbn [Spec.base_decide_sound.tm_subst]. rewrite Hb.
      rewrite ti_th_sk in Hb. unfold sbc2_ch_simg in Hb.
      destruct (sbc_ch_sn Sk_eq_dec t sk0) as [s'|]; [|discriminate].
      injection Hb as <-. reflexivity.
    - cbn in Hb. injection Hb as <-. reflexivity.
  Qed.

  Lemma ti_main : forall l r,
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec th1 [] l r ->
    rel [] l r.
  Proof using Hok HL Hgoal.
    intros l r H.
    exact (Proofs.sigma_by_chase_sub4_theta_hom_tr.sth_main
      V Ty Sym Obj En2 Fk2 Att2 Gen Sk
      (En1 + En2) (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S
      V_eq_dec Ty_eq_dec Sym_eq_dec Obj_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      En_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec S_eq_dec
      th1 th2 lokQ eb th ti_HD ti_HS ti_HAX ti_HSYM ti_HATT ti_HFK ti_HSUB
      [] l r H [] eq_refl).
  Qed.

End Inst.

Theorem sbc4_theta_hom_of_inst :
  sbc4_theta_hom_inst_goal -> Proofs.sigma_by_chase_iface4.sbc4_theta_hom.
Proof.
  intro Hgoal.
  unfold Proofs.sigma_by_chase_iface4.sbc4_theta_hom.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s
    M I out C eds0 igb isb J t.
  cbv zeta. intros Hok p p' q q' Hp Hp' [L [HL HP]].
  destruct (ti_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o_s d_in d_co d_po d_s fuel_s M I out C eds0 igb isb J t
    Hok L HL Hgoal p p' HP) as (l & r & El & Er & HLP).
  rewrite Hp in El. injection El as <-.
  rewrite Hp' in Er. injection Er as <-.
  exact HLP.
Qed.

Print Assumptions sbc4_theta_hom_of_inst.
