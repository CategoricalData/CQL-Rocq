(* sbc3_qeqs (piece sigma-by-chase).
   Each equation of the pushout J' reads back through (sbc3_igb',
   sbc3_isb') to two terms of P that are provably equal in P.
   Split (sqe_split): an equation of J' is either
   - an equation w of J renamed into the C node (sbc3_up), proved here
     (sqe_back_ren: reading back a renamed well-sorted J-term is reading
     back the J-term, since igb' (C, inj_g g) = igb g; then clause 7 of
     the stage shape), or
   - one of the A/B-node or edge equations: the Prop sqe_split.
   This file proves only the reduction sqe_qeqs_of_split:
   sqe_split -> sbc3_qeqs; sqe_split is not proved here. *)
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
  Proofs.rel_colimit Proofs.base_term Proofs.base_instance_check
  Proofs.sigma_by_chase_sub_sig_inst_check.

Local Abbreviation EqDec X := (forall x y : X, {x = y} + {x <> y}).
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---------------- generic lemmas ---------------- *)

Lemma sqe_maps_in {K X : Type} (l : list (K * X)) k v : maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Lemma sqe_lookup_inj {G X E R : Type} (dec : EqDec X) (inj : G -> X)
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

(* The argument loop of sbc2_back, named. *)
Definition sqe_go {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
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

Lemma sqe_back_sym {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)) f args :
  sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb (t_sym f args)
  = option_map (t_sym f) (sqe_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb args).
Proof. reflexivity. Qed.

Lemma sqe_go_cons {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}
    (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1)
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj))
    (isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj)) a l :
  sqe_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb (a :: l)
  = match sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb a,
          sqe_go V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb l with
    | Some a', Some r => Some (a' :: r)
    | _, _ => None
    end.
Proof. reflexivity. Qed.

(* Reading back a renamed well-sorted term is reading back the term,
   when the new back maps agree with the old ones on the declared
   generators and nulls. *)
Section BackRen.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S G2 S2 Obj En Cls : Type}.
  Variables (V_eq_dec : EqDec V) (Fk1_eq_dec : EqDec Fk1) (Att1_eq_dec : EqDec Att1).
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable igb2 : G2 -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable isb2 : S2 -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variables (fg : G -> G2) (fs : S -> S2).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Cls.
  Hypothesis Hg : forall g e, maps_to (td_gens D) g e -> igb2 (fg g) = igb g.
  Hypothesis Hs : forall s ty, maps_to (td_sks D) s ty -> isb2 (fs s) = isb s.

  Lemma sqe_back_ren ct ce (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    forall srt, has_sort obj_test D ct ce w srt ->
    sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb2 isb2 (ch_rename fg fs w)
    = sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb w.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym (sbc_fk En1 Fk1 Fk2)
      (Att1 + Att2)%type G S Obj
      (fun w => forall srt, has_sort obj_test D ct ce w srt ->
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb2 isb2 (ch_rename fg fs w)
        = sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb w)
      _ _ _ _ _ _ _ w); clear w.
    - intros y srt H. reflexivity.
    - intros f args IH srt H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_sym _ _ _ _ _ _ _ H)
        as (dom & cod & -> & Hm & Hf & Hd).
      change (ch_rename fg fs (t_sym f args)) with (t_sym f (map (ch_rename fg fs) args)).
      rewrite !sqe_back_sym. f_equal.
      clear Hm Hd H. revert dom Hf. induction IH as [|a l Ha _ IH']; intros dom Hf.
      + reflexivity.
      + inversion Hf as [|? d ? dl Ha1 Hrest]; subst.
        cbn [map]. rewrite !sqe_go_cons. rewrite (Ha _ Ha1), (IH' _ Hrest).
        reflexivity.
    - intros a arg IH srt H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_att _ _ _ _ _ _ _ H)
        as (en & ty & -> & Hm & Ha & Hd).
      change (ch_rename fg fs (t_att a arg)) with (t_att a (ch_rename fg fs arg)).
      destruct a as [a|a]; cbn [sbc2_back]; rewrite (IH _ Ha); reflexivity.
    - intros k arg IH srt H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_fk _ _ _ _ _ _ _ H)
        as (e1 & e2 & -> & Hm & Ha & Hd).
      change (ch_rename fg fs (t_fk k arg)) with (t_fk k (ch_rename fg fs arg)).
      destruct k as [k|k|k]; cbn [sbc2_back]; rewrite (IH _ Ha); reflexivity.
    - intros g srt H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_gen _ _ _ _ _ _ H)
        as (en & -> & Hm & Hd).
      exact (Hg _ _ Hm).
    - intros k srt H.
      destruct (Proofs.sigma_by_chase_sub_sig_inst_check.inv_sk _ _ _ _ _ _ H)
        as (ty & -> & Hm & Hd).
      exact (Hs _ _ Hm).
    - intros o ty srt H. reflexivity.
  Qed.
End BackRen.

(* ---------------- the split ---------------- *)

(* Stated as a Prop, not proved here: every equation of J'
   is a renamed equation of J (the C node; handled in sqe_qeqs_of_split
   below), or it reads back to a provable equation of P (the A/B nodes
   and the edges). *)
Definition sqe_split : Prop :=
  sbc3_parts_shape ->
  sbc3_c_node ->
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
    forall q, In q (inst_eqs (chi_pres J')) ->
      (exists w, In w (inst_eqs (chi_pres J)) /\
         q = Build_inst_eq (sbc3_up inj_g inj_s (ieq_lhs w)) (sbc3_up inj_g inj_s (ieq_rhs w))) \/
      (
      exists l r, sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) (ieq_lhs q) = Some l /\
        sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M (sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb isb inj_g inj_s J (sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec) (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec Obj_eq_dec inj_g inj_s J ts)) (sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb) (ieq_rhs q) = Some r /\ sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (sgt_out_pres out) l r).

(* ---------------- the statement ---------------- *)

(* Closed reduction: the split gives the statement.  sbc3_qeqs_proof
   itself is not given yet (it needs a proof of sqe_split). *)
Theorem sqe_qeqs_of_split : sqe_split -> Proofs.sigma_by_chase_iface3.sbc3_qeqs.
Proof.
  intros sqe_split_proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_qeqs.
  intros Hps Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls
    java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx q Hq.
  destruct (sqe_split_proof Hps Hcn V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S
    Obj Cls java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
    Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    G_eq_dec S_eq_dec x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C
    eds0 igb isb J t inj_g inj_s ts J' u t' Hctx q Hq) as [(w & Hw & ->)|Hdone];
    [|exact Hdone].
  (* the C node: a renamed equation w of J *)
  destruct Hctx as (Hig & His & Hst & _).
  destruct Hst as (Hh & Hsch & Heds & Hsh0 & Hsat & Hdec & Hdecl).
  unfold sbc2_shape in Hsh0. cbv zeta in Hsh0.
  destruct Hsh0 as (Sh1 & Sh2 & Sh3 & Sh4 & Sh5 & Sh6 & Sh7 & _).
  destruct Hsat as (_ & HichkJ & _).
  apply Proofs.base_instance_check.inst_check_correct_proof in HichkJ.
  destruct HichkJ as (_ & _ & _ & _ & E5).
  destruct (E5 w Hw) as (srt & Hs1 & Hs2).
  destruct (Sh7 w Hw) as (l & r & Hl & Hr & HLP).
  set (aaa := sbc3_aaa V_eq_dec Ty_eq_dec Sym_eq_dec
                (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec)
                (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec) G_eq_dec S_eq_dec
                Obj_eq_dec inj_g inj_s J ts).
  assert (HG : forall g e, maps_to (td_gens (Spec.base_instance_check.ic_decls java_tys (chi_pres J))) g e ->
            sbc3_igb' V_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec M igb
              isb inj_g inj_s J aaa (chn_C, inj_g g) = igb g).
  { intros g e Hm. apply sqe_maps_in in Hm.
    cbn [Spec.base_instance_check.ic_decls td_gens] in Hm.
    unfold sbc3_igb', sbc3_igbC. cbn [fst snd].
    exact (sqe_lookup_inj _ inj_g _ igb g e Hig Hm). }
  assert (HS : forall s ty, maps_to (td_sks (Spec.base_instance_check.ic_decls java_tys (chi_pres J))) s ty ->
            sbc3_isb' Sk_eq_dec V_eq_dec inj_s J isb (chn_C, inj_s s) = isb s).
  { intros s ty Hm. apply sqe_maps_in in Hm.
    cbn [Spec.base_instance_check.ic_decls td_sks] in Hm.
    unfold sbc3_isb', sbc3_isbC. cbn [fst snd].
    exact (sqe_lookup_inj _ inj_s _ isb s ty His Hm). }
  pose proof (sqe_back_ren V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb _ _
             (fun g => (chn_C, inj_g g)) (fun s => (chn_C, inj_s s)) obj_test _
             HG HS [] [] _ _ Hs1) as B1.
  pose proof (sqe_back_ren V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb _ _
             (fun g => (chn_C, inj_g g)) (fun s => (chn_C, inj_s s)) obj_test _
             HG HS [] [] _ _ Hs2) as B2.
  exists l, r. split; [|split].
  - exact (eq_trans B1 Hl).
  - exact (eq_trans B2 Hr).
  - exact HLP.
Qed.

Print Assumptions sqe_qeqs_of_split.
