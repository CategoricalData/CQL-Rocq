(* Proofs for piece pi-inst-complete.

   RESULT: pi_inst_complete_from (Qed, at the end of this file):
     Spec.pi_values_complete.pi_values_complete ->
     Spec.delta_pres_decider_faithful.delta_pres_decider_faithful ->
     pi_inst_complete.
   Print Assumptions: closed under the global context.
   CLOSED: pi_inst_complete_proof (end of file) applies pi_inst_complete_from
   to Proofs.pi_values_complete.pi_values_complete_proof and
   Proofs.delta_pres_decider_faithful.delta_pres_decider_faithful_proof.

   SHAPE OF THE PROOF (part_complete, in Section PiC):
     A. pu_setting_pi split; part_inv2 gives I's tables IT and, for the
        part P, its run of pi_prep (t, YT, DO, plan pl), the value listing
        vs, the null choices ncs and the pi_elems equation.
     B. prep_full recovers repr_tables / talg_of / delta_inst equations;
        dnt_delta_out, paas_delta_gens, pi_apply_all_sorted_proof give the
        facts about D = dlo_pres DO.
     C. saturate_correct_proof gives sat_presents I IT.
     D. each generator of D gets a row of its entity (choose_rows2): the
        assignment a.
     E. each free null gets a listed value (pi_values_complete; choose_nulls):
        the choice c; gather collects one declared list for them.
     F-H. lists Jg Js Je Jfree Jfixed, joined in Jstar, make h valid
        judged in I with Jstar declared (VAL).
     I. the candidate for (a, c): generator images agree with h by the
        saturation; fixed null images agree by delta_pres_decider_faithful
        plus prov_eq_cong_declared_proof and tf_cong; free nulls by E
        (apply_plan_inv).
     J. keep_true: pi_keep accepts it; it is in pp_elems P and agrees
        with h (pu_tf_same, read with pic_eq). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_inst_complete Spec.pi_inst Spec.pi_universal.
From Stdlib Require Import PeanoNat Lia.
From CqlCoq Require Proofs.pi_inst Proofs.declare_monotone Proofs.prov_eq_transform_cong
  Proofs.base_transform_check Proofs.pi_declared_accepted
  Proofs.sort_with_check_agree Proofs.pi_values_complete Proofs.pi_apply_all_sorted
  Proofs.prov_eq_cong_declared Proofs.base_saturate_correct.
From Stdlib Require Import Bool.
From CqlCoq Require Spec.pi_values_complete Spec.delta_pres_decider_faithful Proofs.delta_null_types
  Proofs.delta_pres_decider_faithful.
Set Warnings "-register-all".


Arguments Spec.pi_inst.pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.
Arguments Spec.pi_inst.pi_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} f l.

(* ------------------------------------------------------------------ *)
(* Congruence of provability along two transforms whose generator and  *)
(* labelled-null images are provably equal: for a source term whose    *)
(* first image has a sort, the two images are provably equal.          *)
(* Neither transform needs to be valid.                                *)
(* ------------------------------------------------------------------ *)

Section TfCong.
Variables V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type.
Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Attd : forall x y : Att, {x = y} + {x <> y}.
Variable G1d  : forall x y : G1,  {x = y} + {x <> y}.
Variable S1d  : forall x y : S1,  {x = y} + {x <> y}.
Variable G2d  : forall x y : G2,  {x = y} + {x <> y}.
Variable S2d  : forall x y : S2,  {x = y} + {x <> y}.
Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
Variable End  : forall x y : En,  {x = y} + {x <> y}.
Variable th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att G2 S2 Obj.

Local Abbreviation tm2 := (Spec.base_term.term V Ty Sym Fk Att G2 S2 Obj).
Local Abbreviation tm1 := (Spec.base_term.term V Ty Sym Fk Att G1 S1 Obj).
Local Abbreviation SO := (Spec.base_decide_sound.sort_of Vd Tyd Symd Fkd Attd G2d S2d Objd End th []).
Local Abbreviation PV := (Spec.base_decide_sound.provable Vd Tyd Symd Fkd Attd G2d S2d Objd End th []).
Local Abbreviation PA := (Spec.base_decide_sound.provable_args Vd Tyd Symd Fkd Attd G2d S2d Objd End th []).

Definition tc_lk (hd : Spec.base_term.head Ty Sym Fk Att G2 S2 Obj) :=
  @Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att G2 S2 Obj Tyd Symd Fkd Attd G2d S2d Objd
    hd (Spec.base_decide_free.kb_syms th).

Definition tc_ka (args : list tm2) (ss : list (Ty + En)) : bool :=
  (fix args_ok (ts : list tm2) (ss : list (Ty + En)) {struct ts} : bool :=
     match ts, ss with
     | [], [] => true
     | u :: ts', s :: ss' =>
         match Spec.base_decide_cong.kb_sort Vd Tyd Symd Fkd Attd G2d S2d Objd End
                 (Spec.base_decide_free.kb_syms th) [] u with
         | Some s' => Spec.base_decide_cong.srt_eqb Tyd End s s' && args_ok ts' ss'
         | None => false
         end
     | _, _ => false
     end) args ss.

Lemma tc_so_sym f args :
  SO (Spec.base_term.t_sym f args) =
  match tc_lk (Spec.base_term.h_sym Ty Sym Fk Att G2 S2 Obj f) with
  | Some (ss, r) => if tc_ka args ss then Some r else None
  | None => None
  end.
Proof. reflexivity. Qed.

Lemma tc_so_fk k u :
  SO (Spec.base_term.t_fk k u) =
  match tc_lk (Spec.base_term.h_fk Ty Sym Fk Att G2 S2 Obj k) with
  | Some ([s], r) =>
      match SO u with
      | Some s' => if Spec.base_decide_cong.srt_eqb Tyd End s s' then Some r else None
      | None => None
      end
  | _ => None
  end.
Proof. reflexivity. Qed.

Lemma tc_so_att a u :
  SO (Spec.base_term.t_att a u) =
  match tc_lk (Spec.base_term.h_att Ty Sym Fk Att G2 S2 Obj a) with
  | Some ([s], r) =>
      match SO u with
      | Some s' => if Spec.base_decide_cong.srt_eqb Tyd End s s' then Some r else None
      | None => None
      end
  | _ => None
  end.
Proof. reflexivity. Qed.

Lemma tc_ka_cons u us s ss :
  tc_ka (u :: us) (s :: ss) =
  match SO u with
  | Some s' => Spec.base_decide_cong.srt_eqb Tyd End s s' && tc_ka us ss
  | None => false
  end.
Proof. reflexivity. Qed.

(* provable terms have one sort *)
Lemma tc_ws u v : PV u v -> exists s, SO u = Some s /\ SO v = Some s.
Proof.
  intro H.
  exact (Proofs.prov_eq_transform_cong.prov_ws G2d S2d th [] u v H).
Qed.

Definition tc_args (T : Spec.base_transform.transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj)
    (args : list tm1) : list tm2 + Spec.base_transform.tf_missing G1 S1 :=
  (fix go (xs : list tm1) {struct xs} : list tm2 + Spec.base_transform.tf_missing G1 S1 :=
     match xs with
     | [] => inl []
     | x :: xs' =>
         match Spec.base_transform.tf_apply G1d S1d T x with
         | inr e => inr e
         | inl y =>
             match go xs' with
             | inl ys => inl (y :: ys)
             | inr e => inr e
             end
         end
     end) args.

Lemma tc_apply_sym T f args :
  Spec.base_transform.tf_apply G1d S1d T (Spec.base_term.t_sym f args) =
  match tc_args T args with
  | inl ys => inl (Spec.base_term.t_sym f ys)
  | inr e => inr e
  end.
Proof. reflexivity. Qed.

Lemma tc_args_cons T x xs :
  tc_args T (x :: xs) =
  match Spec.base_transform.tf_apply G1d S1d T x with
  | inr e => inr e
  | inl y => match tc_args T xs with inl ys => inl (y :: ys) | inr e => inr e end
  end.
Proof. reflexivity. Qed.

Lemma tc_decl : Spec.base_decide_sound.ctx_declared th [].
Proof. intros x s H. destruct H. Qed.

Lemma tf_cong (f1 f2 : Spec.base_transform.transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj) :
  (forall g u1 u2, Spec.base_transform.tf_gen_img G1d f1 g = Some u1 ->
     Spec.base_transform.tf_gen_img G1d f2 g = Some u2 -> PV u1 u2) ->
  (forall s u1 u2, Spec.base_transform.tf_sk_img S1d f1 s = Some u1 ->
     Spec.base_transform.tf_sk_img S1d f2 s = Some u2 -> PV u1 u2) ->
  forall t a b s,
    Spec.base_transform.tf_apply G1d S1d f1 t = inl a ->
    Spec.base_transform.tf_apply G1d S1d f2 t = inl b ->
    SO a = Some s -> PV a b.
Proof.
  intros Hg Hs t.
  induction t as [x|f args IH|at0 u IH|k u IH|g|sk|o ty]
    using Proofs.prov_eq_transform_cong.term_ind'; intros a b s H1 H2 Ha.
  - cbn in H1. injection H1 as <-. discriminate Ha.
  - rewrite tc_apply_sym in H1, H2.
    destruct (tc_args f1 args) as [ys|] eqn:E1; [|discriminate H1].
    destruct (tc_args f2 args) as [ys'|] eqn:E2; [|discriminate H2].
    injection H1 as <-. injection H2 as <-.
    rewrite tc_so_sym in Ha.
    destruct (tc_lk (Spec.base_term.h_sym Ty Sym Fk Att G2 S2 Obj f)) as [[ss r]|] eqn:L;
      [|discriminate Ha].
    destruct (tc_ka ys ss) eqn:K; [|discriminate Ha].
    assert (Hargs : PA ys ys' /\ tc_ka ys' ss = true).
    { clear L Ha. revert ys ys' ss E1 E2 K.
      induction IH as [|x xs Hx Hxs IHxs]; intros ys ys' ss E1 E2 K.
      - cbn in E1, E2. injection E1 as <-. injection E2 as <-.
        split; [apply Spec.base_decide_sound.pa_nil|exact K].
      - rewrite tc_args_cons in E1, E2.
        destruct (Spec.base_transform.tf_apply G1d S1d f1 x) as [y|] eqn:Y1; [|discriminate E1].
        destruct (tc_args f1 xs) as [zs|] eqn:Z1; [|discriminate E1].
        destruct (Spec.base_transform.tf_apply G1d S1d f2 x) as [y'|] eqn:Y2; [|discriminate E2].
        destruct (tc_args f2 xs) as [zs'|] eqn:Z2; [|discriminate E2].
        injection E1 as <-. injection E2 as <-.
        destruct ss as [|s0 ss]; [discriminate K|].
        rewrite tc_ka_cons in K.
        destruct (SO y) as [sy|] eqn:Sy; [|discriminate K].
        apply andb_prop in K. destruct K as [K1 K2].
        pose proof (Hx y y' sy eq_refl eq_refl Sy) as Pyy.
        destruct (IHxs zs zs' ss eq_refl eq_refl K2) as [Pz Kz].
        split; [apply Spec.base_decide_sound.pa_cons; assumption|].
        rewrite tc_ka_cons.
        destruct (tc_ws y y' Pyy) as [s1 [A1 A2]].
        rewrite Sy in A1. injection A1 as <-. rewrite A2, K1, Kz. reflexivity. }
    destruct Hargs as [PA1 K'].
    eapply Spec.base_decide_sound.pv_sym; [exact tc_decl|exact PA1| |].
    + rewrite tc_so_sym, L, K. reflexivity.
    + rewrite tc_so_sym, L, K'. reflexivity.
  - cbn in H1, H2.
    destruct (Spec.base_transform.tf_apply G1d S1d f1 u) as [a1|] eqn:A1; [|discriminate H1].
    destruct (Spec.base_transform.tf_apply G1d S1d f2 u) as [b1|] eqn:B1; [|discriminate H2].
    injection H1 as <-. injection H2 as <-.
    pose proof Ha as Ha0. rewrite tc_so_att in Ha.
    destruct (tc_lk (Spec.base_term.h_att Ty Sym Fk Att G2 S2 Obj at0)) as [[[|s0 [|]] r]|] eqn:L;
      try discriminate Ha.
    destruct (SO a1) as [sa|] eqn:Sa; [|discriminate Ha].
    pose proof (IH a1 b1 sa eq_refl eq_refl Sa) as P1.
    eapply Spec.base_decide_sound.pv_att; [exact P1|exact Ha0|].
    destruct (tc_ws a1 b1 P1) as [s1 [E1 E2]]. rewrite Sa in E1. injection E1 as <-.
    rewrite tc_so_att, L, E2. exact Ha.
  - cbn in H1, H2.
    destruct (Spec.base_transform.tf_apply G1d S1d f1 u) as [a1|] eqn:A1; [|discriminate H1].
    destruct (Spec.base_transform.tf_apply G1d S1d f2 u) as [b1|] eqn:B1; [|discriminate H2].
    injection H1 as <-. injection H2 as <-.
    pose proof Ha as Ha0. rewrite tc_so_fk in Ha.
    destruct (tc_lk (Spec.base_term.h_fk Ty Sym Fk Att G2 S2 Obj k)) as [[[|s0 [|]] r]|] eqn:L;
      try discriminate Ha.
    destruct (SO a1) as [sa|] eqn:Sa; [|discriminate Ha].
    pose proof (IH a1 b1 sa eq_refl eq_refl Sa) as P1.
    eapply Spec.base_decide_sound.pv_fk; [exact P1|exact Ha0|].
    destruct (tc_ws a1 b1 P1) as [s1 [E1 E2]]. rewrite Sa in E1. injection E1 as <-.
    rewrite tc_so_fk, L, E2. exact Ha.
  - cbn in H1, H2.
    destruct (Spec.base_transform.tf_gen_img G1d f1 g) as [u1|] eqn:U1; [|discriminate H1].
    destruct (Spec.base_transform.tf_gen_img G1d f2 g) as [u2|] eqn:U2; [|discriminate H2].
    injection H1 as <-. injection H2 as <-. exact (Hg g u1 u2 U1 U2).
  - cbn in H1, H2.
    destruct (Spec.base_transform.tf_sk_img S1d f1 sk) as [u1|] eqn:U1; [|discriminate H1].
    destruct (Spec.base_transform.tf_sk_img S1d f2 sk) as [u2|] eqn:U2; [|discriminate H2].
    injection H1 as <-. injection H2 as <-. exact (Hs sk u1 u2 U1 U2).
  - cbn in H1, H2. injection H1 as <-. injection H2 as <-.
    eapply Spec.base_decide_sound.pv_refl; [exact tc_decl|exact Ha].
Qed.

End TfCong.

Section PiC.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.

Local Abbreviation PELEMS := (Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
Local Abbreviation PKEEP := (Spec.pi_inst.pi_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
Local Abbreviation PCAND := (Spec.pi_inst.pi_candidate V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).

(* Fact 6a: every assignment that gives each generator a row of its entity
   is a candidate of pi_choices. *)
Lemma pi_choices_complete IT gs (f : Spec.delta_inst.delta_row En1 -> nat) :
  (forall r en, In (r, en) gs ->
     In (f r) (Spec.base_saturate.sat_en En1_eq_dec IT en)) ->
  In (map (fun p => (fst p, f (fst p))) gs)
     (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs).
Proof.
  induction gs as [|[r0 e0] gs IH]; intro H.
  - cbn. left. reflexivity.
  - cbn [Spec.pi_inst.pi_choices map fst].
    apply in_flat_map. exists (f r0). split.
    + apply (H r0 e0). left. reflexivity.
    + apply in_map_iff. exists (map (fun p => (fst p, f (fst p))) gs). split.
      * reflexivity.
      * apply IH. intros r en Hin. apply (H r en). right. exact Hin.
Qed.

(* Fact 6b: pi_number lists every element with its position. *)
Lemma pi_number_in {A : Type} (l : list A) (n i : nat) (v : A) :
  nth_error l i = Some v ->
  In (n + i, v) (Spec.pi_inst.pi_number n l).
Proof.
  revert n i. induction l as [|a l IH]; intros n i H.
  - destruct i; discriminate H.
  - cbn [Spec.pi_inst.pi_number]. destruct i as [|i].
    + cbn in H. injection H as <-. left. rewrite Nat.add_0_r. reflexivity.
    + right. cbn in H. specialize (IH (S n) i H).
      replace (n + S i) with (S n + i) by lia. exact IH.
Qed.

(* Fact 6c: every choice of listed values (by position) for the free nulls is
   among pi_null_choices, once that run finished. *)
Lemma pi_null_choices_complete t D vs fs ncs :
  Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Ty_eq_dec Att2_eq_dec t D vs fs = pi_ok ncs ->
  forall c : list (Spec.base_talg.talg_gen Empty_set Att2 *
                   (nat * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
    map fst c = fs ->
    (forall g i v, In (g, (i, v)) c ->
       exists ty l, Spec.base_saturate.key_lookup
                      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
                      (Spec.base_instance.inst_sks D) = Some ty /\
                    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l /\
                    nth_error l i = Some v) ->
    In c ncs.
Proof.
  revert ncs. induction fs as [|g fs IH]; intros ncs H c Hc Hv.
  - cbn in H. injection H as <-. destruct c; [left; reflexivity | discriminate Hc].
  - cbn [Spec.pi_inst.pi_null_choices] in H.
    destruct c as [|[g' [i v]] c']; [discriminate Hc|].
    cbn in Hc. injection Hc as <- Hc'.
    destruct (Hv _ i v (or_introl eq_refl)) as (ty & l & Hty & Hl & Hn).
    rewrite Hty in H.
    unfold Spec.pi_inst.pi_vals_get in H. rewrite Hl in H. cbn [pi_bind] in H.
    destruct (Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                Ty_eq_dec Att2_eq_dec t D vs fs) as [rest|w] eqn:Hr; [|discriminate H].
    cbn [pi_bind] in H. injection H as <-.
    apply in_flat_map. exists (i, v). split.
    + pose proof (pi_number_in l 0 i v Hn) as P. cbn in P. exact P.
    + apply in_map_iff. exists c'. split; [reflexivity|].
      refine (IH rest eq_refl c' Hc' _).
      intros g0 i0 v0 H0. apply Hv. right. exact H0.
Qed.

(* Fact 6d: a candidate of cs whose check ends in "keep" is a row of the
   answer, when the answer exists. *)
Lemma pi_elems_complete t dp D IP IT pl cs es :
  PELEMS t dp D IP IT pl cs = pi_ok es ->
  forall a ch, In (a, ch) cs ->
  exists T, PCAND t D IP IT pl a ch = pi_ok T /\
    exists k, PKEEP t dp T = pi_ok k /\
      (k = true ->
       In (Spec.pi_inst.mk_pi_elem a (map (fun p => (fst p, fst (snd p))) ch) T) es).
Proof.
  revert es. induction cs as [|[a0 ch0] cs IH]; intros es H a ch Hin.
  - destruct Hin.
  - cbn [Spec.pi_inst.pi_elems] in H.
    destruct (Spec.pi_inst.pi_candidate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
                En1_eq_dec Att2_eq_dec t D IP IT pl a0 ch0) as [T0|w] eqn:HC; [|discriminate H].
    cbn [pi_bind] in H.
    destruct (PKEEP t dp T0) as [k0|w] eqn:HK; [|discriminate H].
    cbn [pi_bind] in H.
    destruct (PELEMS t dp D IP IT pl cs) as [rest|w] eqn:HR; [|discriminate H].
    cbn [pi_bind] in H. injection H as <-.
    destruct Hin as [Hin|Hin].
    + injection Hin as <- <-. exists T0. split; [exact HC|]. exists k0. split; [exact HK|].
      intro Hk. subst k0. cbn. left. reflexivity.
    + destruct (IH rest eq_refl a ch Hin) as (T & HC' & k & HK' & Hk).
      exists T. split; [exact HC'|]. exists k. split; [exact HK'|].
      intro E. specialize (Hk E). destruct k0; [right; exact Hk | exact Hk].
Qed.

(* ------------------------------------------------------------------ *)
(* The relation the proof works with: provable in I's collage with      *)
(* some accepted list J of external values declared. It is pic_eq.      *)
(* ------------------------------------------------------------------ *)

Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

Local Abbreviation ACC IP := (Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
  (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
     (@Spec.base_collage.inst_collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj IP)))).

Definition picR (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (u v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj) : Prop :=
  exists J : list (Obj * Ty),
    (forall p, In p J -> ACC IP p = true) /\
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP J)) [] u v.

Lemma pic_eq_picR IP u v :
  pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u v -> picR IP u v.
Proof.
  intros (js & Hacc & Hp).
  exists (js ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
            (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
               (Spec.base_collage.inst_collage IP))) [u; v]).
  split; [|exact Hp].
  intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - exact (Hacc p Hin).
  - unfold Spec.pi_universal.pu_term_values in Hin.
    apply filter_In in Hin. exact (proj2 Hin).
Qed.

Lemma picR_pic_eq IP u v :
  picR IP u v ->
  pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u v.
Proof.
  intros (J & Hacc & Hp). exists J. split; [exact Hacc|].
  unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hp.
  eapply Proofs.declare_monotone.declare_monotone_provable_proof; [|exact Hp].
  intros p Hin. apply in_or_app. left. exact Hin.
Qed.

(* picR is symmetric and transitive. *)
Lemma picR_lift IP J1 J2 u v :
  incl J1 J2 ->
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP J1)) [] u v ->
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
    Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP J2)) [] u v.
Proof.
  intros Hi Hp.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hp.
  eapply Proofs.declare_monotone.declare_monotone_provable_proof; [exact Hi|exact Hp].
Qed.

Lemma picR_symm IP u v : picR IP u v -> picR IP v u.
Proof.
  intros (J & Hacc & Hp). exists J. split; [exact Hacc|].
  apply Spec.base_decide_sound.pv_symm. exact Hp.
Qed.

Lemma picR_trans IP u v w : picR IP u v -> picR IP v w -> picR IP u w.
Proof.
  intros (J1 & Ha1 & Hp1) (J2 & Ha2 & Hp2). exists (J1 ++ J2). split.
  - intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; auto.
  - eapply Spec.base_decide_sound.pv_trans.
    + eapply picR_lift; [|exact Hp1]. intros p Hin. apply in_or_app. left. exact Hin.
    + eapply picR_lift; [|exact Hp2]. intros p Hin. apply in_or_app. right. exact Hin.
Qed.

(* ------------------------------------------------------------------ *)
(* A stronger inversion of pi_inst than Proofs.pi_inst.part_inv: it also *)
(* keeps the prep equation, the plan, and that the listed values are   *)
(* po_values o whenever the part has a free null.                      *)
(* ------------------------------------------------------------------ *)

Variable cls_enum : Cls -> option (list Obj).
Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.

Lemma part_inv2 dI dY fuel size M IP o :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
  exists IT,
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT /\
    forall P, In P (po_parts o) ->
      exists t YT DO pl vs ncs,
        Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = pi_ok (YT, (DO, pl))
      /\ pp_delta P = DO /\ pp_en P = t /\ pp_plan P = pl
      /\ (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl <> [] ->
          Spec.pi_inst.po_values o = Some vs)
      /\ Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
           Ty_eq_dec Att2_eq_dec t (Spec.delta_inst.dlo_pres DO) vs
           (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl) = pi_ok ncs
      /\ PELEMS t (dI fuel (pi_dec_collage IP (po_declared o)))
           (Spec.delta_inst.dlo_pres DO) IP IT pl
           (flat_map (fun a => map (fun ch => (a, ch)) ncs)
              (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj
                 En1_eq_dec IT (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DO))))
         = pi_ok (pp_elems P).
Proof.
  unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta. intro H. exists IT. split; [reflexivity|].
    unfold Spec.pi_inst.pi_of_tables in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & Hovs & H3). cbv beta zeta in H3.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [po_parts po_declared Spec.pi_inst.po_values].
    intros P HP.
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
    injection Hpr2 as <-.
    destruct pr as [YT [DO pl]].
    unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
    injection H8 as <-.
    cbn [pp_delta pp_en pp_elems pp_plan].
    exists t0, YT, DO, pl, (match ovs with Some vs => vs | None => [] end), ncs.
    split; [exact Hpr|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [|split; assumption].
    intro Hfree.
    match type of Hovs with (if ?b then _ else _) = _ => destruct b eqn:Hb end.
    + destruct (Proofs.pi_inst.pib_inv _ _ _ Hovs) as (vs0 & _ & E). cbv beta in E.
      injection E as <-. reflexivity.
    + exfalso. unfold Spec.pi_inst.pi_any_free in Hb.
      rewrite (proj2 (existsb_exists _ _)) in Hb; [discriminate Hb|].
      exists (t0, (YT, (DO, pl))). split; [exact Htp|]. cbn [fst snd].
      destruct (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl);
        [contradiction | reflexivity].
  - cbn. intro H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Finite choice and the placing of a chosen assignment of rows.        *)
(* ------------------------------------------------------------------ *)

Lemma fin_choice {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (d : X) (l : list K) (Q : K -> X -> Prop) :
  (forall k, In k l -> exists x, Q k x) ->
  exists f : K -> X, forall k, In k l -> Q k (f k).
Proof.
  induction l as [|k0 l IH]; intro H.
  - exists (fun _ => d). intros k Hk. destruct Hk.
  - destruct (H k0 (or_introl eq_refl)) as (x0 & Hx0).
    destruct (IH (fun k Hk => H k (or_intror Hk))) as (f & Hf).
    exists (fun k => if K_eq_dec k k0 then x0 else f k).
    intros k Hk. destruct (K_eq_dec k k0) as [E|N].
    + subst k. exact Hx0.
    + destruct Hk as [Hk|Hk]; [subst k; contradiction N; reflexivity|].
      exact (Hf k Hk).
Qed.

Lemma key_lookup_map_f {K X Y : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (f : K -> X) (gs : list (K * Y)) (k : K) :
  In k (map fst gs) ->
  Spec.base_saturate.key_lookup K_eq_dec k (map (fun p => (fst p, f (fst p))) gs)
  = Some (f k).
Proof.
  induction gs as [|[k0 y0] gs IH]; intro Hin.
  - destruct Hin.
  - cbn [map fst Spec.base_saturate.key_lookup].
    destruct (K_eq_dec k k0) as [E|N].
    + subst k0. reflexivity.
    + destruct Hin as [Hin|Hin]; [cbn in Hin; subst k0; contradiction N; reflexivity|].
      exact (IH Hin).
Qed.

(* If every generator r (of entity en = fst r) has some row x of en with
   Q r x, some assignment listed by pi_choices gives each generator such
   a row. *)
Lemma choose_rows IT gs (Q : Spec.delta_inst.delta_row En1 -> nat -> Prop) :
  (forall r en, In (r, en) gs -> fst r = en) ->
  (forall r en, In (r, en) gs ->
     exists x, In x (Spec.base_saturate.sat_en En1_eq_dec IT en) /\ Q r x) ->
  exists a,
    In a (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) /\
    forall r en, In (r, en) gs ->
      exists x, Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some x
        /\ Q r x.
Proof.
  intros Hfst H.
  destruct (fin_choice (pi_row_eq_dec En1_eq_dec) 0 (map fst gs)
              (fun r x => In x (Spec.base_saturate.sat_en En1_eq_dec IT (fst r)) /\ Q r x))
    as (f & Hf).
  { intros r Hr. apply in_map_iff in Hr. destruct Hr as ([r0 en0] & E & Hin).
    cbn in E. subst r0. rewrite (Hfst r en0 Hin). exact (H r en0 Hin). }
  exists (map (fun p => (fst p, f (fst p))) gs). split.
  - apply pi_choices_complete. intros r en Hin.
    assert (Hr : In r (map fst gs)) by (apply in_map_iff; exists (r, en); auto).
    rewrite <- (Hfst r en Hin). exact (proj1 (Hf r Hr)).
  - intros r en Hin.
    assert (Hr : In r (map fst gs)) by (apply in_map_iff; exists (r, en); auto).
    exists (f r). split; [exact (key_lookup_map_f _ f gs r Hr)|exact (proj2 (Hf r Hr))].
Qed.

(* If every free null g has a listed value v (at the place i of the list
   of its type) with Q g v, pi_null_choices lists a choice of such values. *)
Lemma choose_nulls t D vs fs ncs
    (Q : Spec.base_talg.talg_gen Empty_set Att2 ->
         Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop) :
  Spec.pi_inst.pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Ty_eq_dec Att2_eq_dec t D vs fs = pi_ok ncs ->
  (forall g, In g fs ->
     exists ty l i v, Spec.base_saturate.key_lookup
                      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
                      (Spec.base_instance.inst_sks D) = Some ty /\
                    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l /\
                    nth_error l i = Some v /\ Q g v) ->
  exists c, In c ncs /\ map fst c = fs /\
    (forall g i v, In (g, (i, v)) c -> Q g v).
Proof.
  intros Hn H.
  assert (Hc : exists c : list (Spec.base_talg.talg_gen Empty_set Att2 *
                   (nat * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)),
            map fst c = fs /\
            forall g i v, In (g, (i, v)) c ->
              (exists ty l, Spec.base_saturate.key_lookup
                      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
                      (Spec.base_instance.inst_sks D) = Some ty /\
                    Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l /\
                    nth_error l i = Some v) /\ Q g v).
  { clear Hn. induction fs as [|g0 fs IH].
    - exists []. split; [reflexivity|]. intros g i v Hin. destruct Hin.
    - destruct (H g0 (or_introl eq_refl)) as (ty & l & i0 & v0 & H1 & H2 & H3 & H4).
      destruct (IH (fun g Hg => H g (or_intror Hg))) as (c & Hm & Hc).
      exists ((g0, (i0, v0)) :: c). split; [cbn; f_equal; exact Hm|].
      intros g i v [E|Hin].
      + injection E as <- <- <-. split; [exists ty, l; auto|exact H4].
      + exact (Hc g i v Hin). }
  destruct Hc as (c & Hm & Hc). exists c. split; [|split; [exact Hm|]].
  - eapply pi_null_choices_complete; [exact Hn|exact Hm|].
    intros g i v Hin. exact (proj1 (Hc g i v Hin)).
  - intros g i v Hin. exact (proj2 (Hc g i v Hin)).
Qed.


(* ------------------------------------------------------------------ *)
(* Judgments in I with one list J of external values declared.          *)
(* ------------------------------------------------------------------ *)

Local Abbreviation THJ IP J :=
  (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP J)).
Local Abbreviation SOJ IP J u :=
  (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (THJ IP J) [] u).
Local Abbreviation PVJ IP J u v :=
  (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
     Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (THJ IP J) [] u v).
Local Abbreviation ACCL IP J := (forall p, In p J -> ACC IP p = true).

Lemma sortJ_lift IP J1 J2 u s :
  incl J1 J2 -> SOJ IP J1 u = Some s -> SOJ IP J2 u = Some s.
Proof.
  intros Hi Hs.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hs.
  eapply Proofs.declare_monotone.declare_monotone_sort_proof; [exact Hi|exact Hs].
Qed.

Lemma accl_app IP J1 J2 : ACCL IP J1 -> ACCL IP J2 -> ACCL IP (J1 ++ J2).
Proof.
  intros H1 H2 p Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp]; auto.
Qed.

Lemma incl_appl {A : Type} (l1 l2 : list A) : incl l1 (l1 ++ l2).
Proof. intros x Hx. apply in_or_app. left. exact Hx. Qed.

Lemma incl_appr {A : Type} (l1 l2 : list A) : incl l2 (l1 ++ l2).
Proof. intros x Hx. apply in_or_app. right. exact Hx. Qed.

Lemma pvj_ws IP J u v :
  PVJ IP J u v -> exists s, SOJ IP J u = Some s /\ SOJ IP J v = Some s.
Proof.
  intro H. exact (Proofs.prov_eq_transform_cong.prov_ws _ _ _ _ u v H).
Qed.

Lemma pic_sort_J IP u s :
  pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u = Some s ->
  exists J, ACCL IP J /\ SOJ IP J u = Some s.
Proof.
  intro H.
  exists ([] ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
            (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
               (@Spec.base_collage.inst_collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj IP))) [u]).
  split; [|exact H].
  intros p Hin. cbn [app] in Hin. unfold Spec.pi_universal.pu_term_values in Hin.
  apply filter_In in Hin. exact (proj2 Hin).
Qed.

Lemma dec_collage_sig IP js :
  Spec.base_collage.col_sig (Spec.pi_inst.pi_dec_collage IP js)
  = Spec.base_collage.col_sig
      (@Spec.base_collage.inst_collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj IP).
Proof.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof. reflexivity.
Qed.

Local Abbreviation TFC f1 f2 th :=
  (tf_cong V Ty En1 Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
     (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
     Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec th f1 f2).

(* O-keep: a candidate whose images agree with those of a valid h, in I
   with one accepted list J declared, is kept. *)
Lemma keep_true t fuel dI IP js0 h T J k :
  Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI ->
  ACCL IP js0 ->
  PKEEP t (dI fuel (Spec.pi_inst.pi_dec_collage IP js0)) T = pi_ok k ->
  Spec.base_transform.tf_src h = Spec.base_transform.tf_src T ->
  Spec.base_transform_check.tf_respects_eqs (pi_row_eq_dec En1_eq_dec)
    (pi_ygen_eq_dec Att2_eq_dec)
    (pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP) h ->
  ACCL IP J ->
  (forall g u1 u2,
     Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) h g = Some u1 ->
     Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) T g = Some u2 ->
     PVJ IP J u1 u2) ->
  (forall s u1 u2,
     Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) h s = Some u1 ->
     Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) T s = Some u2 ->
     PVJ IP J u1 u2) ->
  k = true.
Proof.
  intros HdI Hjs0 Hk Hsrc Hresp HJ Hg Hs.
  destruct k; [reflexivity|exfalso].
  unfold Spec.pi_inst.pi_keep in Hk.
  match type of Hk with
  | (match ?c with _ => _ end) = _ => destruct c as [| |err] eqn:E
  end; try discriminate Hk.
  destruct err; try discriminate Hk.
  pose proof (Proofs.base_transform_check.tf_eqs_check_error_true_proof _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E) as EH.
  destruct EH as [EH _].
  unfold Spec.base_transform_check.tfc_error_holds in EH.
  cbn [Spec.base_transform_check.tfc_error_eq] in EH.
  destruct EH as [Hin [[s0 [[Hl Hr] _]] Hask]].
  rewrite <- Hsrc in Hin.
  destruct (Hresp _ Hin) as (l' & r' & [Hl' Hr'] & Heq).
  destruct (pic_eq_picR IP l' r' Heq) as (J' & HJ' & Hp').
  destruct (pvj_ws IP J' l' r' Hp') as (s1 & S1 & S2).
  set (J2 := J ++ J').
  assert (HJ2 : ACCL IP J2) by (apply accl_app; assumption).
  assert (Hlift : forall u v, PVJ IP J u v -> PVJ IP J2 u v).
  { intros u v H. eapply picR_lift; [apply incl_appl|exact H]. }
  assert (Hp2 : PVJ IP J2 l' r') by (eapply picR_lift; [apply incl_appr|exact Hp']).
  assert (Pl : PVJ IP J2 l' l).
  { refine (TFC h T (THJ IP J2) _ _ _ _ _ _ Hl' Hl _).
    - intros g u1 u2 H1 H2. exact (Hlift _ _ (Hg g u1 u2 H1 H2)).
    - intros s u1 u2 H1 H2. exact (Hlift _ _ (Hs s u1 u2 H1 H2)).
    - eapply sortJ_lift; [apply incl_appr|exact S1]. }
  assert (Pr : PVJ IP J2 r' r).
  { refine (TFC h T (THJ IP J2) _ _ _ _ _ _ Hr' Hr _).
    - intros g u1 u2 H1 H2. exact (Hlift _ _ (Hg g u1 u2 H1 H2)).
    - intros s u1 u2 H1 H2. exact (Hlift _ _ (Hs s u1 u2 H1 H2)).
    - eapply sortJ_lift; [apply incl_appr|exact S2]. }
  assert (Plr : PVJ IP J2 l r).
  { eapply Spec.base_decide_sound.pv_trans;
      [apply Spec.base_decide_sound.pv_symm; exact Pl|].
    eapply Spec.base_decide_sound.pv_trans; [exact Hp2|exact Pr]. }
  unfold Spec.base_transform_check.tfc_ask, Spec.base_decide.ask in Hask.
  destruct (dI fuel (Spec.pi_inst.pi_dec_collage IP js0)) as [q|w] eqn:Ed;
    [|discriminate Hask].
  assert (HJ2' : forall p, In p J2 ->
     Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec
       (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
          (Spec.pi_inst.pi_dec_collage IP js0))) p = true).
  { intros p Hp. rewrite dec_collage_sig. exact (HJ2 p Hp). }
  pose proof (HdI fuel _ q J2 Ed HJ2') as AR.
  rewrite Proofs.declare_monotone.declare_monotone_compose_proof in AR.
  assert (Plr' : PVJ IP (js0 ++ J2) l r) by (eapply picR_lift; [apply incl_appr|exact Plr]).
  destruct (pvj_ws IP _ l r Plr') as (s2 & T1 & T2).
  refine (proj2 (AR [] l r _) Hask Plr').
  split; [intros x sx Hx; destruct Hx|].
  exists s2. split; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The plan: what a fixed null was fixed to.                            *)
(* ------------------------------------------------------------------ *)

Local Abbreviation PFA := (Spec.pi_inst.pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls Ty_eq_dec En1_eq_dec).
Local Abbreviation PFS := (Spec.pi_inst.pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Att2_eq_dec Obj_eq_dec).
Local Abbreviation PPLAN := (Spec.pi_inst.pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  Att2_eq_dec Obj_eq_dec).
Local Abbreviation PASL := (Spec.pi_apply_all_sorted.pas_level V_eq_dec Ty_eq_dec
  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
Local Abbreviation PNEW := (Spec.pi_inst.pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec).
Local Abbreviation PAA := (Spec.pi_inst.pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj
  Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec).
Local Abbreviation TSK g := (@Spec.base_term.t_sk V Ty Sym Fk1 Att1
  (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Obj g).
Local Abbreviation SEQB so ty := (Spec.pi_inst.pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec
  so (inl ty)).

Lemma fix_ask_some t q g ty ts s :
  PFA t q g ty ts = pi_ok (Some s) ->
  exists so, In (s, so) ts /\ SEQB so ty = true
    /\ q [] (TSK g) s = Spec.base_decide.d_equal.
Proof.
  induction ts as [|[s0 so0] ts IH]; intro H; cbn [Spec.pi_inst.pi_fix_ask] in H.
  - discriminate H.
  - destruct (SEQB so0 ty) eqn:Eb.
    + destruct (q [] (TSK g) s0) as [| |why] eqn:Eq.
      * injection H as <-. exists so0. split; [left; reflexivity|]. split; assumption.
      * destruct (IH H) as (so & H1 & H2 & H3). exists so.
        split; [right; exact H1|]. split; assumption.
      * discriminate H.
    + destruct (IH H) as (so & H1 & H2 & H3). exists so.
      split; [right; exact H1|]. split; assumption.
Qed.

Lemma fix_search_some t q D g ty n m s :
  PFS t q D g ty n (PASL D m) = pi_ok (Some s) ->
  exists k so, In (s, so) (PNEW (PASL D k) (PAA D (PASL D k))) /\ SEQB so ty = true
    /\ q [] (TSK g) s = Spec.base_decide.d_equal.
Proof.
  revert m. induction n as [|n IH]; intros m H; cbn [Spec.pi_inst.pi_fix_search] in H.
  - discriminate H.
  - cbv zeta in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (r & Hr & H1). cbv beta in H1.
    destruct r as [s'|].
    + injection H1 as <-. destruct (fix_ask_some _ _ _ _ _ _ Hr) as (so & H2 & H3 & H4).
      exists m, so. split; [exact H2|]. split; assumption.
    + exact (IH (S m) H1).
Qed.

Lemma plan_in t q size D pl g o :
  PPLAN t q size D = pi_ok pl -> In (g, o) pl ->
  exists ty, In (g, ty) (Spec.base_instance.inst_sks D) /\
    forall s, o = Some s ->
      exists k so, In (s, so) (PNEW (PASL D k) (PAA D (PASL D k))) /\ SEQB so ty = true
        /\ q [] (TSK g) s = Spec.base_decide.d_equal.
Proof.
  intros H Hin. unfold Spec.pi_inst.pi_plan in H.
  destruct (Proofs.pi_inst.pi_map_in _ _ _ H _ Hin) as ([g0 ty0] & Hp & Hf).
  destruct (Proofs.pi_inst.pib_inv _ _ _ Hf) as (r & Hr & E). cbv beta in E.
  cbn [fst snd] in Hr, E.
  injection E as <- <-. exists ty0. split; [exact Hp|].
  intros s ->. exact (fix_search_some t q D g0 ty0 size 0 s Hr).
Qed.

Lemma plan_keys t q size D pl :
  PPLAN t q size D = pi_ok pl -> map fst pl = map fst (Spec.base_instance.inst_sks D).
Proof.
  intro H. unfold Spec.pi_inst.pi_plan in H.
  refine (Proofs.pi_inst.pi_map_key _ fst fst _ _ _ H).
  intros a b Hf. destruct (Proofs.pi_inst.pib_inv _ _ _ Hf) as (r & _ & E). cbv beta in E.
  injection E as <-. reflexivity.
Qed.

Lemma prep_full dY fuel size M t YT DO pl :
  Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t = pi_ok (YT, (DO, pl)) ->
  exists YA,
    Spec.pi_repr.repr_tables En2_eq_dec Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      dY fuel (Spec.base_mapping.map_dst M) tt t = Spec.pi_repr.rr_ok YT /\
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec
      (Spec.base_mapping.map_dst M)
      (Spec.base_collage.inst_collage
         (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t))
      YT = Spec.base_talg.ta_ok YA /\
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
      Spec.base_talg.empty_set_eq_dec Obj_eq_dec M YT YA = Spec.delta_inst.dl_ok DO /\
    PPLAN t (Spec.delta_inst.delta_question V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
               Empty_set Obj V_eq_dec Fk1_eq_dec Att1_eq_dec M YT
               (Spec.base_decide.ask
                  (dY fuel (Spec.base_collage.inst_collage
                     (Spec.pi_repr.repr_pres (Spec.base_mapping.map_dst M) tt t)))))
      size (Spec.delta_inst.dlo_pres DO) = pi_ok pl.
Proof.
  intro H. unfold Spec.pi_inst.pi_prep in H. cbv zeta in H.
  match type of H with
  | context [match ?x with Spec.pi_repr.rr_stop _ => _ | Spec.pi_repr.rr_ok _ => _ end] =>
      destruct x as [YT0|w] eqn:E1
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x as [YA|w] eqn:E2
  end; [|discriminate H].
  match type of H with
  | context [match ?x with Spec.delta_inst.dl_stop _ => _ | Spec.delta_inst.dl_ok _ => _ end] =>
      destruct x as [DO0|w] eqn:E3
  end; [|discriminate H].
  cbv zeta in H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pl0 & Hpl & H4). cbv beta in H4.
  injection H4 as <- <- <-. exists YA.
  split; [first [exact E1|reflexivity]|]. split; [first [exact E2|reflexivity]|].
  split; [first [exact E3|reflexivity]|exact Hpl].
Qed.

(* ------------------------------------------------------------------ *)
(* Small list facts.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma kl_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) v :
  Spec.base_saturate.key_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k0 v0] l IH]; intro H; cbn [Spec.base_saturate.key_lookup] in H.
  - discriminate H.
  - destruct (dec k k0) as [<-|N].
    + injection H as <-. left. reflexivity.
    + right. exact (IH H).
Qed.

Lemma gather {K : Type} IP (l : list K) (Q : K -> list (Obj * Ty) -> Prop) :
  (forall k J1 J2, incl J1 J2 -> Q k J1 -> Q k J2) ->
  (forall k, In k l -> exists J, ACCL IP J /\ Q k J) ->
  exists J, ACCL IP J /\ forall k, In k l -> Q k J.
Proof.
  intros Hm. induction l as [|k0 l IH]; intro H.
  - exists []. split; [intros p []|intros k []].
  - destruct (H k0 (or_introl eq_refl)) as (J0 & A0 & Q0).
    destruct (IH (fun k Hk => H k (or_intror Hk))) as (J1 & A1 & Q1).
    exists (J0 ++ J1). split; [apply accl_app; assumption|].
    intros k [<-|Hk].
    + exact (Hm _ _ _ (incl_appl J0 J1) Q0).
    + exact (Hm _ _ _ (incl_appr J0 J1) (Q1 k Hk)).
Qed.

(* choose_rows, with every key of the assignment satisfying Q. *)
Lemma choose_rows2 IT gs (Q : Spec.delta_inst.delta_row En1 -> nat -> Prop) :
  (forall r en, In (r, en) gs -> fst r = en) ->
  (forall r en, In (r, en) gs ->
     exists x, In x (Spec.base_saturate.sat_en En1_eq_dec IT en) /\ Q r x) ->
  exists a,
    In a (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) /\
    (forall r en, In (r, en) gs ->
      exists x, Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some x) /\
    (forall r x, Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some x ->
      Q r x).
Proof.
  intros Hfst H.
  destruct (fin_choice (pi_row_eq_dec En1_eq_dec) 0 (map fst gs)
              (fun r x => In x (Spec.base_saturate.sat_en En1_eq_dec IT (fst r)) /\ Q r x))
    as (f & Hf).
  { intros r Hr. apply in_map_iff in Hr. destruct Hr as ([r0 en0] & E & Hin).
    cbn in E. subst r0. rewrite (Hfst r en0 Hin). exact (H r en0 Hin). }
  exists (map (fun p => (fst p, f (fst p))) gs). split; [|split].
  - apply pi_choices_complete. intros r en Hin.
    assert (Hr : In r (map fst gs)) by (apply in_map_iff; exists (r, en); auto).
    rewrite <- (Hfst r en Hin). exact (proj1 (Hf r Hr)).
  - intros r en Hin.
    assert (Hr : In r (map fst gs)) by (apply in_map_iff; exists (r, en); auto).
    exists (f r). exact (key_lookup_map_f _ f gs r Hr).
  - intros r x Hk. apply kl_in in Hk. apply in_map_iff in Hk.
    destruct Hk as ([r0 e0] & E & Hin). cbn [fst] in E. injection E as <- <-.
    assert (Hr : In r0 (map fst gs)) by (apply in_map_iff; exists (r0, e0); auto).
    exact (proj2 (Hf r0 Hr)).
Qed.

Lemma gen_imgs_rev IT a gens r u :
  Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a
    = pi_ok gens ->
  Spec.base_term_type.assoc_lookup (pi_row_eq_dec En1_eq_dec) r gens = Some u ->
  exists i, Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some i
    /\ Spec.base_saturate.sat_repr IT i = Some u.
Proof.
  revert gens. induction a as [|[r0 i0] a IH]; intros gens H Hk.
  - cbn in H. injection H as <-. cbn in Hk. discriminate Hk.
  - unfold Spec.pi_inst.pi_gen_imgs in H.
    destruct (Proofs.pi_inst.pi_map_cons_inv _ _ _ _ H) as (b & bs' & -> & Fa & Fl).
    cbn [fst snd] in Fa.
    destruct (Spec.base_saturate.sat_repr IT i0) as [u0|] eqn:ER; [|discriminate Fa].
    injection Fa as <-.
    cbn [Spec.base_saturate.key_lookup].
    cbn [Spec.base_term_type.assoc_lookup fst snd] in Hk.
    destruct (pi_row_eq_dec En1_eq_dec r r0) as [E|N].
    + injection Hk as <-. exists i0. split; [reflexivity|exact ER].
    + exact (IH bs' Fl Hk).
Qed.

(* ------------------------------------------------------------------ *)
(* The null images of a candidate: an invariant of pi_apply_plan.       *)
(* ------------------------------------------------------------------ *)

Local Abbreviation PAP := (Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).

Lemma apply_plan_inv t D IP gens ch
    (R : Spec.base_talg.talg_gen Empty_set Att2 ->
         Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop) pl acc sks :
  PAP t D IP gens ch pl acc = pi_ok sks ->
  (forall g v, In (g, v) acc -> R g v) ->
  (forall g iv, In (g, None) pl ->
     Spec.base_saturate.key_lookup (pi_ygen_eq_dec Att2_eq_dec) g ch = Some iv ->
     R g (snd iv)) ->
  (forall g u acc' v, In (g, Some u) pl ->
     (forall g' v', In (g', v') acc' -> R g' v') ->
     Spec.base_transform.tf_apply (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
       (Spec.base_transform.Build_transform D IP gens acc') u = inl v ->
     R g v) ->
  (forall g v, In (g, v) sks -> R g v) /\ map fst sks = map fst acc ++ map fst pl.
Proof.
  revert acc. induction pl as [|[g [u|]] pl IH]; intros acc H Hacc Hfree Hfix;
    cbn [Spec.pi_inst.pi_apply_plan] in H.
  - injection H as <-. split; [exact Hacc|]. rewrite app_nil_r. reflexivity.
  - match type of H with
    | context [match ?x with inl _ => _ | inr _ => _ end] => destruct x as [v|m] eqn:Ev
    end; [|discriminate H].
    destruct (IH (acc ++ [(g, v)]) H) as [H1 H2].
    + intros g' v' Hin. apply in_app_or in Hin.
      destruct Hin as [Hin|[E|[]]]; [exact (Hacc _ _ Hin)|].
      injection E as <- <-. exact (Hfix g u acc v (or_introl eq_refl) Hacc Ev).
    + intros g' iv Hin Hk. exact (Hfree g' iv (or_intror Hin) Hk).
    + intros g' u' acc' v' Hin. exact (Hfix g' u' acc' v' (or_intror Hin)).
    + split; [exact H1|]. rewrite H2, map_app. cbn [map fst]. rewrite <- app_assoc.
      reflexivity.
  - match type of H with
    | context [match ?x with Some _ => _ | None => _ end] => destruct x as [iv|] eqn:Ek
    end; [|discriminate H].
    destruct (IH (acc ++ [(g, snd iv)]) H) as [H1 H2].
    + intros g' v' Hin. apply in_app_or in Hin.
      destruct Hin as [Hin|[E|[]]]; [exact (Hacc _ _ Hin)|].
      injection E as <- <-. exact (Hfree g iv (or_introl eq_refl) Ek).
    + intros g' iv' Hin Hk. exact (Hfree g' iv' (or_intror Hin) Hk).
    + intros g' u' acc' v' Hin. exact (Hfix g' u' acc' v' (or_intror Hin)).
    + split; [exact H1|]. rewrite H2, map_app. cbn [map fst]. rewrite <- app_assoc.
      reflexivity.
Qed.

Lemma kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k0 v0] l IH]; [reflexivity|].
  cbn [Spec.base_saturate.key_lookup Spec.base_term_type.assoc_lookup].
  destruct (dec k k0); [reflexivity|exact IH].
Qed.

Lemma al_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) v :
  Spec.base_term_type.assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  intro H. exact (Proofs.base_term_type.maps_to_in _ _ _
    (Proofs.base_term_type.lk_some dec l k v H)).
Qed.

Lemma in_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) k (l : list (K * X)) v :
  In (k, v) l -> exists v', Spec.base_term_type.assoc_lookup dec k l = Some v'
    /\ Spec.base_term_type.maps_to l k v'.
Proof.
  intro H.
  destruct (Proofs.base_term_type.has_key_lookup dec l k (ex_intro _ v H)) as (v' & Hv).
  exists v'. split; [exact Hv|exact (Proofs.base_term_type.lk_some dec l k v' Hv)].
Qed.

Lemma gen_imgs_fwd IT a gens r i :
  Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a
    = pi_ok gens ->
  Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r a = Some i ->
  exists u, Spec.base_term_type.assoc_lookup (pi_row_eq_dec En1_eq_dec) r gens = Some u.
Proof.
  revert gens. induction a as [|[r0 i0] a IH]; intros gens H Hk.
  - cbn in Hk. discriminate Hk.
  - unfold Spec.pi_inst.pi_gen_imgs in H.
    destruct (Proofs.pi_inst.pi_map_cons_inv _ _ _ _ H) as (b & bs' & -> & Fa & Fl).
    cbn [fst snd] in Fa.
    destruct (Spec.base_saturate.sat_repr IT i0) as [u0|] eqn:ER; [|discriminate Fa].
    injection Fa as <-.
    cbn [Spec.base_saturate.key_lookup] in Hk.
    cbn [Spec.base_term_type.assoc_lookup fst snd].
    destruct (pi_row_eq_dec En1_eq_dec r r0) as [E|N].
    + exists u0. reflexivity.
    + exact (IH bs' Fl Hk).
Qed.

Lemma rows_en (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) x en r :
  In (x, (en, r)) (Spec.base_saturate.sat_rows IT) ->
  In x (Spec.base_saturate.sat_en En1_eq_dec IT en).
Proof.
  intro H. unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of.
  rewrite map_map. apply in_map_iff. exists (x, (en, r)). split; [reflexivity|].
  apply filter_In. split; [exact H|]. cbn [fst snd].
  destruct (En1_eq_dec en en) as [_|n]; [reflexivity|exact (False_ind _ (n eq_refl))].
Qed.

Lemma cand_inv2 t D IP IT pl a ch T :
  PCAND t D IP IT pl a ch = pi_ok T ->
  exists gens sks,
    Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a
      = pi_ok gens /\
    PAP t D IP gens ch pl [] = pi_ok sks /\
    T = Spec.base_transform.Build_transform D IP gens sks.
Proof.
  unfold Spec.pi_inst.pi_candidate. intro H.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (gens & Hg & H1). cbv beta in H1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (sks & Hs & H2). cbv beta in H2.
  injection H2 as <-. exists gens, sks. split; [exact Hg|]. split; [exact Hs|reflexivity].
Qed.

Lemma sig_inst_collage {V' Ty' En' Sym' Fk' Att' Gen' Sk' Obj' : Type}
    (X : Spec.base_instance.inst_pres V' Ty' En' Sym' Fk' Att' Gen' Sk' Obj') :
  Spec.base_collage.col_sig (Spec.base_collage.inst_collage X)
  = Spec.base_collage.col_sig (@Spec.base_collage.sch_collage V' Ty' En' Sym' Fk' Att' Gen' Sk' Obj'
      (Spec.base_instance.inst_sch X)).
Proof. reflexivity. Qed.

Lemma sig_sch_collage_ts {V' Ty' En' Sym' Fk' Att' Gen1 Sk1 Gen2 Sk2 Obj' : Type}
    (S1 S2 : Spec.base_schema.schema V' Ty' En' Sym' Fk' Att' Obj') :
  Spec.base_schema.sch_ts S1 = Spec.base_schema.sch_ts S2 ->
  Spec.base_collage.col_sig (@Spec.base_collage.sch_collage V' Ty' En' Sym' Fk' Att' Gen1 Sk1 Obj' S1)
  = Spec.base_collage.col_sig (@Spec.base_collage.sch_collage V' Ty' En' Sym' Fk' Att' Gen2 Sk2 Obj' S2).
Proof. intro H. cbn [Spec.base_collage.sch_collage Spec.base_collage.col_sig]. rewrite H. reflexivity. Qed.

Lemma sig_sch_collage_ts2 {V' Ty' Sym' Obj' En1' Fk1' Att1' Gen1 Sk1 En2' Fk2' Att2' Gen2 Sk2 : Type}
    (S1 : Spec.base_schema.schema V' Ty' En1' Sym' Fk1' Att1' Obj')
    (S2 : Spec.base_schema.schema V' Ty' En2' Sym' Fk2' Att2' Obj') :
  Spec.base_schema.sch_ts S1 = Spec.base_schema.sch_ts S2 ->
  Spec.base_collage.col_sig (@Spec.base_collage.sch_collage V' Ty' En1' Sym' Fk1' Att1' Gen1 Sk1 Obj' S1)
  = Spec.base_collage.col_sig (@Spec.base_collage.sch_collage V' Ty' En2' Sym' Fk2' Att2' Gen2 Sk2 Obj' S2).
Proof. intro H. cbn [Spec.base_collage.sch_collage Spec.base_collage.col_sig]. rewrite H. reflexivity. Qed.

Local Ltac inJ := intros ? ?;
  repeat (apply in_or_app; first [left; assumption | right]); try assumption.

(* ------------------------------------------------------------------ *)
(* The assembly, for one part, given the two unproved spec Props.       *)
(* ------------------------------------------------------------------ *)

Lemma part_complete
  (PVC : Spec.pi_values_complete.pi_values_complete)
  (DPF : Spec.delta_pres_decider_faithful.delta_pres_decider_faithful)
  fk_var dI dY fuel size M IP o P h :
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      fk_var dI dY fuel size M IP o ->
    In P (Spec.pi_inst.po_parts o) ->
    Spec.pi_universal.pu_tf_valid
      (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
      (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
      (pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
         Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
      (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) IP h ->
    exists a,
      In a (Spec.pi_inst.pp_elems P) /\
      Spec.pi_universal.pu_tf_same
        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
        (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
        (pic_eq java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
           Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP)
        (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)) h
        (Spec.pi_inst.pe_tf a).
Proof.
  intros HE HS HP Hv.
  destruct HS as (Hsw1 & Hsw2 & Hts & Hmwf & HrM & Hsch & Hiwf & HdI & HdY & Hpi).
  destruct (part_inv2 dI dY fuel size M IP o Hpi) as (IT & HSat & HPs).
  destruct (HPs P HP) as (t & YT & DO & pl & vs & ncs & Hprep & HD & Ht & Hpl & Hfree
    & Hncs & Helems).
  rewrite HD in Hv |- *.
  destruct (prep_full dY fuel size M t YT DO pl Hprep) as (YA & E1 & E2 & E3 & Hplan).
  set (D := Spec.delta_inst.dlo_pres DO) in *.
  assert (HschD : Spec.base_instance.inst_sch D = Spec.base_mapping.map_src M)
    by exact (proj1 (Proofs.delta_null_types.dnt_delta_out _ _ _ _ _ _ _ _ _ _ _ _
                       _ _ _ _ E3)).
  pose proof (Proofs.pi_apply_all_sorted.paas_delta_gens _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ E3) as Hfst.
  pose proof (Proofs.pi_apply_all_sorted.pi_apply_all_sorted_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel M t YT YA DO E1 E2 E3) as PAS.
  cbv zeta in PAS. destruct PAS as (_ & _ & PA3).
  assert (HswI : Spec.base_schema_check.sch_wf java_tys obj_test
                   (Spec.base_instance.inst_sch IP)) by (rewrite Hsch; exact Hsw1).
  (* I's tables present I *)
  assert (HPr : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec
                 Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP IT).
  { pose proof HSat as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
                (Spec.base_collage.inst_collage IP)) as [Zs|w] eqn:HZ;
      [|cbn in HS'; discriminate HS'].
    destruct (dI fuel Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    pose proof (HdI fuel Zs q [] Hq (fun p Hp => False_ind _ Hp)) as HA.
    rewrite Proofs.pi_values_complete.pvc_declare_nil in HA.
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      En1_eq_dec dI fuel IP Zs q IT HZ Hq HA HSat). }
  destruct HPr as (HN & _ & Hall & _).
  pose proof Hv as Hv0.
  destruct Hv as (Hsrc & Hdst & Hgen & Hsk & Hresp).
  assert (HdeclA : ACCL IP (Spec.pi_inst.po_declared o)).
  { intros p Hp. exact (Proofs.pi_declared_accepted.pi_declared_accepted_proof
      V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o
      Hpi p Hp). }
  (* the generators: a row for each *)
  assert (HGQ : forall r en, In (r, en) (Spec.base_instance.inst_gens D) ->
    exists x, In x (Spec.base_saturate.sat_en En1_eq_dec IT en) /\
      (forall w u, Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) h r = Some w ->
         Spec.base_saturate.sat_repr IT x = Some u -> PVJ IP [] w u)).
  { intros r en Hin.
    destruct (in_maps (pi_row_eq_dec En1_eq_dec) r _ en Hin) as (en' & _ & Hm).
    assert (Een : en' = en).
    { rewrite <- (Hfst r en Hin). exact (eq_sym (Hfst r en'
        (Proofs.base_term_type.maps_to_in _ _ _ Hm))). }
    subst en'.
    destruct (Hgen r en Hm) as (u & Hu & Hus).
    pose proof (Proofs.sort_with_check_agree.swc_sort_with_has_sort java_tys obj_test
      V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec IP [] u (inr en) HswI Hiwf (fun p Hp => False_ind _ Hp) Hus)
      as Hhs.
    pose proof (Proofs.pi_values_complete.pvc_hso_en V Ty Sym En1 Fk1 Att1 Gen Sk Obj Cls
      java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec IP u en Hhs) as Hen.
    destruct (Hall en u Hen) as (x & r' & _ & Hrow & Hprov).
    exists x. split; [exact (rows_en IT x en r' Hrow)|].
    intros w u2 Hw Hr2. rewrite Hu in Hw. injection Hw as <-.
    unfold Spec.base_saturate.sat_repr in Hr2.
    rewrite (Proofs.pi_values_complete.pvc_kl_nodup _ _ _ HN Hrow) in Hr2.
    injection Hr2 as <-.
    rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof,
      Proofs.pi_values_complete.pvc_declare_nil.
    exact Hprov. }
  destruct (choose_rows2 IT (Spec.base_instance.inst_gens D) _ Hfst HGQ)
    as (a & Ha & Hakeys & HaQ).
  (* the free nulls: a listed value for each *)
  assert (HFQ : forall g, In g (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj pl) ->
    exists ty l i v,
      Spec.base_saturate.key_lookup (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) g
        (Spec.base_instance.inst_sks D) = Some ty /\
      Spec.base_saturate.key_lookup Ty_eq_dec ty vs = Some l /\
      nth_error l i = Some v /\
      (exists J, ACCL IP J /\
         forall w, Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) h g = Some w ->
           PVJ IP J w v)).
  { intros g Hg.
    assert (Hvs : Spec.pi_inst.po_values o = Some vs)
      by (apply Hfree; intro E; rewrite E in Hg; destruct Hg).
    unfold Spec.pi_inst.pi_free in Hg.
    apply in_map_iff in Hg. destruct Hg as ([g0 o0] & Eg & Hg).
    cbn [fst] in Eg. subst g0.
    apply filter_In in Hg. destruct Hg as [Hg Ho].
    destruct o0 as [s0|]; [discriminate Ho|].
    destruct (plan_in _ _ _ _ _ _ _ Hplan Hg) as (ty & Hty & _).
    destruct (in_maps (pi_ygen_eq_dec Att2_eq_dec) g _ ty Hty) as (ty' & Hal & Hm).
    destruct (Hsk g ty' Hm) as (w & Hw & Hws).
    assert (HsI : Spec.pi_universal.pu_sortI java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec IP o w = Some (inl ty')).
    { exact (Proofs.declare_monotone.declare_monotone_sort_with_proof _ _ _ _ _ _ _ _ _ _
        java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP [] (Spec.pi_inst.po_declared o)
        w (inl ty') (fun p Hp => False_ind _ Hp) Hws). }
    destruct (PVC V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
      size M IP o vs ty' w HE HdI HswI Hiwf Hpi Hvs HsI) as (us & v & Hus & Hv & Heq).
    destruct (In_nth_error us v Hv) as (i & Hi).
    exists ty', us, i, v. split; [rewrite kl_al; exact Hal|].
    split; [exact Hus|]. split; [exact Hi|].
    exists (Spec.pi_inst.po_declared o ++ Spec.pi_universal.pu_term_values java_tys
              obj_test Ty_eq_dec (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                (Spec.base_collage.inst_collage IP))) [w; v]).
    split.
    - apply accl_app; [exact HdeclA|].
      intros p Hp. unfold Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. exact (proj2 Hp).
    - intros w' Hw'. rewrite Hw in Hw'. injection Hw' as <-. exact Heq. }
  destruct (choose_nulls t D vs _ ncs _ Hncs HFQ) as (c & Hc & Hcf & HcQ).
  destruct (gather IP c (fun k J =>
      forall w, Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) h (fst k) = Some w ->
        PVJ IP J w (snd (snd k))))
    as (Jfree & HJfree & QFJ).
  { intros k J1 J2 Hi Hk w Hw. exact (picR_lift IP J1 J2 _ _ Hi (Hk w Hw)). }
  { intros [g [i v]] Hk. exact (HcQ g i v Hk). }
  (* sorts of h's images, and its equations, each with one list declared *)
  destruct (gather IP (Spec.base_instance.inst_gens D) (fun k J =>
      forall u s, Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) h (fst k) = Some u ->
        pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u = Some s ->
        SOJ IP J u = Some s))
    as (Jg & HJg & QGJ).
  { intros k J1 J2 Hi Hk u s Hu Hs. exact (sortJ_lift IP J1 J2 u s Hi (Hk u s Hu Hs)). }
  { intros k _.
    destruct (Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) h (fst k))
      as [u|] eqn:Hu; [|exists []; split; [intros p []|intros u' s' Hu'; discriminate Hu']].
    destruct (pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u) as [s|] eqn:Hs;
      [|exists []; split; [intros p []|intros u' s' Hu' Hs'; injection Hu' as <-;
          rewrite Hs in Hs'; discriminate Hs']].
    destruct (pic_sort_J IP u s Hs) as (J & HJ & HJs).
    exists J. split; [exact HJ|]. intros u' s' Hu' Hs'. try rewrite Hu in Hu'.
    injection Hu' as <-. rewrite Hs in Hs'. injection Hs' as <-. exact HJs. }
  destruct (gather IP (Spec.base_instance.inst_sks D) (fun k J =>
      forall u s, Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) h (fst k) = Some u ->
        pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u = Some s ->
        SOJ IP J u = Some s))
    as (Js & HJs & QSJ).
  { intros k J1 J2 Hi Hk u s Hu Hs. exact (sortJ_lift IP J1 J2 u s Hi (Hk u s Hu Hs)). }
  { intros k _.
    destruct (Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) h (fst k))
      as [u|] eqn:Hu; [|exists []; split; [intros p []|intros u' s' Hu'; discriminate Hu']].
    destruct (pic_sort java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
          Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP u) as [s|] eqn:Hs;
      [|exists []; split; [intros p []|intros u' s' Hu' Hs'; injection Hu' as <-;
          rewrite Hs in Hs'; discriminate Hs']].
    destruct (pic_sort_J IP u s Hs) as (J & HJ & HJs').
    exists J. split; [exact HJ|]. intros u' s' Hu' Hs'. try rewrite Hu in Hu'.
    injection Hu' as <-. rewrite Hs in Hs'. injection Hs' as <-. exact HJs'. }
  destruct (gather IP (Spec.base_instance.inst_eqs D) (fun e J =>
      exists l r, Spec.base_transform_check.tfc_images (pi_row_eq_dec En1_eq_dec)
        (pi_ygen_eq_dec Att2_eq_dec) h e l r /\ PVJ IP J l r))
    as (Je & HJe & QEJ).
  { intros e J1 J2 Hi (l & r & Hlr & Hp). exists l, r.
    split; [exact Hlr|exact (picR_lift IP J1 J2 _ _ Hi Hp)]. }
  { intros e He. rewrite <- Hsrc in He.
    destruct (Hresp e He) as (l & r & Hlr & Hq).
    destruct (pic_eq_picR IP l r Hq) as (J & HJ & Hp).
    exists J. split; [exact HJ|]. exists l, r. split; [exact Hlr|exact Hp]. }
  (* sorts of D and of y(t) are those of I *)
  assert (HsD : Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                  (Spec.base_collage.inst_collage D))
              = Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                  (Spec.base_collage.inst_collage IP))).
  { rewrite (sig_inst_collage D), (sig_inst_collage IP). f_equal.
    apply sig_sch_collage_ts2. rewrite HschD, Hsch. reflexivity. }
  assert (HsY : Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                  (Spec.base_collage.inst_collage
                     (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set
                        Obj (Spec.base_mapping.map_dst M) tt t)))
              = Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                  (Spec.base_collage.inst_collage IP))).
  { rewrite (sig_inst_collage IP). rewrite (sig_inst_collage (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set
                        Obj (Spec.base_mapping.map_dst M) tt t)). f_equal.
    apply sig_sch_collage_ts2. rewrite Hsch, Hts. reflexivity. }
  set (Jfixed := flat_map (fun p =>
      match snd p with
      | Some s => Spec.delta_pres_decider_faithful.dpf_y_values java_tys obj_test Ty_eq_dec M t
          ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
               (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                  (Spec.base_collage.inst_collage D))) [TSK (fst p); s]
      | None => []
      end) pl).
  assert (HJfixed : ACCL IP Jfixed).
  { intros p Hp. unfold Jfixed in Hp. apply in_flat_map in Hp.
    destruct Hp as ([g [s|]] & _ & Hp); [|destruct Hp].
    cbn [snd fst] in Hp. apply in_app_or in Hp. destruct Hp as [Hp|Hp].
    - unfold Spec.delta_pres_decider_faithful.dpf_y_values,
        Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. destruct Hp as [_ Hp]. rewrite HsY in Hp. exact Hp.
    - unfold Spec.pi_universal.pu_term_values in Hp.
      apply filter_In in Hp. destruct Hp as [_ Hp]. rewrite HsD in Hp. exact Hp. }
  set (Jstar := Jg ++ Js ++ Je ++ Jfree ++ Jfixed).
  assert (HJstar : ACCL IP Jstar).
  { unfold Jstar. repeat apply accl_app; assumption. }
  (* h is valid, judged in I with Jstar declared *)
  assert (VAL : Spec.pi_universal.pu_tf_valid (pi_row_eq_dec En1_eq_dec)
      (pi_ygen_eq_dec Att2_eq_dec) (fun u => SOJ IP Jstar u)
      (fun u v => PVJ IP Jstar u v) D IP h).
  { split; [exact Hsrc|]. split; [exact Hdst|]. split; [|split].
    - intros g en Hm. destruct (Hgen g en Hm) as (u & Hu & Hus). exists u.
      split; [exact Hu|].
      refine (sortJ_lift IP Jg Jstar u _ _ (QGJ (g, en) _ u _ Hu Hus)).
      + unfold Jstar. inJ.
      + exact (Proofs.base_term_type.maps_to_in _ _ _ Hm).
    - intros g ty Hm. destruct (Hsk g ty Hm) as (u & Hu & Hus). exists u.
      split; [exact Hu|].
      refine (sortJ_lift IP Js Jstar u _ _ (QSJ (g, ty) _ u _ Hu Hus)).
      + unfold Jstar. inJ.
      + exact (Proofs.base_term_type.maps_to_in _ _ _ Hm).
    - intros e He. rewrite Hsrc in He.
      destruct (QEJ e He) as (l & r & Hlr & Hp). exists l, r. split; [exact Hlr|].
      refine (picR_lift IP Je Jstar _ _ _ Hp). unfold Jstar. inJ. }
  (* the candidate following h *)
  assert (Hac : In (a, c) (flat_map (fun a0 => map (fun ch => (a0, ch)) ncs)
     (Spec.pi_inst.pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT
        (Spec.base_instance.inst_gens D)))).
  { apply in_flat_map. exists a. split; [exact Ha|].
    apply in_map_iff. exists c. split; [reflexivity|exact Hc]. }
  destruct (pi_elems_complete _ _ _ _ _ _ _ _ Helems a c Hac) as (T & HT & k & Hk & Hin).
  destruct (cand_inv2 _ _ _ _ _ _ _ _ HT) as (gens & sks & Hgens & Hsks & ET).
  assert (GP : forall r u1 u2,
      Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) h r = Some u1 ->
      Spec.base_term_type.assoc_lookup (pi_row_eq_dec En1_eq_dec) r gens = Some u2 ->
      PVJ IP Jstar u1 u2).
  { intros r u1 u2 H1 H2.
    destruct (gen_imgs_rev IT a gens r u2 Hgens H2) as (i & Hi & Hr).
    refine (picR_lift IP [] Jstar _ _ _ (HaQ r i Hi u1 u2 H1 Hr)). intros p []. }
  pose proof (Proofs.prov_eq_cong_declared.prov_eq_cong_declared_proof V Ty En1 Sym Fk1 Att1
    (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Empty_set Att2) Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec (pi_row_eq_dec En1_eq_dec)
    (pi_ygen_eq_dec Att2_eq_dec) Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec h) as PCD.
  rewrite Hsrc, Hdst in PCD.
  assert (HschDI : Spec.base_instance.inst_sch D = Spec.base_instance.inst_sch IP)
    by (rewrite HschD, Hsch; reflexivity).
  destruct (apply_plan_inv t D IP gens c (fun g v => exists w,
      Spec.base_transform.tf_sk_img (pi_ygen_eq_dec Att2_eq_dec) h g = Some w /\
      PVJ IP Jstar w v) pl [] sks Hsks) as (HR & Hkeys).
  { intros g v []. }
  { intros g iv Hg Hkl. pose proof (kl_in _ g c iv Hkl) as Hgc. destruct iv as [i v].
    destruct (plan_in _ _ _ _ _ _ _ Hplan Hg) as (ty & Hty & _).
    destruct (in_maps (pi_ygen_eq_dec Att2_eq_dec) g _ ty Hty) as (ty' & _ & Hm).
    destruct (Hsk g ty' Hm) as (w & Hw & _).
    exists w. split; [exact Hw|].
    refine (picR_lift IP Jfree Jstar _ _ _ (QFJ (g, (i, v)) Hgc w Hw)).
    unfold Jstar. inJ. }
  { intros g u acc' v Hg Hacc' Happ.
    destruct (plan_in _ _ _ _ _ _ _ Hplan Hg) as (ty & Hty & Hfx).
    destruct (Hfx u eq_refl) as (n & so & Hnew & Hsq & Hd).
    pose proof (PA3 n g ty u so Hty Hnew Hsq) as Hqok.
    pose proof (DPF V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO [] (TSK g) u
      Hsw1 Hsw2 Hts Hmwf HdY E1 E2 E3 Hqok Hd) as Hdpf.
    unfold Spec.pi_universal.pu_eq_with, Spec.pi_universal.pu_th_with in Hdpf.
    rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hdpf.
    assert (HjsD : incl (Spec.delta_pres_decider_faithful.dpf_y_values java_tys obj_test
          Ty_eq_dec M t
        ++ Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
             (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig
                (Spec.base_collage.inst_collage D))) [TSK g; u]) Jstar).
    { intros p Hp. unfold Jstar. do 4 (apply in_or_app; right).
      unfold Jfixed. apply in_flat_map. exists (g, Some u). split; [exact Hg|exact Hp]. }
    destruct (in_maps (pi_ygen_eq_dec Att2_eq_dec) g _ ty Hty) as (ty' & _ & Hm).
    destruct (Hsk g ty' Hm) as (w & Hw & _).
    destruct (PCD _ Jstar HschDI VAL HjsD (TSK g) u Hdpf) as (w1 & u1 & Hw1 & Hu1 & Hp1).
    assert (Ew : Spec.base_transform.tf_apply (pi_row_eq_dec En1_eq_dec)
        (pi_ygen_eq_dec Att2_eq_dec) h (TSK g) = inl w).
    { cbn [Spec.base_transform.tf_apply].
      first [rewrite Hw; reflexivity
            | unfold Spec.base_transform.tf_sk_img in Hw; rewrite Hw; reflexivity
            | cbn; unfold Spec.base_transform.tf_sk_img in Hw; rewrite Hw; reflexivity]. }
    rewrite Ew in Hw1. injection Hw1 as <-.
    destruct (pvj_ws IP Jstar _ _ Hp1) as (s1 & _ & Hs1).
    pose proof (TFC h (Spec.base_transform.Build_transform D IP gens acc') (THJ IP Jstar)
      (fun r u1' u2' H1 H2 => GP r u1' u2' H1 H2)) as HT1.
    assert (HT2 : PVJ IP Jstar u1 v).
    { refine (HT1 _ u u1 v s1 Hu1 Happ Hs1).
      intros s' u1' u2' H1 H2.
      destruct (Hacc' s' u2' (al_in _ s' acc' u2' H2)) as (w' & Hw' & Hp').
      rewrite H1 in Hw'. injection Hw' as <-. exact Hp'. }
    exists w. split; [exact Hw|].
    eapply Spec.base_decide_sound.pv_trans; [exact Hp1|exact HT2]. }
  (* it is kept *)
  assert (Hk1 : k = true).
  { refine (keep_true t fuel dI IP (Spec.pi_inst.po_declared o) h T Jstar k HdI HdeclA Hk
      _ Hresp HJstar _ _).
    - rewrite ET, Hsrc. reflexivity.
    - intros g u1 u2 H1 H2. rewrite ET in H2. exact (GP g u1 u2 H1 H2).
    - intros s u1 u2 H1 H2. rewrite ET in H2.
      destruct (HR s u2 (al_in _ s sks u2 H2)) as (w & Hw & Hp).
      rewrite H1 in Hw. injection Hw as <-. exact Hp. }
  exists (Spec.pi_inst.mk_pi_elem a (map (fun p => (fst p, fst (snd p))) c) T).
  split; [exact (Hin Hk1)|].
  cbn [Spec.pi_inst.pe_tf]. rewrite ET. split.
  - intros g en Hm.
    destruct (Hgen g en Hm) as (u1 & Hu1 & _).
    destruct (Hakeys g en (Proofs.base_term_type.maps_to_in _ _ _ Hm)) as (i & Hi).
    destruct (gen_imgs_fwd IT a gens g i Hgens Hi) as (u2 & Hu2).
    exists u1, u2. split; [exact Hu1|]. split; [exact Hu2|].
    apply picR_pic_eq. exists Jstar. split; [exact HJstar|]. exact (GP g u1 u2 Hu1 Hu2).
  - intros s ty Hm.
    assert (Hs : In s (map fst sks)).
    { rewrite Hkeys. cbn [map app].
      rewrite (plan_keys _ _ _ _ _ Hplan).
      apply in_map_iff. exists (s, ty).
      split; [reflexivity|exact (Proofs.base_term_type.maps_to_in _ _ _ Hm)]. }
    apply in_map_iff in Hs. destruct Hs as ([s0 v0] & Es & Hs). cbn [fst] in Es. subst s0.
    destruct (in_maps (pi_ygen_eq_dec Att2_eq_dec) s _ v0 Hs) as (v' & Hal & Hm').
    destruct (HR s v' (Proofs.base_term_type.maps_to_in _ _ _ Hm')) as (w & Hw & Hp).
    exists w, v'. split; [exact Hw|]. split; [exact Hal|].
    apply picR_pic_eq. exists Jstar. split; [exact HJstar|exact Hp].
Qed.

End PiC.

(* The statement, from the two spec facts it still rests on:
   pi_values_complete (the listing of values of I is complete) and
   delta_pres_decider_faithful (D's decider, as pi_prep builds it,
   answers "equal" only for equations provable in D). *)
Theorem pi_inst_complete_from :
  Spec.pi_values_complete.pi_values_complete ->
  Spec.delta_pres_decider_faithful.delta_pres_decider_faithful ->
  pi_inst_complete.
Proof.
  intros PVC DPF.
  unfold pi_inst_complete.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o
    P h HE HS HP Hv.
  eapply part_complete; eassumption.
Qed.

Print Assumptions pi_inst_complete_from.

Theorem pi_inst_complete_proof : Spec.pi_inst_complete.pi_inst_complete.
Proof.
  exact (pi_inst_complete_from Proofs.pi_values_complete.pi_values_complete_proof
           Proofs.delta_pres_decider_faithful.delta_pres_decider_faithful_proof).
Qed.

Print Assumptions pi_inst_complete_proof.
