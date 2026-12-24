(* Counterexample to piece rdec_sh_m_sch (Proofs/rel_delta_eq_eval_cv_sh_iface.v). rdec_sh_m_sch_false: ~ rdec_sh_m_sch.

   Input. Typeside: sorts ty, ty' (ty' external, every value accepted),
   constants c, d: ty, one equation [y: ty'] c = d. ty' has no closed
   term unless a literal of type ty' is declared.
     S: entity A, attributes n1 n2: A -> ty, equation v:A. v.n1 = v.n2.
     T: entities X, Y, attribute q: Y -> ty', equation v:Y. v.q = o'.
     F: A -> X, n1 -> c, n2 -> d.
     J: one row x1: X, no row of Y.
   F respects S's equation: c = d holds in T's collage in context v: X,
   by substituting o' (declared by T's equation) for y (FX_respects).
   Delta_F(J) has one row (A,0) with n1 = c and n2 = d. J has no Y row,
   so T's equation v.q = o' is instantiated at no row and JA (talg_of)
   has no equations and no nulls; P (co-eval's presentation) has no
   literals, so js = [] and ms = ims_col_values P = [] meet the incl
   hypothesis. In ims_talg_theory T JA [] nothing of type ty' is closed,
   so c = d is not provable there (bool model, not_cdX), yet the
   conclusion at S's equation, at the row (A,0), asks exactly that.

   The fault: ms covers P's literals and js only; the model's type side
   (ims_talg_theory) does not contain T's schema equations or their
   literals, while map_respects_eqs may use them. *)
From Stdlib Require Import List String Ascii Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_decide_auto
  Spec.base_term_type Spec.eval_coeval Spec.pi_coquery
  Proofs.base_decide_sound Proofs.base_decide_auto
  Examples.base_saturate_kit Examples.base_talg_kit Examples.delta_inst_kit
  Examples.pi_inst_kit Examples.eval_coeval_check_kit Examples.eval_coeval_kit
  Examples.rel_query_kit Examples.rel_delta_eq_eval_kit.
From CqlCoq Require Spec.rel_delta_eq_eval Spec.base_schema_check Spec.base_mapping_eqs Proofs.rel_delta_eq_eval_cv_sh_iface
  Proofs.base_schema_check Spec.base_mapping_check Proofs.base_mapping_check
  Spec.base_instance_check Proofs.base_instance_check Spec.delta_inst
  Spec.eval_inst Spec.eval_id_law Spec.pi_universal Spec.eval_coeval_pres
  Spec.base_inst_model_sound Spec.pi_inst
  Examples.rel_delta_eq_eval_met.
Import ListNotations.
Open Scope string_scope.
Import Examples.rel_delta_eq_eval_met.

Definition jtX : list (string * unit) := [("ty'", tt)].
Definition otX : unit -> string -> obj_verdict := fun _ _ => obj_ok.

Definition TyX : TS := mk_ts ["ty"; "ty'"]
  [("c", ([], "ty")); ("d", ([], "ty"))]
  [tseq [("y", "ty'")] (tcon "c") (tcon "d")].

Definition so' : STM := t_obj _ _ _ _ _ _ _ _ "o'" "ty'".

Definition SX : SCH := mk_sch TyX ["A"] []
  [("n1", ("A", "ty")); ("n2", ("A", "ty"))]
  [seq "v" "A" (satt "n1" (svar "v")) (satt "n2" (svar "v"))].
Definition TX : SCH := mk_sch TyX ["X"; "Y"] []
  [("q", ("Y", "ty'"))]
  [seq "v" "Y" (satt "q" (svar "v")) so'].
Definition FX : MP := mk_map SX TX [("A", "X")] []
  [("n1", ai "x" "X" (scon "c")); ("n2", ai "x" "X" (scon "d"))].
Definition JX : IP := mk_inst TX [("x1", "X")] [] [].


(* ------------------------------------------------------------------ *)
(* In the type algebra's theory (ms = []), c = d is not provable: a    *)
(* bool model. c is true, d is false; y: ty' has no closed value, so  *)
(* the one typeside equation (in context y: ty') never fires.         *)
(* ------------------------------------------------------------------ *)
Definition thX := Spec.base_inst_model_sound.ims_talg_theory (map_dst FX) (JA0 JX) [].
Abbreviation XTM := (Spec.base_talg.talg_term string string string string string string).
Abbreviation ED := Spec.base_talg.empty_set_eq_dec.
Abbreviation GDX := (Spec.base_talg.talg_gen_eq_dec sd sd).

Definition evX (rho : string -> bool) (t : XTM) : bool :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => rho x
  | t_sym _ _ _ _ _ _ _ _ f _ => if string_dec f "d" then false else true
  | _ => false
  end.
Definition goodX (G : list (string * (string + Empty_set))) : Prop :=
  forall x, sort_of sd sd sd ED ED ED GDX sd ED thX G (t_var _ _ _ _ _ _ _ _ x) <> Some (inl "ty'").

Ltac killif H := cbn in H;
  repeat match type of H with context [if ?b then _ else _] => destruct b end;
  try discriminate H.

Lemma no_tyqX G (u : XTM) : goodX G ->
  sort_of sd sd sd ED ED ED GDX sd ED thX G u <> Some (inl "ty'").
Proof.
  intros Hg H. destruct u as [x|f args|a w|k w|g|s|ob ty].
  - exact (Hg x H).
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
  - unfold sort_of in H. killif H.
Qed.

Lemma evX_subst rho sigma (t : XTM) : evX rho (tm_subst sigma t) = evX (fun x => evX rho (sigma x)) t.
Proof. destruct t; reflexivity. Qed.

Lemma thX_sound G (u v : XTM) :
  provable sd sd sd ED ED ED GDX sd ED thX G u v -> forall rho, goodX G -> evX rho u = evX rho v.
Proof.
  intro H. induction H as [c t s Hd Hs|c t t' H IH|c t t' t'' H1 IH1 H2 IH2
    |c l r s Hin Hd Hl Hr|c f ts us s Hd Ha Hs1 Hs2|c a u u' s H IH Hs1 Hs2
    |c k u u' s H IH Hs1 Hs2|gamma theta t t' sigma H IH Hd Hm]; intros rho Hg.
  - reflexivity.
  - symmetry. apply IH. exact Hg.
  - rewrite (IH1 rho Hg). apply IH2. exact Hg.
  - exfalso. vm_compute in Hin.
    destruct Hin as [E|[]]; injection E as <- _ _; apply (Hg "y"); reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite !evX_subst. apply IH. intros x Hx. exact (no_tyqX gamma (sigma x) Hg (Hm x _ Hx)).
Qed.

Lemma not_cdX : ~ Spec.base_inst_model_sound.ims_talg_provable sd sd sd sd sd sd
                    (map_dst FX) (JA0 JX) []
                    (t_sym _ _ _ _ _ _ _ _ "c" []) (t_sym _ _ _ _ _ _ _ _ "d" []).
Proof.
  intro H. assert (E := thX_sound _ _ _ H (fun _ => false)).
  assert (Hg : goodX []) by (intros x Hx; discriminate Hx).
  specialize (E Hg). discriminate E.
Qed.

(* ------------------------------------------------------------------ *)
(* Discharging the hypotheses (rel_delta_eq_eval_q3_litmet.v's         *)
(* tactics, at jtX / otX).                                             *)
(* ------------------------------------------------------------------ *)
Ltac wf_sch S :=
  exact (proj1 (Proofs.base_schema_check.sch_check_correct_proof
           _ _ _ _ _ _ _ _ jtX otX sd sd sd sd sd sd S) ltac:(vm_compute; reflexivity)).
Ltac wf_map F :=
  exact (proj1 (Proofs.base_mapping_check.map_check_correct_proof
           string string string string string string string string string string unit
           jtX otX "v" sd sd sd sd sd sd sd sd sd sd F) ltac:(vm_compute; reflexivity)).
Ltac wf_inst J :=
  exact (proj1 (Proofs.base_instance_check.inst_check_correct_proof
           _ _ _ _ _ _ _ _ _ _ jtX otX sd sd sd sd sd sd sd sd J) ltac:(vm_compute; reflexivity)).
Ltac next H tac :=
  lazymatch type of H with ?A -> _ =>
    let h := fresh "h" in assert (h : A) by tac; specialize (H h); clear h end.
Ltac nodup_tac := vm_compute; repeat (apply NoDup_cons; [simpl; intuition discriminate|]); apply NoDup_nil.
Ltac dJ_right F J :=
    destruct (sat_en_collage (map_dst F) (inst_collage J)) as [Z|w] eqn:EZ;
    [|exfalso; revert EZ; vm_compute; intro EZ; discriminate EZ];
    destruct (dcong 200 Z) as [qz|w] eqn:Eq;
    [ exists Z, qz; split; [reflexivity|]; split; [exact Eq|];
      exact (cong_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd sd sd sd sd
               200 (col_to_kb Z) qz Eq)
    | exfalso; vm_compute in EZ; injection EZ as <-; vm_compute in Eq; discriminate ].
Ltac inlist := vm_compute; repeat (first [left; reflexivity | right]).

(* F respects S's one equation: v.n1 = v.n2 goes to c = d in context
   v: X, provable in T's collage by substituting o' for y in the
   typeside equation [y: ty'] c = d (o' is declared by T's equation
   v.q = o'). *)
Ltac respects_tac :=
  intros e He; vm_compute in He; destruct He as [<-|[]];
  unfold Spec.base_mapping_eqs.eq_respected;
  lazymatch goal with |- exists a b c, ?X = Some a /\ ?Y = _ b /\ ?Z = _ c /\ _ =>
    let x := eval vm_compute in X in
    let y := eval vm_compute in Y in
    let z := eval vm_compute in Z in
    lazymatch x with Some ?a => lazymatch y with _ ?b => lazymatch z with _ ?c =>
      exists a, b, c; split; [vm_compute; reflexivity|];
      split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]
    end end end
  end;
  cbv beta;
  lazymatch goal with |- ?PV ?g ?l ?r =>
    assert (A : PV [("y", inl "ty'")] l r);
    [ eapply pv_ax with (s := inl "ty");
      [ inlist
      | intros x s Hx; vm_compute in Hx; destruct Hx as [E|[]]; injection E as <- <-; inlist
      | vm_compute; reflexivity
      | vm_compute; reflexivity ]
    | eapply pv_subst with (theta := [("y", inl "ty'")]) (t := l) (t' := r)
        (sigma := fun _ => t_obj _ _ _ _ _ _ _ _ "o'" "ty'");
      [ exact A
      | intros x s Hx; vm_compute in Hx; destruct Hx as [E|[]]; injection E as <- <-; inlist
      | intros x s Hx; vm_compute; cbn in Hx;
        destruct (string_dec x "y"); [injection Hx as <-; reflexivity | discriminate Hx] ] ]
  end.

Lemma FX_respects : Spec.base_mapping_eqs.map_respects_eqs sd sd sd sd
  (fun c l2 r2 => provable sd sd sd sd sd
     Spec.base_mapping_eqs.empty_set_eq_dec Spec.base_mapping_eqs.empty_set_eq_dec sd sd
     (col_to_kb (sch_collage (map_dst FX))) c l2 r2) FX.
Proof. respects_tac. Qed.

(* ------------------------------------------------------------------ *)
(* The counterexample: every hypothesis of rdec_sh_m_sch holds on      *)
(* (FX, JX) with js = [] and ms = ims_col_values P (= []), and its     *)
(* conclusion for S's equation v.n1 = v.n2 at the one row would make   *)
(* c = d provable in the type algebra's theory, which it is not.       *)
(* ------------------------------------------------------------------ *)
Theorem rdec_sh_m_sch_false : ~ Proofs.rel_delta_eq_eval_cv_sh_iface.rdec_sh_m_sch.
Proof.
  intro H.
  destruct (tcqN FX) as [Q|w] eqn:EQ;
  [|exfalso; vm_compute in EQ; discriminate EQ].
  destruct (cvrun FX JX Q) as [out|w] eqn:EC;
  [|exfalso; revert EC; vm_compute in EQ; injection EQ as <-; vm_compute;
    intro EC; discriminate EC].
  specialize (H string string string string string string string
              string string string string string string string string string string string string
              sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd sd
              unit jtX otX "v" FX JX dcong 200 (JT0 JX) (JA0 JX) gn sn dYc 200 Q
              dv_def dautoC 200 (worder dcong 200 XJ XJ Q JX) 0%Z false true
              XJ XJ out).
  cbv zeta in H.
  next H ltac:(wf_sch (map_src FX)).
  next H ltac:(wf_sch (map_dst FX)).
  next H ltac:(reflexivity).
  next H ltac:(nodup_tac).
  next H ltac:(wf_map FX).
  next H ltac:(exact FX_respects).
  next H ltac:(reflexivity).
  next H ltac:(wf_inst JX).
  next H ltac:(dJ_right FX JX).
  next H ltac:(vm_compute; reflexivity).
  next H ltac:(vm_compute; reflexivity).
  specialize (H gn_inj sn_inj gn_sn).
  next H ltac:(intros Z q Hd;
    exact (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd
             cq_unit_eq_dec Spec.base_talg.empty_set_eq_dec sd sd
             200 (col_to_kb Z) q Hd)).
  specialize (H EQ).
  specialize (H EC).
  next H ltac:(intros Z q _ Hd;
    exact (auto_decider_right_proof _ _ _ _ _ _ _ _ _ sd sd sd sd sd
             (Spec.eval_coeval_pres.ce_gen_eq_dec sd sd)
             (Spec.eval_coeval_pres.ce_sk_eq_dec sd sd sd sd) sd sd
             200 (col_to_kb Z) q Hd)).
  (* the delta run, Q and out, computed *)
  lazymatch type of H with forall dl, ?L = _ -> _ =>
    destruct L as [dd|w] eqn:ED; [|exfalso; vm_compute in ED; discriminate ED] end.
  specialize (H dd eq_refl).
  vm_compute in ED. injection ED as ED. subst dd.
  vm_compute in EQ. injection EQ as EQ. subst Q.
  vm_compute in EC. injection EC as EC. subst out.
  (* js = [], ms = [] (P has no literals) *)
  specialize (H [] []).
  next H ltac:(intros a Ha; vm_compute in Ha; destruct Ha).
  lazymatch type of H with forall ce s r1 r2, In ce ?L -> _ =>
    let l := eval vm_compute in L in
    lazymatch l with ?a :: _ =>
      specialize (H a (inl "ty") (fun _ => inl ("A", 0)) (fun _ => inl ("A", 0))) end end.
  next H ltac:(inlist).
  next H ltac:(intros x s Hx; vm_compute in Hx; destruct Hx as [E|[]]; injection E as <- <-; inlist).
  next H ltac:(vm_compute; reflexivity).
  next H ltac:(vm_compute; reflexivity).
  next H ltac:(
    intros x s Hs; cbn in Hs;
    destruct (string_dec x "v"); [|discriminate Hs];
    injection Hs as <-; split; [|reflexivity];
    unfold Proofs.rel_delta_eq_eval_cv_sh_iface.rsh_car;
    lazymatch goal with |- exists l, ?X = Some l /\ _ =>
      let x := eval vm_compute in X in
      lazymatch x with Some ?l => exists l; split; [vm_compute; reflexivity | simpl; tauto] end
    end).
  destruct H as (v & v' & E1 & E2 & HS).
  vm_compute in E1, E2. injection E1 as <-. injection E2 as <-.
  destruct HS as (_ & _ & HP).
  exact (not_cdX HP).
Qed.

Print Assumptions rdec_sh_m_sch_false.
