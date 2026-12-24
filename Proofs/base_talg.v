(* Proofs for piece base-talg. Statements: Spec/base_talg.v.
   For each proposition <thm> of the spec, a closed term <thm>_proof: <thm>.

   Plan.
   - talg_of_null_gens, talg_of_att_gens: a successful talg_of has the
     generators talg_gens as its talg_sks; a null or an attribute of a
     row is an element of that list (membership in map / flat_map).
   - talg_of_eqs_nontrivial: every equation kept by trans_eq has two
     different sides, because trans_eq drops exactly the pairs that
     talg_term_eqb says are equal, and talg_term_eqb is reflexive
     (term_eqb_correct_proof from Proofs.base_term). The lemmas below go
     through the stages of talg_of by induction.
   - talg_att_value_spec: talg_att_value tests membership of the generator
     x.att in talg_sks (talg_gen_mem_spec), and returns the generator itself.

   Helper lemmas in the Section are about the spec's own functions; the
   Section variables are the spec's type and equality arguments. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
From CqlCoq Require Import Proofs.base_term.

Set Warnings "-register-all".

(* Run the match on the ta_run value in hypothesis H (in either order of
   branches): the scrutinee is named R and its equation E. Going through
   remember keeps H in step with the case split. *)
Ltac case_ta H E :=
  first
    [ match type of H with
      | context [match ?X with ta_ok _ => _ | ta_stop _ => _ end] =>
          let R := fresh "R" in remember X as R eqn:E in H; destruct R
      end
    | match type of H with
      | context [match ?X with ta_stop _ => _ | ta_ok _ => _ end] =>
          let R := fresh "R" in remember X as R eqn:E in H; destruct R
      end ].

(* Split on the boolean test of the first if in H, naming the equation E. *)
Ltac case_if H E :=
  match type of H with
  | context [if ?b then _ else _] =>
      let R := fresh "R" in remember b as R eqn:E in H; destruct R
  end.

Section Helpers.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* talg_term_eqb is reflexive. *)
  Lemma talg_term_eqb_refl (t : talg_term V Ty Sym Sk Att Obj) :
    talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec Obj_eq_dec
                  t t = true.
  Proof.
    unfold talg_term_eqb.
    apply (proj2 (term_eqb_correct_proof V Ty Sym Empty_set Empty_set Empty_set
             (talg_gen Sk Att) Obj V_eq_dec Ty_eq_dec Sym_eq_dec empty_set_eq_dec
             empty_set_eq_dec empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
             Obj_eq_dec t t)).
    reflexivity.
  Qed.

  (* trans_eq never gives a pair with equal sides. *)
  Lemma trans_eq_nontriv (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (l r : term V Ty Sym Fk Att Gen Sk Obj)
      (k : list (talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj))
      (a b : talg_term V Ty Sym Sk Att Obj) :
    trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec T l r = ta_ok k ->
    In (a, b) k -> a <> b.
  Proof.
    intros Hk Hin. unfold trans_eq in Hk.
    case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
    simpl in Hk.
    case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
    simpl in Hk.
    case_if Hk Eb.
    - simpl in Hk. injection Hk as <-. simpl in Hin. contradiction.
    - simpl in Hk. injection Hk as <-. simpl in Hin.
      destruct Hin as [Heq | []].
      injection Heq as <- <-.
      intro Hc. rewrite Hc in Eb. rewrite talg_term_eqb_refl in Eb. discriminate.
  Qed.

  (* The ground equations kept by talg_col_eqs are nontrivial. *)
  Lemma col_eqs_nontriv (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
    forall (es : list (col_eq V Ty En Sym Fk Att Gen Sk Obj))
           (k : list (talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj))
           (a b : talg_term V Ty Sym Sk Att Obj),
      talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                   Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
      In (a, b) k -> a <> b.
  Proof.
    intros es. induction es as [|e es IH]; intros k a b Hk Hin; simpl in Hk.
    - injection Hk as <-. simpl in Hin. contradiction.
    - remember (ceq_ctx e) as Rc eqn:Ec in Hk; destruct Rc as [|c cs].
      + remember (has_type_type (ceq_lhs e)) as Rh eqn:Eh in Hk.
        destruct Rh as [bo|].
        * destruct bo.
          -- simpl in Hk.
             case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
             simpl in Hk.
             case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
             simpl in Hk. injection Hk as <-.
             apply in_app_or in Hin. destruct Hin as [Hin | Hin].
             ++ eapply trans_eq_nontriv; [exact (eq_sym HE1) | exact Hin].
             ++ exact (IH _ _ _ (eq_sym HE2) Hin).
          -- simpl in Hk. exact (IH _ _ _ Hk Hin).
        * simpl in Hk. inversion Hk.
      + simpl in Hk. exact (IH _ _ _ Hk Hin).
  Qed.

  (* The schema equation of one entity, instantiated at its rows, gives
     nontrivial pairs. The rows are walked by the local recursion of
     talg_sch_eq; the statement is generalised over the row list. *)
  Lemma sch_eq_nontriv (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (e : sch_eq V Ty En Sym Fk Att Obj) :
    forall (k : list (talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj))
           (a b : talg_term V Ty Sym Sk Att Obj),
      talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec T e = ta_ok k ->
      In (a, b) k -> a <> b.
  Proof.
    unfold talg_sch_eq.
    generalize (sat_en En_eq_dec T (sch_eq_en e)) as xs.
    intro xs. induction xs as [|x xs IH]; intros k a b Hk Hin; simpl in Hk.
    - injection Hk as <-. simpl in Hin. contradiction.
    - remember (sat_repr T x) as Rq eqn:Eq in Hk; destruct Rq as [q|].
      + simpl in Hk.
        case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk.
        case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk. injection Hk as <-.
        apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        * eapply trans_eq_nontriv; [exact (eq_sym HE1) | exact Hin].
        * exact (IH _ _ _ (eq_sym HE2) Hin).
      + simpl in Hk. inversion Hk.
  Qed.

  (* The schema equations kept by talg_sch_eqs are nontrivial. *)
  Lemma sch_eqs_nontriv (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
    forall (es : list (sch_eq V Ty En Sym Fk Att Obj))
           (k : list (talg_term V Ty Sym Sk Att Obj * talg_term V Ty Sym Sk Att Obj))
           (a b : talg_term V Ty Sym Sk Att Obj),
      talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                   Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
      In (a, b) k -> a <> b.
  Proof.
    intros es. induction es as [|e es IH]; intros k a b Hk Hin; simpl in Hk.
    - injection Hk as <-. simpl in Hin. contradiction.
    - remember (sch_side_is_entity (sch_eq_lhs e)) as Rs eqn:Es in Hk; destruct Rs.
      + simpl in Hk. exact (IH _ _ _ Hk Hin).
      + simpl in Hk.
        case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk.
        case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk. injection Hk as <-.
        apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        * eapply sch_eq_nontriv; [exact (eq_sym HE1) | exact Hin].
        * exact (IH _ _ _ (eq_sym HE2) Hin).
  Qed.

End Helpers.

(* Membership in talg_gen_mem is membership in the list. *)
Lemma talg_gen_mem_iff {Ty Att Sk : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (y : talg_gen Sk Att) (l : list (talg_gen Sk Att * Ty)) :
  talg_gen_mem Att_eq_dec Sk_eq_dec y l = true <-> exists ty, In (y, ty) l.
Proof.
  induction l as [|[z ty'] l IH]; simpl.
  - split; [intro H; discriminate | intros [ty H]; simpl in H; contradiction].
  - destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec y z) as [e | n].
    + split.
      * intros _. exists ty'. left. rewrite e. reflexivity.
      * intros _. reflexivity.
    + split.
      * intro H. apply IH in H. destruct H as [ty0 H0]. exists ty0. right. exact H0.
      * intros [ty0 [Heq | Hin]].
        -- injection Heq as Heq1 _. exfalso. apply n. symmetry. exact Heq1.
        -- apply IH. exists ty0. exact Hin.
Qed.

(* ------------------------------------------------------------------ *)
(* The spec's propositions.                                            *)
(* ------------------------------------------------------------------ *)

Lemma talg_of_null_gens_proof : talg_of_null_gens.
Proof.
  unfold talg_of_null_gens.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T A s ty HA Hin.
  unfold talg_of in HA.
  case_ta HA HE1; try (simpl in HA; solve [inversion HA]).
  simpl in HA.
  case_ta HA HE2; try (simpl in HA; solve [inversion HA]).
  simpl in HA. injection HA as <-.
  simpl. unfold talg_gens. apply in_or_app. left.
  apply in_map_iff. exists (s, ty). split; [reflexivity | exact Hin].
Qed.

Lemma talg_of_att_gens_proof : talg_of_att_gens.
Proof.
  unfold talg_of_att_gens.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T A en x att ty
    HA Hen Hx Hatt.
  unfold talg_of in HA.
  case_ta HA HE1; try (simpl in HA; solve [inversion HA]).
  simpl in HA.
  case_ta HA HE2; try (simpl in HA; solve [inversion HA]).
  simpl in HA. injection HA as <-.
  simpl. unfold talg_gens. apply in_or_app. right.
  apply in_flat_map. exists en. split; [exact Hen |].
  apply in_flat_map. exists x. split; [exact Hx |].
  apply in_map_iff. exists (att, ty). split; [reflexivity |].
  unfold atts_from. apply in_map_iff. exists (att, (en, ty)). split; [reflexivity |].
  apply filter_In. split; [exact Hatt |].
  cbn. destruct (En_eq_dec en en) as [_ | n];
    [reflexivity | exfalso; apply n; reflexivity].
Qed.

Lemma talg_of_eqs_nontrivial_proof : talg_of_eqs_nontrivial.
Proof.
  unfold talg_of_eqs_nontrivial.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec sc C T A l r HA Hin.
  unfold talg_of in HA.
  case_ta HA HE1; try (simpl in HA; solve [inversion HA]).
  simpl in HA.
  case_ta HA HE2; try (simpl in HA; solve [inversion HA]).
  simpl in HA. injection HA as <-.
  cbn in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
  - eapply col_eqs_nontriv; [exact (eq_sym HE1) | exact Hin].
  - eapply sch_eqs_nontriv; [exact (eq_sym HE2) | exact Hin].
Qed.

Lemma talg_att_value_spec_proof : talg_att_value_spec.
Proof.
  unfold talg_att_value_spec.
  intros V Ty Sym Sk Att Obj Att_eq_dec Sk_eq_dec A x att t.
  unfold talg_att_value.
  destruct (talg_gen_mem Att_eq_dec Sk_eq_dec (inr (x, att)) (talg_sks A)) eqn:Hm.
  - assert (Hex : exists ty, In (inr (x, att), ty) (talg_sks A)).
    { apply (proj1 (talg_gen_mem_iff Att_eq_dec Sk_eq_dec (inr (x, att))
                                          (talg_sks A))).
      exact Hm. }
    split.
    + intro H. injection H as Ht. subst t. split; [reflexivity | exact Hex].
    + intros [Ht _]. subst t. reflexivity.
  - split.
    + intro H. discriminate H.
    + intros [_ [ty Hin]].
      assert (Ht : talg_gen_mem Att_eq_dec Sk_eq_dec (inr (x, att)) (talg_sks A) = true).
      { apply (proj2 (talg_gen_mem_iff Att_eq_dec Sk_eq_dec (inr (x, att))
                                            (talg_sks A))).
        exists ty. exact Hin. }
      rewrite Hm in Ht. discriminate Ht.
Qed.
