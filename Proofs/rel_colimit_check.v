(* Proofs for piece rel-colimit-check. Statements: Spec/rel_colimit_check.v
  . For each proposition <thm>, a closed proof <thm>_proof.
   Helper lemmas (prefix kh_) are above the theorems. No axioms.
   All nine propositions are proved in this file. *)

From Stdlib Require Import List Bool Arith Lia.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_transform Spec.base_collage
  Spec.base_saturate Spec.base_diverge_guard Spec.base_transform_shape
  Spec.base_instance_check Spec.rel_colimit Spec.rel_colimit_check.
From CqlCoq Require Import Proofs.base_term_type Proofs.base_transform_shape.
Set Warnings "-register-all".

(* colim_check (18 explicit arguments) and colimit (16) are generalized
   to variables, then the match in colimit_checked is case-split. *)

Ltac ch_gen_check :=
  match goal with
  | |- context [colim_check ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10
                            ?a11 ?a12 ?a13 ?a14 ?a15 ?a16 ?a17 ?a18] =>
      generalize (colim_check a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
                              a11 a12 a13 a14 a15 a16 a17 a18) as K
  end.

Ltac ch_gen_colimit :=
  match goal with
  | |- context [colimit ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10
                        ?a11 ?a12 ?a13 ?a14 ?a15 ?a16] =>
      generalize (colimit a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
                          a11 a12 a13 a14 a15 a16) as R
  end.

Ltac ch_case_all :=
  repeat match goal with
  | |- context [match ?t with _ => _ end] => destruct t
  | |- context [if ?b then _ else _] => destruct b
  end.

(* Not yet proved in this file (see the hand-back note):
   colimit_checked_pres_bad_iff_proof, colimit_checked_run_iff_proof,
   colim_check_correct_proof, colim_check_error_true_proof,
   colim_check_error_refutes_wf_proof, colim_check_extra_node_proof,
   colim_check_extra_edge_proof, colim_check_no_transform_proof. *)

Lemma colimit_checked_refused_iff_proof : colimit_checked_refused_iff.
Proof.
  unfold colimit_checked_refused_iff, colimit_checked.
  intros.
  ch_gen_check.
  destruct K as [|x0]; simpl.
  - ch_gen_colimit. destruct R; simpl; ch_case_all;
      split; intro H; congruence.
  - split; intro H; congruence.
Qed.

Lemma colimit_checked_pres_bad_iff_proof : colimit_checked_pres_bad_iff.
Proof.
  unfold colimit_checked_pres_bad_iff, colimit_checked.
  intros.
  ch_gen_check.
  destruct K as [|x0]; simpl.
  - ch_gen_colimit.
    destruct R as [out| | | | ]; simpl.
    2-5: (split; intro H; [congruence|]; destruct H as [_ [o [Ho _]]]; congruence).
    + destruct (Nat.ltb (colim_size En_eq_dec (ci_sch C) (cl_out_tables out))
                  colim_check_size_limit) eqn:Hl.
      * apply Nat.ltb_lt in Hl.
        destruct (inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
                    Sym_eq_dec Fk_eq_dec Att_eq_dec
                    (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
                    (colim_pair_eq_dec N_eq_dec Sk_eq_dec) (cl_out_pres out)) eqn:Hi.
        -- split; intro H; [discriminate|].
           destruct H as [_ [o [Ho [_ H2]]]]. inversion Ho; subst.
           congruence.
        -- split; intro H.
           ++ injection H as H. subst. split; [reflexivity|].
              exists out. repeat split; auto.
           ++ destruct H as [_ [o [Ho [_ H2]]]]. inversion Ho; subst.
              congruence.
      * apply Nat.ltb_ge in Hl.
        split; intro H; [congruence|].
        destruct H as [_ [o [Ho [H1 _]]]]. inversion Ho; subst. lia.
  - split; intro H; [congruence|].
    destruct H as [H _]. congruence.
Qed.

Lemma colimit_checked_run_iff_proof : colimit_checked_run_iff.
Proof.
  unfold colimit_checked_run_iff, colimit_checked.
  intros.
  ch_gen_check.
  destruct K as [|x0]; simpl.
  - ch_gen_colimit.
    destruct R as [out| | | | ]; simpl.
    2-5: (split; intro H;
          [injection H as H; subst; split; [reflexivity|]; split; [reflexivity|];
           intros o Ho; discriminate
          |destruct H as [_ [Hr _]]; rewrite Hr; reflexivity]).
    + destruct (Nat.ltb (colim_size En_eq_dec (ci_sch C) (cl_out_tables out))
                  colim_check_size_limit) eqn:Hl.
      * apply Nat.ltb_lt in Hl.
        destruct (inst_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
                    Sym_eq_dec Fk_eq_dec Att_eq_dec
                    (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
                    (colim_pair_eq_dec N_eq_dec Sk_eq_dec) (cl_out_pres out)) eqn:Hi.
        -- split; intro H.
           ++ injection H as H. subst. split; [reflexivity|]. split; [reflexivity|].
              intros o Ho _. inversion Ho; subst. exact Hi.
           ++ destruct H as [_ [Hr _]]. rewrite Hr. reflexivity.
        -- split; intro H; [congruence|].
           destruct H as [_ [Hr Hc]]. subst r.
           specialize (Hc out eq_refl Hl). congruence.
      * apply Nat.ltb_ge in Hl.
        split; intro H.
        -- injection H as H. subst. split; [reflexivity|]. split; [reflexivity|].
           intros o Ho H2. inversion Ho; subst. lia.
        -- destruct H as [_ [Hr _]]. rewrite Hr. reflexivity.
  - split; intro H; [congruence|].
    destruct H as [H _]. congruence.
Qed.

(* ------------------------------------------------------------------ *)
(* Generic facts on key lists.                                         *)
(* ------------------------------------------------------------------ *)

Lemma cc_kl_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity | exact IH].
Qed.

Lemma cc_kl_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  Spec.base_saturate.key_lookup dec k l = Some v <-> maps_to l k v.
Proof.
  rewrite cc_kl_assoc. split; intro H;
    [exact (lk_some dec l k v H) | exact (maps_to_lookup dec l k v H)].
Qed.

Lemma cc_kl_none {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  Spec.base_saturate.key_lookup dec k l = None <-> no_key l k.
Proof.
  rewrite cc_kl_assoc. split; intro H;
    [exact (lk_none dec l k H) | exact (no_key_lookup dec l k H)].
Qed.

Lemma cc_fk_iff {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  In (k, v) (Spec.base_saturate.first_keys dec l)
  <-> Spec.base_saturate.key_lookup dec k l = Some v.
Proof.
  induction l as [|[k0 v0] l IH]; simpl.
  - split; [intros [] | discriminate].
  - destruct (dec k k0) as [E|Ne].
    + subst k0. split.
      * intros [H|H].
        -- injection H as <-. reflexivity.
        -- apply filter_In in H. destruct H as [_ H]. simpl in H.
           destruct (dec k k) as [_|n]; [discriminate | exfalso; apply n; reflexivity].
      * intro H. injection H as <-. left. reflexivity.
    + split.
      * intros [H|H].
        -- injection H as H1 _. exfalso. apply Ne. symmetry. exact H1.
        -- apply filter_In in H. destruct H as [H _]. apply IH. exact H.
      * intro H. right. apply filter_In. split; [apply IH; exact H|].
        simpl. destruct (dec k k0) as [E|_]; [contradiction|reflexivity].
Qed.

Lemma cc_fk_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  In (k, v) (Spec.base_saturate.first_keys dec l) <-> maps_to l k v.
Proof.
  rewrite cc_fk_iff. apply cc_kl_maps.
Qed.

Lemma cc_fk_sub {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (p : K * X) :
  In p (Spec.base_saturate.first_keys dec l) -> In p l.
Proof.
  destruct p as [k v]. intro H. apply cc_fk_maps in H. exact (maps_to_in l k v H).
Qed.

Lemma cc_fk_has {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  In (k, v) l -> exists v', In (k, v') (Spec.base_saturate.first_keys dec l).
Proof.
  intro H. destruct (has_key_lookup dec l k (ex_intro _ v H)) as [v' E].
  exists v'. apply cc_fk_maps. exact (lk_some dec l k v' E).
Qed.

Lemma cc_fk_agree {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  keys_agree l -> In (k, v) l -> In (k, v) (Spec.base_saturate.first_keys dec l).
Proof.
  intros Ha H. destruct (cc_fk_has dec l k v H) as [v' H'].
  pose proof (cc_fk_sub dec l _ H') as H2.
  rewrite (Ha k v v' H H2). exact H'.
Qed.

Lemma cc_agree_maps {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  keys_agree l -> In (k, v) l -> maps_to l k v.
Proof.
  intros Ha H. apply (proj1 (cc_fk_maps dec l k v)). exact (cc_fk_agree dec l k v Ha H).
Qed.

(* Step 1 to 3: the first two values of a key. *)
Lemma cc_ftv_some {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (dX : forall x y : X, {x = y} + {x <> y})
    (l seen : list (K * X)) (k : K) (a b : X) :
  first_two_vals dK dX seen l = Some (k, a, b) ->
  In (k, a) (seen ++ l) /\ In (k, b) (seen ++ l) /\ a <> b.
Proof.
  revert seen. induction l as [|[k0 v0] l IH]; intros seen H; simpl in H.
  - discriminate.
  - destruct (assoc_lookup dK k0 seen) as [v1|] eqn:E.
    + destruct (dX v1 v0) as [Ev|Nv].
      * destruct (IH seen H) as (A & B & C).
        rewrite !in_app_iff in *. simpl. tauto.
      * injection H as <- <- <-.
        pose proof (maps_to_in _ _ _ (lk_some dK seen k0 v1 E)) as Hs.
        split; [|split; [|exact Nv]]; rewrite in_app_iff; [left; exact Hs|].
        right. left. reflexivity.
    + destruct (IH _ H) as (A & B & C).
      rewrite !in_app_iff in *. simpl in *. tauto.
Qed.

Lemma cc_ftv_none {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (dX : forall x y : X, {x = y} + {x <> y})
    (l seen : list (K * X)) :
  keys_agree seen -> first_two_vals dK dX seen l = None -> keys_agree (seen ++ l).
Proof.
  revert seen. induction l as [|[k0 v0] l IH]; intros seen Ha H; simpl in H.
  - rewrite app_nil_r. exact Ha.
  - destruct (assoc_lookup dK k0 seen) as [v1|] eqn:E.
    + destruct (dX v1 v0) as [Ev|Nv]; [|discriminate].
      pose proof (IH seen Ha H) as Hag.
      assert (Hs : In (k0, v0) seen)
        by (subst v1; exact (maps_to_in _ _ _ (lk_some dK seen k0 v0 E))).
      assert (Hm : forall p, In p (seen ++ (k0, v0) :: l) -> In p (seen ++ l)).
      { intros p Hp. rewrite in_app_iff in *. simpl in Hp.
        destruct Hp as [Hp|[Hp|Hp]]; [left; exact Hp | subst p; left; exact Hs | right; exact Hp]. }
      intros k v w Hv Hw. exact (Hag k v w (Hm _ Hv) (Hm _ Hw)).
    + assert (Ha' : keys_agree ((k0, v0) :: seen)).
      { intros k v w Hv Hw. simpl in Hv, Hw.
        destruct Hv as [Hv|Hv], Hw as [Hw|Hw].
        - inversion Hv; inversion Hw; subst; reflexivity.
        - exfalso. injection Hv as <- _.
          destruct (has_key_lookup dK seen k0 (ex_intro _ w Hw)) as [v' E']. congruence.
        - exfalso. injection Hw as <- _.
          destruct (has_key_lookup dK seen k0 (ex_intro _ v Hv)) as [v' E']. congruence.
        - exact (Ha k v w Hv Hw). }
      pose proof (IH _ Ha' H) as Hag.
      assert (Hm : forall p, In p (seen ++ (k0, v0) :: l) -> In p (((k0, v0) :: seen) ++ l)).
      { intros p Hp. rewrite in_app_iff in Hp. simpl. rewrite in_app_iff. simpl in Hp.
        tauto. }
      intros k v w Hv Hw. exact (Hag k v w (Hm _ Hv) (Hm _ Hw)).
Qed.

Lemma cc_ftv_iff {K X : Type} (dK : forall x y : K, {x = y} + {x <> y})
    (dX : forall x y : X, {x = y} + {x <> y}) (l : list (K * X)) :
  first_two_vals dK dX [] l = None <-> keys_agree l.
Proof.
  split.
  - intro H. exact (cc_ftv_none dK dX l [] (fun k v w Hv _ => match Hv with end) H).
  - intro Ha. destruct (first_two_vals dK dX [] l) as [[[k a] b]|] eqn:E; [|reflexivity].
    exfalso. destruct (cc_ftv_some dK dX l [] k a b E) as (A & B & C).
    simpl in A, B. exact (C (Ha k a b A B)).
Qed.

(* ------------------------------------------------------------------ *)
(* The loops of the check.                                             *)
(* ------------------------------------------------------------------ *)

Section CCL.

  Context {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable IX_eq_dec  : forall x y : IX,  {x = y} + {x <> y}.
  Variable TE_eq_dec  : forall x y : TE,  {x = y} + {x <> y}.
  Variable IM_eq_dec  : forall x y : IM,  {x = y} + {x <> y}.
  Variable OK_eq_dec  : forall x y : OK,  {x = y} + {x <> y}.
  Variable OV_eq_dec  : forall x y : OV,  {x = y} + {x <> y}.
  Variable NM_eq_dec  : forall x y : NM,  {x = y} + {x <> y}.
  Variable RT_eq_dec  : forall x y : RT,  {x = y} + {x <> y}.

  Local Abbreviation CI :=
    (colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT).
  Local Abbreviation SXP := (sch_xp TE IM OK OV NM RT).
  Local Abbreviation PRES := (inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation TFM := (transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj).
  Local Abbreviation SEQ := (sch_eq V Ty En Sym Fk Att Obj).
  Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation KL := Spec.base_saturate.key_lookup.
  Local Abbreviation FK := Spec.base_saturate.first_keys.

  Local Abbreviation FNBX := (@first_node_bad_xp V Ty En Sym Fk Att Gen Sk Obj N E IX TX
    TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec).
  Local Abbreviation FNAN := (@first_not_a_node N E IX TX N_eq_dec).
  Local Abbreviation FEBT := (@first_edge_bad_typing V Ty En Sym Fk Att Gen Sk Obj N E IX TX
    TE IM OK OV NM RT N_eq_dec E_eq_dec IX_eq_dec).
  Local Abbreviation FNBS := (@first_node_bad_sch V Ty En Sym Fk Att Gen Sk Obj N E IX TX
    TE IM OK OV NM RT V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec N_eq_dec).
  Local Abbreviation FNEB := (@first_edge_bad V Ty En Sym Fk Att Gen Sk Obj N E IX TX
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec E_eq_dec).
  Local Abbreviation XSAME := Spec.base_transform_shape.sch_xp_same.

  Lemma cc_xp_same_iff (x1 x2 : SXP) :
    cc_xp_same TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec x1 x2 = true
    <-> XSAME x1 x2.
  Proof.
    exact (bt_sch_xp_sameb_correct TE IM OK OV NM RT TE_eq_dec IM_eq_dec OK_eq_dec
             OV_eq_dec NM_eq_dec RT_eq_dec x1 x2).
  Qed.

  Lemma cc_eqs_listed_iff (L : list SEQ) (S : SCH) :
    cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec L S = true <-> eqs_listed L S.
  Proof.
    exact (bt_same_elems_by_iff _ (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec
             Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec) _ _).
  Qed.

  Lemma cc_sch_equalb_iff (S1 : SCH) (L1 : list SEQ) (S2 : SCH) (L2 : list SEQ) :
    cc_sch_equalb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec S1 L1 S2 L2 = true <-> cc_sch_equal S1 L1 S2 L2.
  Proof.
    unfold cc_sch_equalb, cc_sch_equal, cc_sch_same. rewrite andb_true_iff.
    rewrite (bt_sch_sameb_correct V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec En_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec S1 S2).
    rewrite (bt_list_eqb_iff _ (bt_sch_eq_eqb_iff V_eq_dec Ty_eq_dec En_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec) L1 L2).
    tauto.
  Qed.

  (* Step 3. *)
  Lemma cc_fnbx_none (XS : SXP) (l : list (N * (IX * SXP * PRES))) :
    FNBX XS l = None
    <-> forall n ix X I, In (n, (ix, X, I)) l -> XSAME X XS.
  Proof.
    induction l as [|[n [[ix X] I]] l IH]; simpl.
    - split; [intros _ n ix X I [] | reflexivity].
    - destruct (cc_xp_same TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                  RT_eq_dec X XS) eqn:Ex.
      + rewrite IH. split.
        * intros H n' ix' X' I' [Hin|Hin].
          -- inversion Hin; subst. exact (proj1 (cc_xp_same_iff _ _) Ex).
          -- exact (H n' ix' X' I' Hin).
        * intros H n' ix' X' I' Hin. exact (H n' ix' X' I' (or_intror Hin)).
      + split; [discriminate|]. intro H. exfalso.
        pose proof (proj2 (cc_xp_same_iff X XS) (H n ix X I (or_introl eq_refl))).
        congruence.
  Qed.

  Lemma cc_fnbx_some (C : CI) (l : list (N * (IX * SXP * PRES)))
      (x : colim_check_error N E IX TX) :
    (forall n v, In (n, v) l -> maps_to (ci_nodes C) n v) ->
    FNBX (ci_sch_xp C) l = Some x -> colim_check_error_holds C x.
  Proof.
    induction l as [|[n [[ix X] I]] l IH]; simpl; intros Hl H; [discriminate|].
    destruct (cc_xp_same TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
                RT_eq_dec X (ci_sch_xp C)) eqn:Ex.
    - exact (IH (fun n' v Hin => Hl n' v (or_intror Hin)) H).
    - injection H as <-. simpl. exists ix, X, I. split.
      + apply Hl. left. reflexivity.
      + intro S. apply cc_xp_same_iff in S. congruence.
  Qed.

  (* Step 4. *)
  Lemma cc_fnan_none (ns : list N) (l : list (E * (N * N))) :
    FNAN ns l = None
    <-> forall e a b, In (e, (a, b)) l -> In a ns /\ In b ns.
  Proof.
    induction l as [|[e [a b]] l IH]; simpl.
    - split; [intros _ e a b [] | reflexivity].
    - destruct (mem_dec N_eq_dec a ns) eqn:Ha.
      + destruct (mem_dec N_eq_dec b ns) eqn:Hb.
        * rewrite IH. apply bt_mem_dec_iff in Ha, Hb. split.
          -- intros H e' a' b' [Hin|Hin].
             ++ inversion Hin; subst. split; assumption.
             ++ exact (H e' a' b' Hin).
          -- intros H e' a' b' Hin. exact (H e' a' b' (or_intror Hin)).
        * split; [discriminate|]. intro H. exfalso.
          pose proof (proj2 (H e a b (or_introl eq_refl))) as Hin.
          apply (bt_mem_dec_iff N_eq_dec) in Hin. congruence.
      + split; [discriminate|]. intro H. exfalso.
        pose proof (proj1 (H e a b (or_introl eq_refl))) as Hin.
        apply (bt_mem_dec_iff N_eq_dec) in Hin. congruence.
  Qed.

  Lemma cc_fnan_some (C : CI) (l : list (E * (N * N)))
      (x : colim_check_error N E IX TX) :
    (forall p, In p l -> In p (ci_shape_edges C)) ->
    FNAN (ci_shape_nodes C) l = Some x -> colim_check_error_holds C x.
  Proof.
    induction l as [|[e [a b]] l IH]; simpl; intros Hl H; [discriminate|].
    destruct (mem_dec N_eq_dec a (ci_shape_nodes C)) eqn:Ha.
    - destruct (mem_dec N_eq_dec b (ci_shape_nodes C)) eqn:Hb.
      + exact (IH (fun p Hin => Hl p (or_intror Hin)) H).
      + injection H as <-. simpl. split.
        * exists e, a. right. apply Hl. left. reflexivity.
        * intro Hin. apply (bt_mem_dec_iff N_eq_dec) in Hin. congruence.
    - injection H as <-. simpl. split.
      + exists e, b. left. apply Hl. left. reflexivity.
      + intro Hin. apply (bt_mem_dec_iff N_eq_dec) in Hin. congruence.
  Qed.

  (* Step 5. *)
  Definition cc_typing_ok (nd : list (N * (IX * SXP * PRES)))
      (tr : list (E * (TX * (IX * IX) * TFM))) (e : E) (a b : N) : Prop :=
    match KL E_eq_dec e tr with
    | None => False
    | Some (_, (gs, gd), _) =>
        match KL N_eq_dec a nd with
        | None => False
        | Some (rs, _, _) =>
            rs = gs /\
            match KL N_eq_dec b nd with
            | None => False
            | Some (rd, _, _) => rd = gd
            end
        end
    end.

  Lemma cc_typing_ok_iff nd tr e a b :
    cc_typing_ok nd tr e a b
    <-> exists tx gs gd h, maps_to tr e (tx, (gs, gd), h)
          /\ (exists X I, maps_to nd a (gs, X, I))
          /\ (exists X I, maps_to nd b (gd, X, I)).
  Proof.
    unfold cc_typing_ok. split.
    - intro H.
      destruct (KL E_eq_dec e tr) as [[[tx [gs gd]] h]|] eqn:Et; [|contradiction].
      destruct (KL N_eq_dec a nd) as [[[rs Xa] Ia]|] eqn:Ea; [|contradiction].
      destruct H as [Hrs H]. subst rs.
      destruct (KL N_eq_dec b nd) as [[[rd Xb] Ib]|] eqn:Eb; [|contradiction].
      subst rd. exists tx, gs, gd, h. split; [exact (proj1 (cc_kl_maps _ _ _ _) Et)|].
      split; [exists Xa, Ia; exact (proj1 (cc_kl_maps _ _ _ _) Ea)
             | exists Xb, Ib; exact (proj1 (cc_kl_maps _ _ _ _) Eb)].
    - intros (tx & gs & gd & h & M1 & (X1 & I1 & M2) & (X2 & I2 & M3)).
      rewrite (proj2 (cc_kl_maps E_eq_dec tr e _) M1),
        (proj2 (cc_kl_maps N_eq_dec nd a _) M2),
        (proj2 (cc_kl_maps N_eq_dec nd b _) M3).
      split; reflexivity.
  Qed.

  Lemma cc_febt_none nd tr (l : list (E * (N * N))) :
    FEBT nd tr l = None
    <-> forall e a b, In (e, (a, b)) l -> cc_typing_ok nd tr e a b.
  Proof.
    induction l as [|[e [a b]] l IH]; simpl.
    - split; [intros _ e a b [] | reflexivity].
    - destruct (KL E_eq_dec e tr) as [[[tx [gs gd]] h]|] eqn:Et.
      + destruct (KL N_eq_dec a nd) as [[[rs Xa] Ia]|] eqn:Ea.
        * destruct (IX_eq_dec rs gs) as [Es|Ns].
          -- subst rs.
             destruct (KL N_eq_dec b nd) as [[[rd Xb] Ib]|] eqn:Eb.
             ++ destruct (IX_eq_dec rd gd) as [Ed|Nd].
                ** subst rd. rewrite IH. split.
                   --- intros H e' a' b' [Hin|Hin].
                       +++ inversion Hin; subst. unfold cc_typing_ok.
                           rewrite Et, Ea, Eb. split; reflexivity.
                       +++ exact (H e' a' b' Hin).
                   --- intros H e' a' b' Hin. exact (H e' a' b' (or_intror Hin)).
                ** split; [discriminate|]. intro H. exfalso.
                   pose proof (H e a b (or_introl eq_refl)) as H1.
                   unfold cc_typing_ok in H1. rewrite Et, Ea, Eb in H1.
                   destruct H1 as [_ H1]. exact (Nd H1).
             ++ split; [discriminate|]. intro H. exfalso.
                pose proof (H e a b (or_introl eq_refl)) as H1.
                unfold cc_typing_ok in H1. rewrite Et, Ea, Eb in H1.
                destruct H1 as [_ H1]. exact H1.
          -- split; [discriminate|]. intro H. exfalso.
             pose proof (H e a b (or_introl eq_refl)) as H1.
             unfold cc_typing_ok in H1. rewrite Et, Ea in H1.
             destruct H1 as [H1 _]. exact (Ns H1).
        * split; [discriminate|]. intro H. exfalso.
          pose proof (H e a b (or_introl eq_refl)) as H1.
          unfold cc_typing_ok in H1. rewrite Et, Ea in H1. exact H1.
      + split; [discriminate|]. intro H. exfalso.
        pose proof (H e a b (or_introl eq_refl)) as H1.
        unfold cc_typing_ok in H1. rewrite Et in H1. exact H1.
  Qed.

  Lemma cc_febt_some (C : CI) (l : list (E * (N * N)))
      (x : colim_check_error N E IX TX) :
    ci_static_typing C = true ->
    (forall p, In p l -> In p (ci_shape_edges C)) ->
    FEBT (ci_nodes C) (ci_edges C) l = Some x -> colim_check_error_holds C x.
  Proof.
    intros Hs. induction l as [|[e [a b]] l IH]; simpl; intros Hl H; [discriminate|].
    assert (Hin : In (e, (a, b)) (ci_shape_edges C)) by (apply Hl; left; reflexivity).
    destruct (KL E_eq_dec e (ci_edges C)) as [[[tx [gs gd]] h]|] eqn:Et.
    - destruct (KL N_eq_dec a (ci_nodes C)) as [[[rs Xa] Ia]|] eqn:Ea.
      + destruct (IX_eq_dec rs gs) as [Es|Ns].
        * subst rs.
          destruct (KL N_eq_dec b (ci_nodes C)) as [[[rd Xb] Ib]|] eqn:Eb.
          -- destruct (IX_eq_dec rd gd) as [Ed|Nd].
             ++ exact (IH (fun p Hp => Hl p (or_intror Hp)) H).
             ++ injection H as <-. simpl. split; [exact Hs|]. split.
                ** exists a, b, tx, gs, h, Xb, Ib. split; [exact Hin|]. split.
                   --- exact (proj1 (cc_kl_maps _ _ _ _) Et).
                   --- exact (proj1 (cc_kl_maps _ _ _ _) Eb).
                ** intro E'. apply Nd. symmetry. exact E'.
          -- injection H as <-. simpl. split; [exact Hs|].
             exists a, b. split; [exact Hin|]. exact (proj1 (cc_kl_none _ _ _) Eb).
        * injection H as <-. simpl. split; [exact Hs|]. split.
          -- exists a, b, tx, gd, h, Xa, Ia. split; [exact Hin|]. split.
             ++ exact (proj1 (cc_kl_maps _ _ _ _) Et).
             ++ exact (proj1 (cc_kl_maps _ _ _ _) Ea).
          -- intro E'. apply Ns. symmetry. exact E'.
      + injection H as <-. simpl. split; [exact Hs|].
        exists a, b. split; [exact Hin|]. exact (proj1 (cc_kl_none _ _ _) Ea).
    - injection H as <-. simpl. split.
      + exists (a, b). exact Hin.
      + exact (proj1 (cc_kl_none _ _ _) Et).
  Qed.

  (* Step 6, nodes. *)
  Definition cc_nsch_ok (S : SCH) (LS : list SEQ) (ne : list (N * list SEQ))
      (n : N) (P : PRES) : Prop :=
    exists L, KL N_eq_dec n ne = Some L /\ eqs_listed L (inst_sch P)
      /\ eqs_listed LS S /\ cc_sch_equal (inst_sch P) L S LS.

  Lemma cc_fnbs_none S LS ne (l : list (N * (IX * SXP * PRES))) :
    FNBS S LS ne l = None
    <-> forall n ix X P, In (n, (ix, X, P)) l -> cc_nsch_ok S LS ne n P.
  Proof.
    induction l as [|[n [[ix X] P]] l IH]; simpl.
    - split; [intros _ n ix X P [] | reflexivity].
    - destruct (KL N_eq_dec n ne) as [L|] eqn:El.
      + destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec L (inst_sch P)) eqn:H1.
        * destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                      Att_eq_dec Obj_eq_dec LS S) eqn:H2.
          -- destruct (cc_sch_equalb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                         Att_eq_dec Obj_eq_dec (inst_sch P) L S LS) eqn:H3.
             ++ rewrite IH. split.
                ** intros H n' ix' X' P' [Hin|Hin].
                   --- inversion Hin; subst. exists L. split; [exact El|].
                       split; [exact (proj1 (cc_eqs_listed_iff _ _) H1)|].
                       split; [exact (proj1 (cc_eqs_listed_iff _ _) H2)|].
                       exact (proj1 (cc_sch_equalb_iff _ _ _ _) H3).
                   --- exact (H n' ix' X' P' Hin).
                ** intros H n' ix' X' P' Hin. exact (H n' ix' X' P' (or_intror Hin)).
             ++ split; [discriminate|]. intro H. exfalso.
                destruct (H n ix X P (or_introl eq_refl)) as (L' & El' & _ & _ & Heq).
                rewrite El in El'. injection El' as <-.
                apply cc_sch_equalb_iff in Heq. congruence.
          -- split; [discriminate|]. intro H. exfalso.
             destruct (H n ix X P (or_introl eq_refl)) as (L' & El' & _ & Hq & _).
             apply cc_eqs_listed_iff in Hq. congruence.
        * split; [discriminate|]. intro H. exfalso.
          destruct (H n ix X P (or_introl eq_refl)) as (L' & El' & Hq & _).
          rewrite El in El'. injection El' as <-.
          apply cc_eqs_listed_iff in Hq. congruence.
      + split; [discriminate|]. intro H. exfalso.
        destruct (H n ix X P (or_introl eq_refl)) as (L' & El' & _).
        congruence.
  Qed.

  Lemma cc_fnbs_some (C : CI) (l : list (N * (IX * SXP * PRES)))
      (x : colim_check_error N E IX TX) :
    (forall n v, In (n, v) l -> maps_to (ci_nodes C) n v) ->
    FNBS (ci_sch C) (ci_sch_eqs C) (ci_node_eqs C) l = Some x ->
    colim_check_error_holds C x.
  Proof.
    induction l as [|[n [[ix X] P]] l IH]; simpl; intros Hl H; [discriminate|].
    assert (Hm : maps_to (ci_nodes C) n (ix, X, P)) by (apply Hl; left; reflexivity).
    destruct (KL N_eq_dec n (ci_node_eqs C)) as [L|] eqn:El.
    - destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Obj_eq_dec L (inst_sch P)) eqn:H1.
      + destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec (ci_sch_eqs C) (ci_sch C)) eqn:H2.
        * destruct (cc_sch_equalb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                      Att_eq_dec Obj_eq_dec (inst_sch P) L (ci_sch C) (ci_sch_eqs C))
            eqn:H3.
          -- exact (IH (fun n' v Hin => Hl n' v (or_intror Hin)) H).
          -- injection H as <-. simpl. exists ix, X, P, L. split; [exact Hm|].
             split; [exact (proj1 (cc_kl_maps _ _ _ _) El)|].
             intro Hq. apply cc_sch_equalb_iff in Hq. congruence.
        * injection H as <-. simpl. split.
          -- left. exists n, (ix, X, P). exact Hm.
          -- intro Hq. apply cc_eqs_listed_iff in Hq. congruence.
      + injection H as <-. simpl. exists ix, X, P. split; [exact Hm|].
        intros (L' & M & Hq). pose proof (proj2 (cc_kl_maps N_eq_dec _ _ _) M) as M'.
        rewrite El in M'. injection M' as <-.
        apply cc_eqs_listed_iff in Hq. congruence.
    - injection H as <-. simpl. exists ix, X, P. split; [exact Hm|].
      intros (L' & M & _). pose proof (proj2 (cc_kl_maps N_eq_dec _ _ _) M) as M'.
      congruence.
  Qed.

  (* Step 6, edges. *)
  Definition cc_esch_ok (S : SCH) (LS : list SEQ) (ee : list (E * list SEQ))
      (tr : list (E * (TX * (IX * IX) * TFM))) (e : E) : Prop :=
    exists tx st h L, KL E_eq_dec e tr = Some (tx, st, h)
      /\ KL E_eq_dec e ee = Some L /\ eqs_listed L (inst_sch (tf_src h))
      /\ eqs_listed LS S /\ cc_sch_equal (inst_sch (tf_src h)) L S LS.

  Lemma cc_fneb_none S LS ee tr (l : list (E * (N * N))) :
    FNEB S LS ee tr l = None
    <-> forall e ab, In (e, ab) l -> cc_esch_ok S LS ee tr e.
  Proof.
    induction l as [|[e ab] l IH]; simpl.
    - split; [intros _ e ab [] | reflexivity].
    - destruct (KL E_eq_dec e tr) as [[[tx st] h]|] eqn:Et.
      + destruct (KL E_eq_dec e ee) as [L|] eqn:El.
        * destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                      Att_eq_dec Obj_eq_dec L (inst_sch (tf_src h))) eqn:H1.
          -- destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                         Att_eq_dec Obj_eq_dec LS S) eqn:H2.
             ++ destruct (cc_sch_equalb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                            Att_eq_dec Obj_eq_dec (inst_sch (tf_src h)) L S LS) eqn:H3.
                ** rewrite IH. split.
                   --- intros H e' ab' [Hin|Hin].
                       +++ inversion Hin; subst. exists tx, st, h, L.
                           split; [exact Et|]. split; [exact El|].
                           split; [exact (proj1 (cc_eqs_listed_iff _ _) H1)|].
                           split; [exact (proj1 (cc_eqs_listed_iff _ _) H2)|].
                           exact (proj1 (cc_sch_equalb_iff _ _ _ _) H3).
                       +++ exact (H e' ab' Hin).
                   --- intros H e' ab' Hin. exact (H e' ab' (or_intror Hin)).
                ** split; [discriminate|]. intro H. exfalso.
                   destruct (H e ab (or_introl eq_refl))
                     as (tx' & st' & h' & L' & Et' & El' & _ & _ & Heq).
                   rewrite Et in Et'. injection Et' as <- <- <-.
                   rewrite El in El'. injection El' as <-.
                   apply cc_sch_equalb_iff in Heq. congruence.
             ++ split; [discriminate|]. intro H. exfalso.
                destruct (H e ab (or_introl eq_refl))
                  as (tx' & st' & h' & L' & _ & _ & _ & Hq & _).
                apply cc_eqs_listed_iff in Hq. congruence.
          -- split; [discriminate|]. intro H. exfalso.
             destruct (H e ab (or_introl eq_refl))
               as (tx' & st' & h' & L' & Et' & El' & Hq & _).
             rewrite Et in Et'. injection Et' as <- <- <-.
             rewrite El in El'. injection El' as <-.
             apply cc_eqs_listed_iff in Hq. congruence.
        * split; [discriminate|]. intro H. exfalso.
          destruct (H e ab (or_introl eq_refl))
            as (tx' & st' & h' & L' & Et' & El' & _). congruence.
      + split; [discriminate|]. intro H. exfalso.
        destruct (H e ab (or_introl eq_refl))
          as (tx' & st' & h' & L' & Et' & _). congruence.
  Qed.

  Lemma cc_fneb_some (C : CI) (l : list (E * (N * N)))
      (x : colim_check_error N E IX TX) :
    (forall p, In p l -> In p (ci_shape_edges C)) ->
    FNEB (ci_sch C) (ci_sch_eqs C) (ci_edge_eqs C) (ci_edges C) l = Some x ->
    colim_check_error_holds C x.
  Proof.
    induction l as [|[e ab] l IH]; simpl; intros Hl H; [discriminate|].
    assert (Hk : has_key (ci_shape_edges C) e)
      by (exists ab; apply Hl; left; reflexivity).
    destruct (KL E_eq_dec e (ci_edges C)) as [[[tx st] h]|] eqn:Et.
    - assert (Mt : maps_to (ci_edges C) e (tx, st, h))
        by exact (proj1 (cc_kl_maps _ _ _ _) Et).
      destruct (KL E_eq_dec e (ci_edge_eqs C)) as [L|] eqn:El.
      + assert (Ml : maps_to (ci_edge_eqs C) e L)
          by exact (proj1 (cc_kl_maps _ _ _ _) El).
        destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Obj_eq_dec L (inst_sch (tf_src h))) eqn:H1.
        * destruct (cc_eqs_listed V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                      Att_eq_dec Obj_eq_dec (ci_sch_eqs C) (ci_sch C)) eqn:H2.
          -- destruct (cc_sch_equalb V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                         Att_eq_dec Obj_eq_dec (inst_sch (tf_src h)) L (ci_sch C)
                         (ci_sch_eqs C)) eqn:H3.
             ++ exact (IH (fun p Hp => Hl p (or_intror Hp)) H).
             ++ injection H as <-. simpl. split; [exact Hk|].
                exists tx, st, h, L. split; [exact Mt|]. split; [exact Ml|].
                intro Hq. apply cc_sch_equalb_iff in Hq. congruence.
          -- injection H as <-. simpl. split.
             ++ right. exists e, ab. apply Hl. left. reflexivity.
             ++ intro Hq. apply cc_eqs_listed_iff in Hq. congruence.
        * injection H as <-. simpl. split; [exact Hk|].
          exists tx, st, h. split; [exact Mt|].
          intros (L' & M & Hq). pose proof (maps_to_fun _ _ _ _ M Ml) as ->.
          apply cc_eqs_listed_iff in Hq. congruence.
      + injection H as <-. simpl. split; [exact Hk|].
        exists tx, st, h. split; [exact Mt|].
        intros (L' & M & _). pose proof (proj2 (cc_kl_maps E_eq_dec _ _ _) M) as M'.
        congruence.
    - injection H as <-. simpl. split; [exact Hk|].
      exact (proj1 (cc_kl_none _ _ _) Et).
  Qed.

  (* The check as a chain of eight tests. *)
  Variable TX_eq_dec  : forall x y : TX,  {x = y} + {x <> y}.

  Definition cc_s1 (C : CI) :=
    first_two_vals E_eq_dec (nn_eq_dec N_eq_dec) [] (ci_shape_edges C).
  Definition cc_s2 (C : CI) :=
    first_two_vals N_eq_dec IX_eq_dec [] (ci_node_xps C).
  Definition cc_s3 (C : CI) :=
    first_two_vals E_eq_dec TX_eq_dec [] (ci_edge_xps C).
  Definition cc_s4 (C : CI) : option (colim_check_error N E IX TX) :=
    FNBX (ci_sch_xp C) (FK N_eq_dec (ci_nodes C)).
  Definition cc_s5 (C : CI) : option (colim_check_error N E IX TX) :=
    FNAN (ci_shape_nodes C) (FK E_eq_dec (ci_shape_edges C)).
  Definition cc_s6 (C : CI) : option (colim_check_error N E IX TX) :=
    if ci_static_typing C then
      FEBT (ci_nodes C) (ci_edges C) (FK E_eq_dec (ci_shape_edges C))
    else None.
  Definition cc_s7 (C : CI) : option (colim_check_error N E IX TX) :=
    FNBS (ci_sch C) (ci_sch_eqs C) (ci_node_eqs C) (FK N_eq_dec (ci_nodes C)).
  Definition cc_s8 (C : CI) : option (colim_check_error N E IX TX) :=
    FNEB (ci_sch C) (ci_sch_eqs C) (ci_edge_eqs C) (ci_edges C)
      (FK E_eq_dec (ci_shape_edges C)).

  Definition cc_chk (o1 : option (E * (N * N) * (N * N)))
      (o2 : option (N * IX * IX)) (o3 : option (E * TX * TX))
      (o4 o5 o6 o7 o8 : option (colim_check_error N E IX TX))
      : colim_check_result N E IX TX :=
    match o1 with
    | Some (e, p1, p2) => colim_check_bad (cke_edge_two_ends e p1 p2)
    | None =>
    match o2 with
    | Some (n, x1, x2) => colim_check_bad (cke_node_two_insts n x1 x2)
    | None =>
    match o3 with
    | Some (e, x1, x2) => colim_check_bad (cke_edge_two_trans e x1 x2)
    | None =>
    match o4 with
    | Some x => colim_check_bad x
    | None =>
    match o5 with
    | Some x => colim_check_bad x
    | None =>
    match o6 with
    | Some x => colim_check_bad x
    | None =>
    match o7 with
    | Some x => colim_check_bad x
    | None =>
    match o8 with
    | Some x => colim_check_bad x
    | None => colim_check_ok
    end end end end end end end end.

  Lemma cc_check_eq (C : CI) :
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
    = cc_chk (cc_s1 C) (cc_s2 C) (cc_s3 C) (cc_s4 C) (cc_s5 C) (cc_s6 C)
        (cc_s7 C) (cc_s8 C).
  Proof. reflexivity. Qed.

  Lemma cc_chk_ok_iff o1 o2 o3 o4 o5 o6 o7 o8 :
    cc_chk o1 o2 o3 o4 o5 o6 o7 o8 = colim_check_ok
    <-> o1 = None /\ o2 = None /\ o3 = None /\ o4 = None /\ o5 = None
        /\ o6 = None /\ o7 = None /\ o8 = None.
  Proof.
    unfold cc_chk.
    destruct o1 as [[[e p1] p2]|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o2 as [[[n x1] x2]|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o3 as [[[e3 y1] y2]|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o4 as [r4|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o5 as [r5|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o6 as [r6|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o7 as [r7|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    destruct o8 as [r8|];
      [split; [discriminate | intro H; decompose [and] H; congruence]|].
    split; [intros _; repeat split; reflexivity | intros _; reflexivity].
  Qed.

  Lemma cc_chk_bad o1 o2 o3 o4 o5 o6 o7 o8 err :
    cc_chk o1 o2 o3 o4 o5 o6 o7 o8 = colim_check_bad err ->
    (exists e p1 p2, o1 = Some (e, p1, p2) /\ err = cke_edge_two_ends e p1 p2)
    \/ (exists n x1 x2, o2 = Some (n, x1, x2) /\ err = cke_node_two_insts n x1 x2)
    \/ (exists e x1 x2, o3 = Some (e, x1, x2) /\ err = cke_edge_two_trans e x1 x2)
    \/ o4 = Some err \/ o5 = Some err \/ o6 = Some err \/ o7 = Some err
    \/ o8 = Some err.
  Proof.
    unfold cc_chk.
    destruct o1 as [[[e p1] p2]|];
      [intro H; injection H as <-; left; exists e, p1, p2; split; reflexivity|].
    destruct o2 as [[[n x1] x2]|];
      [intro H; injection H as <-; right; left; exists n, x1, x2; split; reflexivity|].
    destruct o3 as [[[e3 y1] y2]|];
      [intro H; injection H as <-; right; right; left; exists e3, y1, y2;
       split; reflexivity|].
    destruct o4 as [r4|]; [intro H; injection H as <-; do 3 right; left; reflexivity|].
    destruct o5 as [r5|]; [intro H; injection H as <-; do 4 right; left; reflexivity|].
    destruct o6 as [r6|]; [intro H; injection H as <-; do 5 right; left; reflexivity|].
    destruct o7 as [r7|]; [intro H; injection H as <-; do 6 right; left; reflexivity|].
    destruct o8 as [r8|]; [intro H; injection H as <-; do 7 right; reflexivity|].
    discriminate.
  Qed.

  Lemma cc_steps_wf (C : CI) :
    cc_s1 C = None -> cc_s2 C = None -> cc_s3 C = None -> cc_s4 C = None ->
    cc_s5 C = None -> cc_s6 C = None -> cc_s7 C = None -> cc_s8 C = None ->
    colim_wf C.
  Proof.
    intros S1 S2 S3 S4 S5 S6 S7 S8.
    assert (W1 : keys_agree (ci_shape_edges C))
      by exact (proj1 (cc_ftv_iff E_eq_dec (nn_eq_dec N_eq_dec) _) S1).
    assert (W2 : keys_agree (ci_node_xps C))
      by exact (proj1 (cc_ftv_iff N_eq_dec IX_eq_dec _) S2).
    assert (W3 : keys_agree (ci_edge_xps C))
      by exact (proj1 (cc_ftv_iff E_eq_dec TX_eq_dec _) S3).
    assert (W4 : forall n ix X I, maps_to (ci_nodes C) n (ix, X, I) ->
                  XSAME X (ci_sch_xp C)).
    { intros n ix X I M.
      exact (proj1 (cc_fnbx_none (ci_sch_xp C) _) S4 n ix X I
               (proj2 (cc_fk_maps N_eq_dec _ _ _) M)). }
    assert (W5 : forall e a b, In (e, (a, b)) (ci_shape_edges C) ->
                  In a (ci_shape_nodes C) /\ In b (ci_shape_nodes C)).
    { intros e a b Hin.
      exact (proj1 (cc_fnan_none _ _) S5 e a b (cc_fk_agree E_eq_dec _ _ _ W1 Hin)). }
    assert (W6 : ci_static_typing C = true ->
                  forall e a b, In (e, (a, b)) (ci_shape_edges C) ->
                  exists tx gs gd h, maps_to (ci_edges C) e (tx, (gs, gd), h)
                    /\ (exists X I, maps_to (ci_nodes C) a (gs, X, I))
                    /\ (exists X I, maps_to (ci_nodes C) b (gd, X, I))).
    { intros Hs e a b Hin. unfold cc_s6 in S6. rewrite Hs in S6.
      apply cc_typing_ok_iff.
      exact (proj1 (cc_febt_none _ _ _) S6 e a b (cc_fk_agree E_eq_dec _ _ _ W1 Hin)). }
    assert (W7a : (exists n ab, maps_to (ci_nodes C) n ab)
                  \/ (exists e ab, In (e, ab) (ci_shape_edges C)) ->
                  eqs_listed (ci_sch_eqs C) (ci_sch C)).
    { intros [(n & [[ix X] P] & M) | (e & ab & Hin)].
      - destruct (proj1 (cc_fnbs_none _ _ _ _) S7 n ix X P
                    (proj2 (cc_fk_maps N_eq_dec _ _ _) M))
          as (L & _ & _ & H2 & _). exact H2.
      - destruct (cc_fk_has E_eq_dec _ e ab Hin) as [ab' Hin'].
        destruct (proj1 (cc_fneb_none _ _ _ _ _) S8 e ab' Hin')
          as (tx & st & h & L & _ & _ & _ & H2 & _). exact H2. }
    assert (W7b : forall n ix X I, maps_to (ci_nodes C) n (ix, X, I) ->
                  exists L, maps_to (ci_node_eqs C) n L
                    /\ eqs_listed L (inst_sch I)
                    /\ cc_sch_equal (inst_sch I) L (ci_sch C) (ci_sch_eqs C)).
    { intros n ix X I M.
      destruct (proj1 (cc_fnbs_none _ _ _ _) S7 n ix X I
                  (proj2 (cc_fk_maps N_eq_dec _ _ _) M))
        as (L & El & H1 & _ & H3).
      exists L. split; [exact (proj1 (cc_kl_maps N_eq_dec _ _ _) El)|].
      split; assumption. }
    assert (W8 : forall e ab, In (e, ab) (ci_shape_edges C) ->
                  exists tx st h L, maps_to (ci_edges C) e (tx, st, h)
                    /\ maps_to (ci_edge_eqs C) e L
                    /\ eqs_listed L (inst_sch (tf_src h))
                    /\ cc_sch_equal (inst_sch (tf_src h)) L (ci_sch C) (ci_sch_eqs C)).
    { intros e ab Hin. destruct (cc_fk_has E_eq_dec _ e ab Hin) as [ab' Hin'].
      destruct (proj1 (cc_fneb_none _ _ _ _ _) S8 e ab' Hin')
        as (tx & st & h & L & Et & El & H1 & _ & H3).
      exists tx, st, h, L.
      split; [exact (proj1 (cc_kl_maps E_eq_dec _ _ _) Et)|].
      split; [exact (proj1 (cc_kl_maps E_eq_dec _ _ _) El)|].
      split; assumption. }
    exact (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7a
             (conj W7b W8)))))))).
  Qed.

  Lemma cc_wf_steps (C : CI) :
    colim_wf C ->
    cc_s1 C = None /\ cc_s2 C = None /\ cc_s3 C = None /\ cc_s4 C = None /\
    cc_s5 C = None /\ cc_s6 C = None /\ cc_s7 C = None /\ cc_s8 C = None.
  Proof.
    intros (W1 & W2 & W3 & W4 & W5 & W6 & W7a & W7b & W8).
    repeat split.
    - exact (proj2 (cc_ftv_iff E_eq_dec (nn_eq_dec N_eq_dec) _) W1).
    - exact (proj2 (cc_ftv_iff N_eq_dec IX_eq_dec _) W2).
    - exact (proj2 (cc_ftv_iff E_eq_dec TX_eq_dec _) W3).
    - apply cc_fnbx_none. intros n ix X I Hin.
      exact (W4 n ix X I (proj1 (cc_fk_maps N_eq_dec _ _ _) Hin)).
    - apply cc_fnan_none. intros e a b Hin.
      exact (W5 e a b (cc_fk_sub E_eq_dec _ _ Hin)).
    - unfold cc_s6. destruct (ci_static_typing C) eqn:Hs; [|reflexivity].
      apply cc_febt_none. intros e a b Hin. apply cc_typing_ok_iff.
      exact (W6 eq_refl e a b (cc_fk_sub E_eq_dec _ _ Hin)).
    - apply cc_fnbs_none. intros n ix X P Hin.
      pose proof (proj1 (cc_fk_maps N_eq_dec _ _ _) Hin) as M.
      destruct (W7b n ix X P M) as (L & ML & H1 & H3).
      exists L. split; [exact (proj2 (cc_kl_maps N_eq_dec _ _ _) ML)|].
      split; [exact H1|]. split; [|exact H3].
      apply W7a. left. exists n, (ix, X, P). exact M.
    - apply cc_fneb_none. intros e ab Hin.
      pose proof (cc_fk_sub E_eq_dec _ _ Hin) as Hin'.
      destruct (W8 e ab Hin') as (tx & st & h & L & Mt & ML & H1 & H3).
      exists tx, st, h, L.
      split; [exact (proj2 (cc_kl_maps E_eq_dec _ _ _) Mt)|].
      split; [exact (proj2 (cc_kl_maps E_eq_dec _ _ _) ML)|].
      split; [exact H1|]. split; [|exact H3].
      apply W7a. right. exists e, ab. exact Hin'.
  Qed.

  Lemma cc_correct (C : CI) :
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_ok
    <-> colim_wf C.
  Proof.
    rewrite cc_check_eq, cc_chk_ok_iff. split.
    - intros (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8).
      exact (cc_steps_wf C S1 S2 S3 S4 S5 S6 S7 S8).
    - intro H. exact (cc_wf_steps C H).
  Qed.

  Lemma cc_error_true (C : CI) (err : colim_check_error N E IX TX) :
    colim_check V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec
      TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C
      = colim_check_bad err ->
    colim_check_error_holds C err.
  Proof.
    rewrite cc_check_eq. intro H. apply cc_chk_bad in H.
    destruct H as [(e & p1 & p2 & H1 & ->) | [(n & x1 & x2 & H2 & ->) | [(e & x1 & x2 & H3 & ->) | [H4 | [H5 | [H6 | [H7 | H8]]]]]]].
    - destruct (cc_ftv_some _ _ _ _ _ _ _ H1) as (A & B & Cn). simpl in A, B.
      simpl. split; [exact A|]. split; [exact B|]. exact Cn.
    - destruct (cc_ftv_some _ _ _ _ _ _ _ H2) as (A & B & Cn). simpl in A, B.
      simpl. split; [exact A|]. split; [exact B|]. exact Cn.
    - destruct (cc_ftv_some _ _ _ _ _ _ _ H3) as (A & B & Cn). simpl in A, B.
      simpl. split; [exact A|]. split; [exact B|]. exact Cn.
    - refine (cc_fnbx_some C _ err _ H4).
      intros n v Hin. exact (proj1 (cc_fk_maps N_eq_dec _ _ _) Hin).
    - refine (cc_fnan_some C _ err _ H5).
      intros p Hin. exact (cc_fk_sub E_eq_dec _ _ Hin).
    - unfold cc_s6 in H6. destruct (ci_static_typing C) eqn:Hs; [|discriminate].
      refine (cc_febt_some C _ err Hs _ H6).
      intros p Hin. exact (cc_fk_sub E_eq_dec _ _ Hin).
    - refine (cc_fnbs_some C _ err _ H7).
      intros n v Hin. exact (proj1 (cc_fk_maps N_eq_dec _ _ _) Hin).
    - refine (cc_fneb_some C _ err _ H8).
      intros p Hin. exact (cc_fk_sub E_eq_dec _ _ Hin).
  Qed.

End CCL.

Lemma cc_refutes {V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT : Type}
    (C : colim_input V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT)
    (err : colim_check_error N E IX TX) :
  colim_check_error_holds C err -> ~ colim_wf C.
Proof.
  intros Hh (W1 & W2 & W3 & W4 & W5 & W6 & W7a & W7b & W8).
  destruct err; simpl in Hh.
  - destruct Hh as [A [B Cn]]. exact (Cn (W1 _ _ _ A B)).
  - destruct Hh as [A [B Cn]]. exact (Cn (W2 _ _ _ A B)).
  - destruct Hh as [A [B Cn]]. exact (Cn (W3 _ _ _ A B)).
  - destruct Hh as (ix & X & I & M & Hn). exact (Hn (W4 _ _ _ _ M)).
  - destruct Hh as [(e & b & Hd) Hn].
    destruct Hd as [Hd|Hd];
      [exact (Hn (proj1 (W5 _ _ _ Hd))) | exact (Hn (proj2 (W5 _ _ _ Hd)))].
  - destruct Hh as (Hs & a & b & Hin & Hnk).
    destruct (W6 Hs _ _ _ Hin) as (tx & gs & gd & h & _ & (X & I & M) & _).
    exact (maps_to_no_key _ _ _ M Hnk).
  - destruct Hh as (Hs & (a & b & tx & gd & h & X & I & Hin & Mt & Mn) & Hne).
    destruct (W6 Hs _ _ _ Hin) as (tx' & gs' & gd' & h' & Mt' & (X' & I' & Mn') & _).
    pose proof (maps_to_fun _ _ _ _ Mt Mt') as E1.
    pose proof (maps_to_fun _ _ _ _ Mn Mn') as E2.
    apply Hne. congruence.
  - destruct Hh as (Hs & a & b & Hin & Hnk).
    destruct (W6 Hs _ _ _ Hin) as (tx & gs & gd & h & _ & _ & (X & I & M)).
    exact (maps_to_no_key _ _ _ M Hnk).
  - destruct Hh as (Hs & (a & b & tx & gs & h & X & I & Hin & Mt & Mn) & Hne).
    destruct (W6 Hs _ _ _ Hin) as (tx' & gs' & gd' & h' & Mt' & _ & (X' & I' & Mn')).
    pose proof (maps_to_fun _ _ _ _ Mt Mt') as E1.
    pose proof (maps_to_fun _ _ _ _ Mn Mn') as E2.
    apply Hne. congruence.
  - destruct Hh as (ix & X & I & M & Hn).
    destruct (W7b _ _ _ _ M) as (L & ML & H1 & _).
    exact (Hn (ex_intro _ L (conj ML H1))).
  - destruct Hh as [Hex Hn]. exact (Hn (W7a Hex)).
  - destruct Hh as (ix & X & I & L & M & ML & Hn).
    destruct (W7b _ _ _ _ M) as (L' & ML' & _ & Heq).
    pose proof (maps_to_fun _ _ _ _ ML ML') as E1. subst L'.
    exact (Hn Heq).
  - destruct Hh as [[ab Hin] Hn].
    destruct (W8 _ _ Hin) as (tx & st & h & L & Mt & _).
    exact (maps_to_no_key _ _ _ Mt Hn).
  - destruct Hh as [[ab Hin] (tx & st & h & Mt & Hn)].
    destruct (W8 _ _ Hin) as (tx' & st' & h' & L & Mt' & ML & H1 & _).
    pose proof (maps_to_fun _ _ _ _ Mt Mt') as E1. inversion E1; subst.
    exact (Hn (ex_intro _ L (conj ML H1))).
  - destruct Hh as [[ab Hin] (tx & st & h & L & Mt & ML & Hn)].
    destruct (W8 _ _ Hin) as (tx' & st' & h' & L' & Mt' & ML' & _ & Heq).
    pose proof (maps_to_fun _ _ _ _ Mt Mt') as E1. inversion E1; subst.
    pose proof (maps_to_fun _ _ _ _ ML ML') as E2. subst L'.
    exact (Hn Heq).
Qed.


Lemma colim_check_correct_proof : colim_check_correct.
Proof.
  unfold colim_check_correct. intros.
  exact (cc_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C).
Qed.

Lemma colim_check_error_true_proof : colim_check_error_true.
Proof.
  unfold colim_check_error_true. intros.
  exact (cc_error_true _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C err H).
Qed.

Lemma colim_check_error_refutes_wf_proof : colim_check_error_refutes_wf.
Proof.
  unfold colim_check_error_refutes_wf. intros. exact (cc_refutes C err H).
Qed.

(* ------------------------------------------------------------------ *)
(* The presentation never fails for a missing transform.               *)
(* ------------------------------------------------------------------ *)

Section CCNT.
  Context {V Ty En Sym Fk Att Gen Sk Obj N E : Type}.
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  Lemma cc_egs_not_nt (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj)
      (gs : list (Gen * En)) :
    forall x, edge_gen_eqs (Obj := Obj) (Att := Att) (Fk := Fk) (Sym := Sym)
                Gen_eq_dec e a b h gs = inr x ->
    forall e', x <> ce_no_transform e'.
  Proof.
    induction gs as [|[g w] gs IH]; simpl; intros x H e'.
    - discriminate.
    - destruct (tf_gen_img Gen_eq_dec h g) as [u|]; [|injection H as <-; discriminate].
      destruct (edge_gen_eqs Gen_eq_dec e a b h gs) as [r|r] eqn:E1;
        [discriminate|].
      injection H as <-. exact (IH r eq_refl e').
  Qed.

  Lemma cc_ess_not_nt (e : E) (a b : N)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj)
      (ss : list (Sk * Ty)) :
    forall x, edge_sk_eqs (Obj := Obj) (Att := Att) (Fk := Fk) (Sym := Sym)
                Sk_eq_dec e a b h ss = inr x ->
    forall e', x <> ce_no_transform e'.
  Proof.
    induction ss as [|[g w] ss IH]; simpl; intros x H e'.
    - discriminate.
    - destruct (tf_sk_img Sk_eq_dec h g) as [u|]; [|injection H as <-; discriminate].
      destruct (edge_sk_eqs Sk_eq_dec e a b h ss) as [r|r] eqn:E1;
        [discriminate|].
      injection H as <-. exact (IH r eq_refl e').
  Qed.

  Lemma cc_edge_eqs_nt
      (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) (e0 e : E) (a b : N) :
    edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D (e0, (a, b))
      = inr (ce_no_transform e) ->
    key_lookup E_eq_dec e0 (dg_trans D) = None /\ e0 = e.
  Proof.
    unfold edge_eqs.
    destruct (key_lookup E_eq_dec e0 (dg_trans D)) as [h|] eqn:EL.
    - destruct (edge_gen_eqs Gen_eq_dec e0 a b h
                  (first_keys Gen_eq_dec (inst_gens (tf_src h)))) as [r1|x1] eqn:E1.
      + destruct (edge_sk_eqs Sk_eq_dec e0 a b h
                    (first_keys Sk_eq_dec (inst_sks (tf_src h)))) as [r2|x2] eqn:E2;
          [discriminate|].
        intro H. injection H as H'. exfalso.
        exact (cc_ess_not_nt _ _ _ _ _ _ E2 e H').
      + intro H. injection H as H'. exfalso.
        exact (cc_egs_not_nt _ _ _ _ _ _ E1 e H').
    - intro H. injection H as H'. split; [reflexivity | exact H'].
  Qed.

  Lemma cc_edges_eqs_inr
      (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E) (es : list (E * (N * N))) :
    forall x, edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es = inr x ->
    exists ed, In ed es /\ edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed = inr x.
  Proof.
    induction es as [|ed es IH]; simpl; intros x H.
    - discriminate.
    - destruct (edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed) as [r|y] eqn:E1.
      + destruct (edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es) as [r'|y'] eqn:E2;
          [discriminate|].
        injection H as <-. destruct (IH y' eq_refl) as (ed' & Hin & He).
        exists ed'. split; [right; exact Hin | exact He].
      + injection H as <-. exists ed. split; [left; reflexivity | exact E1].
  Qed.
End CCNT.

Lemma cc_maps_map {K X Y : Type} (g : X -> Y) (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v ->
  maps_to (map (fun p => (fst p, g (snd p))) l) k (g v).
Proof.
  intros (l1 & l2 & -> & Hn).
  exists (map (fun p => (fst p, g (snd p))) l1),
         (map (fun p => (fst p, g (snd p))) l2).
  split; [rewrite map_app; reflexivity|].
  intros w Hw. apply in_map_iff in Hw.
  destruct Hw as ([k' v'] & Heq & Hin). simpl in Heq.
  injection Heq as -> _. exact (Hn v' Hin).
Qed.

Lemma colim_check_no_transform_proof : colim_check_no_transform.
Proof.
  unfold colim_check_no_transform. intros V Ty En Sym Fk Att Gen Sk Obj N E IX TX
    TE IM OK OV NM RT V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec TE_eq_dec
    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C e Hok Heq.
  pose proof (proj1 (cc_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) Hok)
    as (W1 & W2 & W3 & W4 & W5 & W6 & W7a & W7b & W8).
  unfold colim_pres in Heq.
  destruct (edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec (ci_diagram C)
              (colim_edges E_eq_dec (ci_diagram C))) as [r|x] eqn:Hee;
    [discriminate|].
  injection Heq as Hx. subst x.
  destruct (cc_edges_eqs_inr _ _ _ _ _ _ Hee) as ([e0 [a b]] & Hin & Hed).
  destruct (cc_edge_eqs_nt _ _ _ _ _ _ _ _ Hed) as [EL ->].
  unfold colim_edges in Hin. apply cc_fk_sub in Hin. simpl in Hin.
  destruct (W8 _ _ Hin) as (tx & st & h & L & Mt & _).
  pose proof (cc_maps_map (fun x => snd x) _ _ _ Mt) as M.
  simpl in M.
  pose proof (proj2 (cc_kl_maps E_eq_dec _ _ _) M) as K.
  simpl in EL. rewrite K in EL. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* Appending a fresh binding.                                          *)
(* ------------------------------------------------------------------ *)

Lemma cc_kl_snoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k n : K) (x : X) :
  Spec.base_saturate.key_lookup dec k (l ++ [(n, x)])
  = match Spec.base_saturate.key_lookup dec k l with
    | Some y => Some y
    | None => if dec k n then Some x else None
    end.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [reflexivity|].
  destruct (dec k k'); [reflexivity | exact IH].
Qed.

Lemma cc_maps_snoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k n : K) (x v : X) :
  maps_to (l ++ [(n, x)]) k v
  <-> maps_to l k v \/ (no_key l k /\ k = n /\ v = x).
Proof.
  rewrite <- (cc_kl_maps dec), (cc_kl_snoc dec). split.
  - destruct (Spec.base_saturate.key_lookup dec k l) as [y|] eqn:E.
    + intro H. cbn in H. injection H as <-. left. exact (proj1 (cc_kl_maps dec _ _ _) E).
    + cbn. destruct (dec k n) as [->|Hne]; [|discriminate].
      intro H. injection H as <-. right.
      split; [exact (proj1 (cc_kl_none dec _ _) E) | split; reflexivity].
  - intros [M | (Hn & -> & ->)].
    + rewrite (proj2 (cc_kl_maps dec _ _ _) M). reflexivity.
    + rewrite (proj2 (cc_kl_none dec _ _) Hn).
      destruct (dec n n) as [_|Hne]; [reflexivity | exfalso; apply Hne; reflexivity].
Qed.

Lemma cc_agree_snoc {K X : Type} (l : list (K * X)) (k : K) (x : X) :
  keys_agree l -> no_key l k -> keys_agree (l ++ [(k, x)]).
Proof.
  intros Ha Hn k' v1 v2 H1 H2. rewrite in_app_iff in H1, H2.
  destruct H1 as [H1|[H1|[]]], H2 as [H2|[H2|[]]].
  - exact (Ha _ _ _ H1 H2).
  - inversion H2; subst. exfalso. exact (Hn v1 H1).
  - inversion H1; subst. exfalso. exact (Hn v2 H2).
  - inversion H1; inversion H2; subst. reflexivity.
Qed.

Lemma cc_nokey_map {K X Y : Type} (g : X -> Y) (l : list (K * X)) (k : K) :
  no_key l k -> no_key (map (fun p => (fst p, g (snd p))) l) k.
Proof.
  intros Hn w Hw. apply in_map_iff in Hw.
  destruct Hw as ([k' v'] & Heq & Hin). simpl in Heq.
  injection Heq as -> _. exact (Hn v' Hin).
Qed.

Section CCEE.
  Context {V Ty En Sym Fk Att Gen Sk Obj N E : Type}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  Lemma cc_edges_eqs_ext
      (D D' : diagram V Ty En Sym Fk Att Gen Sk Obj N E) (e : E)
      (h : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj) :
    dg_trans D' = dg_trans D ++ [(e, h)] ->
    forall es : list (E * (N * N)),
      (forall ed, In ed es -> fst ed <> e) ->
      edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D' es
      = edges_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D es.
  Proof.
    intro Ht. induction es as [|ed es IH]; simpl; intro Hall; [reflexivity|].
    assert (Hed : edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D' ed
                  = edge_eqs E_eq_dec Gen_eq_dec Sk_eq_dec D ed).
    { destruct ed as [e0 [a b]]. unfold edge_eqs.
      rewrite Ht, cc_kl_snoc.
      pose proof (Hall (e0, (a, b)) (or_introl eq_refl)) as Hne. simpl in Hne.
      destruct (key_lookup E_eq_dec e0 (dg_trans D)) as [h0|];
        [reflexivity|].
      destruct (E_eq_dec e0 e) as [Heq|_]; [exfalso; exact (Hne Heq)|].
      reflexivity. }
    rewrite Hed, IH; [reflexivity|].
    intros ed' Hin. exact (Hall ed' (or_intror Hin)).
  Qed.
End CCEE.

Lemma colim_check_extra_edge_proof : colim_check_extra_edge.
Proof.
  unfold colim_check_extra_edge.
  intros V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec TE_eq_dec
    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C e tx st h Hok Hns Hne.
  cbv zeta.
  pose proof (proj1 (cc_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) Hok)
    as (W1 & W2 & W3 & W4 & W5 & W6 & W7a & W7b & W8).
  split.
  - refine (proj2 (cc_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).
    unfold colim_wf. simpl.
    assert (W3' : keys_agree (ci_edge_xps
      (Build_colim_input (ci_sch_xp C) (ci_sch C) (ci_shape_nodes C)
        (ci_shape_edges C) (ci_nodes C) (ci_edges C ++ [(e, (tx, st, h))])
        (ci_sch_eqs C) (ci_node_eqs C) (ci_edge_eqs C) (ci_static_typing C)))).
    { unfold ci_edge_xps. simpl. rewrite map_app. simpl.
      exact (cc_agree_snoc _ _ _ W3
               (cc_nokey_map (fun v => fst (fst v)) _ _ Hne)). }
    refine (conj W1 (conj W2 (conj W3' (conj W4 (conj W5 (conj _ (conj W7a
              (conj W7b _)))))))).
    + intros Hs e' a b Hin.
      destruct (W6 Hs e' a b Hin) as (tx0 & gs & gd & h0 & Mt & Mn1 & Mn2).
      exists tx0, gs, gd, h0. split; [|split; assumption].
      exact (proj2 (cc_maps_snoc E_eq_dec _ _ _ _ _) (or_introl Mt)).
    + intros e' ab Hin.
      destruct (W8 e' ab Hin) as (tx0 & st0 & h0 & L & Mt & ML & H1 & H2).
      exists tx0, st0, h0, L. split; [|split; [exact ML | split; assumption]].
      exact (proj2 (cc_maps_snoc E_eq_dec _ _ _ _ _) (or_introl Mt)).
  - unfold colim_pres.
    rewrite (cc_edges_eqs_ext E_eq_dec Gen_eq_dec Sk_eq_dec
               (ci_diagram C) _ e h).
    + reflexivity.
    + unfold ci_diagram. simpl. rewrite map_app. reflexivity.
    + intros [k v] Hin Heq. simpl in Heq. subst k.
      unfold colim_edges in Hin. apply cc_fk_sub in Hin. simpl in Hin.
      exact (Hns v Hin).
Qed.

Lemma colim_check_extra_node_proof : colim_check_extra_node.
Proof.
  unfold colim_check_extra_node.
  intros V Ty En Sym Fk Att Gen Sk Obj N E IX TX TE IM OK OV NM RT
    V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Obj_eq_dec N_eq_dec E_eq_dec IX_eq_dec TX_eq_dec TE_eq_dec
    IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec C n ix X I L
    Hok Hnsh Hnn Hnne Hxs Hle Hse Hsc.
  cbv zeta.
  pose proof (proj1 (cc_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C) Hok)
    as (W1 & W2 & W3 & W4 & W5 & W6 & W7a & W7b & W8).
  split.
  - refine (proj2 (cc_correct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _).
    unfold colim_wf. simpl.
    assert (W2' : keys_agree (ci_node_xps
      (Build_colim_input (ci_sch_xp C) (ci_sch C) (ci_shape_nodes C)
        (ci_shape_edges C) (ci_nodes C ++ [(n, (ix, X, I))]) (ci_edges C)
        (ci_sch_eqs C) (ci_node_eqs C ++ [(n, L)]) (ci_edge_eqs C)
        (ci_static_typing C)))).
    { unfold ci_node_xps. simpl. rewrite map_app. simpl.
      exact (cc_agree_snoc _ _ _ W2
               (cc_nokey_map (fun v => fst (fst v)) _ _ Hnn)). }
    refine (conj W1 (conj W2' (conj W3 (conj _ (conj W5 (conj _ (conj _
              (conj _ W8)))))))).
    + intros n0 ix0 X0 I0 M.
      destruct (proj1 (cc_maps_snoc N_eq_dec _ _ _ _ _) M)
        as [M0 | (_ & _ & Hv)].
      * exact (W4 _ _ _ _ M0).
      * inversion Hv; subst. exact Hxs.
    + intros Hs e' a b Hin.
      destruct (W6 Hs e' a b Hin) as (tx0 & gs & gd & h0 & Mt & (X1 & I1 & M1)
        & (X2 & I2 & M2)).
      exists tx0, gs, gd, h0. split; [exact Mt|]. split.
      * exists X1, I1. exact (proj2 (cc_maps_snoc N_eq_dec _ _ _ _ _) (or_introl M1)).
      * exists X2, I2. exact (proj2 (cc_maps_snoc N_eq_dec _ _ _ _ _) (or_introl M2)).
    + intros _. exact Hse.
    + intros n0 ix0 X0 I0 M.
      destruct (proj1 (cc_maps_snoc N_eq_dec _ _ _ _ _) M)
        as [M0 | (Hk0 & Hk1 & Hv)].
      * destruct (W7b _ _ _ _ M0) as (L0 & ML & H1 & H2).
        exists L0. split;
          [exact (proj2 (cc_maps_snoc N_eq_dec _ _ _ _ _) (or_introl ML))|].
        split; assumption.
      * subst n0. inversion Hv; subst. exists L. split;
          [exact (proj2 (cc_maps_snoc N_eq_dec _ _ _ _ _)
                    (or_intror (conj Hnne (conj eq_refl eq_refl))))|].
        split; assumption.
  - unfold colim_nodes, ci_diagram. simpl.
    apply (proj2 (cc_fk_maps N_eq_dec _ _ _)).
    rewrite map_app. simpl.
    exact (proj2 (cc_maps_snoc N_eq_dec _ _ _ _ _)
             (or_intror (conj (cc_nokey_map (fun v => snd v) _ _ Hnn)
                              (conj eq_refl eq_refl)))).
Qed.
