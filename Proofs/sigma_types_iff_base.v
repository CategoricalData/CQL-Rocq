(* Proofs for piece sigma-types-iff. Statements: Spec/sigma_types_iff.v
  . Status: PARTIAL. Proved here, closed under the global
   context:
     repr_inst_wf                 the represented instance is well formed;
     sigma_types_iff_of           sigma_types_if -> sigma_types_repr ->
                                  sigma_types_iff;
     repr_iff_of_bridges           at a represented instance, the
                                  unit is an iso iff F_o is a bijection at
                                  c, given ten bridge facts br_* (section
                                  ReprBridges);
     sigma_types_repr_of_bridges  sigma_repr_bridges -> sigma_types_repr;
     br_img_of                    map_wf + In c -> c has an image;
     sigma_types_repr_of_bridge_rows_gap
                                  map_trans_sorted_obs -> map_trans_eq_obs
                                  -> sigma_talg_presents_repr ->
                                  sigma_commute_gap -> sigma_types_repr;
     helpers for br_commute (only_var_of_has_sort, trans_x_sym,
       map_trans_sym, unit_t_sym, assoc lemmas).
   OPEN: sigma_commute_gap (br_commute in the setting; needs a normal-form
   transport fact: F preserves talg_nf of I's tables into Sigma_M I's
   tables, from saturate_correct + sigma_sat_presents), and
   sigma_types_if,
   so sigma_types_if_proof, sigma_types_repr_proof and
   sigma_types_iff_proof are not given. No Admitted, no axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_schema Spec.base_instance Spec.base_instance_check
  Spec.base_mapping Spec.base_talg Spec.base_saturate
  Spec.base_decide_sound Spec.sigma_tables Spec.base_collage
  Spec.base_translate Spec.base_diverge_guard Spec.base_decide
  Spec.sigma_types_iff Spec.base_mapping_check.
From CqlCoq Require Proofs.base_term.
From CqlCoq Require Spec.map_trans_respects Spec.sigma_talg_presents_repr.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The represented instance is well formed when its entity is declared. *)
(* ------------------------------------------------------------------ *)

Lemma repr_inst_wf {V Ty En Sym Fk Att Obj Gen Sk Cls : Type}
      (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
      (S : schema V Ty En Sym Fk Att Obj) (g : Gen) (c : En) :
  In c (sch_ens S) ->
  inst_wf (Sk := Sk) java_tys obj_test (repr_inst S g c).
Proof.
  intro Hc.
  unfold inst_wf, repr_inst. simpl.
  repeat split.
  - intros k v1 v2 H1 H2.
    destruct H1 as [H1 | []]. destruct H2 as [H2 | []].
    inversion H1; inversion H2; congruence.
  - intros k v1 v2 H1 H2. contradiction.
  - intros g0 en [H | []]. inversion H; subst. exact Hc.
  - intros k ty H. contradiction.
  - intros e H. contradiction.
Qed.

(* ------------------------------------------------------------------ *)
(* sigma_types_iff, from the two statements it is built from.           *)
(* ------------------------------------------------------------------ *)

(* Not yet a proof of sigma_types_iff: this is the reduction. Given the
   "if" statement and the "represented step" statement, the iff holds. *)
Lemma sigma_types_iff_of : sigma_types_if -> sigma_types_repr -> sigma_types_iff.
Proof.
  intros Hif Hrep.
  unfold sigma_types_iff.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         java_tys obj_test fk_var dv dI dJ M Hset Hreps.
  split.
  - (* keeps -> cartesian: test each entity with its represented instance *)
    intro Hkeep.
    unfold sigma_keeps_talg in Hkeep.
    unfold map_cartesian.
    intros c Hc.
    destruct (Hreps c Hc) as (g & fI & fJ & TI & AI & o & Hrun).
    pose proof (Hkeep (repr_inst (map_src M) g c) fI fJ TI AI o
                  (repr_inst_wf java_tys obj_test (map_src M) g c Hc)
                  eq_refl Hrun) as Hu.
    refine (proj1 (Hrep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                        Hset Hc Hrun) Hu).
  - (* cartesian -> keeps: the "if" statement *)
    intro Hcart.
    unfold sigma_keeps_talg.
    refine (Hif _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                Hset Hcart).
Qed.

(* ------------------------------------------------------------------ *)
(* sigma_types_repr, reduced to bridge facts.                  *)
(* ------------------------------------------------------------------ *)

(* At the instance represented by c (one generator g), an observable t
   on c in the context (v: c) is read in I's tables by putting g for v
   and translating (rdS); likewise an observable on F c over M's target
   in the tables of Sigma_M I (rdT). The bridge facts below say what
   these readings do. None of them is proved here: they are what is
   left. Given all of them, sigma_types_repr's two sides agree
   (repr_iff_of_bridges, proved). *)

#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Helpers for br_commute.                               *)
(* ------------------------------------------------------------------ *)

Lemma assoc_lookup_has {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (l : list (K * X)) (k : K) :
  has_key l k -> exists v, assoc_lookup dec k l = Some v.
Proof.
  induction l as [|[k' v'] l IH]; intros [v Hv]; [destruct Hv|].
  simpl. destruct (dec k k') as [e|n]; [eauto|].
  destruct Hv as [Heq|Hv]; [inversion Heq; congruence|].
  apply IH. exists v. exact Hv.
Qed.

Lemma assoc_lookup_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
      (l : list (K * X)) (k : K) (v : X) :
  assoc_lookup dec k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; simpl; [discriminate|].
  destruct (dec k k') as [e|n].
  - intro H. inversion H. subst. left. reflexivity.
  - intro H. right. exact (IH H).
Qed.

(* The only variable of a term is y. *)
Inductive only_var {V Ty Sym Fk Att Gen Sk Obj : Type} (y : V)
  : term V Ty Sym Fk Att Gen Sk Obj -> Prop :=
| ov_var : only_var y (t_var y)
| ov_sym f args : Forall (only_var y) args -> only_var y (t_sym f args)
| ov_att a b : only_var y b -> only_var y (t_att a b)
| ov_fk k b : only_var y b -> only_var y (t_fk k b)
| ov_gen g0 : only_var y (t_gen g0)
| ov_sk s : only_var y (t_sk s)
| ov_obj o ty : only_var y (t_obj o ty).

Lemma maps_to_single {K X : Type} (y : K) (e : X) k v :
  maps_to [(y, e)] k v -> k = y.
Proof.
  intros (l1 & l2 & Hl & _). destruct l1 as [|p l1].
  - simpl in Hl. inversion Hl. reflexivity.
  - simpl in Hl. inversion Hl as [[Hp Hnil]].
    exfalso. exact (app_cons_not_nil l1 l2 (k, v) Hnil).
Qed.

Lemma maps_to_nil {K X : Type} k (v : X) : ~ maps_to (@nil (K * X)) k v.
Proof.
  intros (l1 & l2 & Hl & _). exact (app_cons_not_nil l1 l2 (k, v) Hl).
Qed.

Lemma only_var_of_has_sort {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
      (obj_test : Cls -> Obj -> obj_verdict)
      (D : term_decls Ty En Sym Fk Att Gen Sk Cls) (y : V) (e : En) :
  forall (b : term V Ty Sym Fk Att Gen Sk Obj) s,
    has_sort obj_test D [] [(y, e)] b s -> only_var y b.
Proof.
  intro b.
  apply (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
           (fun b => forall s, has_sort obj_test D [] [(y, e)] b s -> only_var y b)).
  - intros x s H. inversion H; subst.
    + exfalso. eapply maps_to_nil. eassumption.
    + match goal with Hm : maps_to [(y, e)] x _ |- _ =>
        rewrite (maps_to_single y e x _ Hm) end. constructor.
  - intros f args IH s H. inversion H; subst. constructor.
    match goal with H2 : Forall2 _ args ?d |- _ => clear -IH H2; revert d H2 end.
    induction IH as [|a l Ha Hl IHl]; intros dom H2; constructor.
    + inversion H2; subst. eapply Ha. eassumption.
    + inversion H2; subst. eapply IHl. eassumption.
  - intros a arg IH s H. inversion H; subst. constructor. eapply IH. eassumption.
  - intros k arg IH s H. inversion H; subst. constructor. eapply IH. eassumption.
  - intros g0 s H. constructor.
  - intros s0 s H. constructor.
  - intros o ty s H. constructor.
Qed.

(* The function-symbol case of trans_x, through a named list function. *)
Section ListEqs.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.

  Fixpoint trans_xs (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
      (l : list (term V Ty Sym Fk Att Gen Sk Obj))
      : ta_run V Ty En Sym Fk Att Gen Sk Obj (list (talg_term V Ty Sym Sk Att Obj)) :=
    match l with
    | [] => ta_ok []
    | u :: us =>
        match trans_x Fk_eq_dec Gen_eq_dec T u with
        | ta_stop w => ta_stop w
        | ta_ok u' =>
            match trans_xs T us with
            | ta_stop w => ta_stop w
            | ta_ok us' => ta_ok (u' :: us')
            end
        end
    end.

  Lemma trans_x_sym T f l :
    trans_x Fk_eq_dec Gen_eq_dec T (t_sym f l)
    = match trans_xs T l with
      | ta_stop w => ta_stop w
      | ta_ok a => ta_ok (t_sym f a)
      end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (trans_x Fk_eq_dec Gen_eq_dec T a) as [a'|w]; [|reflexivity].
    destruct (trans_xs T l) as [ws|w];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.
End ListEqs.

Section ListEqsM.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.

  Fixpoint mtrs (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
      : sum (list (term V Ty Sym Fk2 Att2 Gen Sk Obj)) (trans_error Fk1 Att1) :=
    match l with
    | [] => inl []
    | x :: l' =>
        match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M x with
        | tr_err e => inr e
        | tr_ok r =>
            match mtrs l' with
            | inr e => inr e
            | inl rs => inl (r :: rs)
            end
        end
    end.

  Lemma map_trans_sym f l :
    map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (t_sym f l)
    = match mtrs l with
      | inr e => tr_err e
      | inl rs => tr_ok (t_sym f rs)
      end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M a) as [a'|e];
      [|reflexivity].
    destruct (mtrs l) as [ws|e];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.

  Fixpoint uterms (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (TJ : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
      (l : list (talg_term V Ty Sym Sk Att1 Obj))
      : unit_t_run V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
          (list (talg_term V Ty Sym Sk Att2 Obj)) :=
    match l with
    | [] => ut_ok []
    | u :: us =>
        match unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
                M TI TJ u with
        | ut_stop w => ut_stop w
        | ut_ok u' =>
            match uterms TI TJ us with
            | ut_stop w => ut_stop w
            | ut_ok us' => ut_ok (u' :: us')
            end
        end
    end.

  Lemma unit_t_sym TI TJ f l :
    unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec M TI TJ
      (t_sym f l)
    = match uterms TI TJ l with
      | ut_stop w => ut_stop w
      | ut_ok a => ut_ok (t_sym f a)
      end.
  Proof.
    induction l as [|a l IH]; [reflexivity|].
    simpl in IH |- *.
    destruct (unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
                M TI TJ a) as [a'|w]; [|reflexivity].
    destruct (uterms TI TJ l) as [ws|w];
    match type of IH with context [match ?X with _ => _ end] => destruct X end;
    simpl in IH; try discriminate; inversion IH; subst; reflexivity.
  Qed.
End ListEqsM.

Section ReprBridges.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable AI : talg V Ty Sym Sk Att1 Obj.
  Variable o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  Definition rdS (v : V) (t : sch_term V Ty Sym Fk1 Att1 Obj) :=
    trans_x Fk1_eq_dec Gen_eq_dec TI
      (subst1 V_eq_dec v (t_gen g) (col_sch_lift (Gen := Gen) (Sk := Sk) t)).

  Definition rdT (v : V) (u : sch_term V Ty Sym Fk2 Att2 Obj) :=
    trans_x Fk2_eq_dec Gen_eq_dec (sgt_out_tables o)
      (subst1 V_eq_dec v (t_gen g) (col_sch_lift (Gen := Gen) (Sk := Sk) u)).

  Definition trS (t : sch_term V Ty Sym Fk1 Att1 Obj) :=
    map_trans_term (Gen := Empty_set) (Sk := Empty_set)
      V_eq_dec Fk1_eq_dec Att1_eq_dec M t.

  Definition sortS (v : V) t :=
    obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Obj_eq_dec En1_eq_dec (map_src M) v c t.
  Definition sortT (v : V) (c2 : En2) u :=
    obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec En2_eq_dec (map_dst M) v c2 u.
  Definition eqS (v : V) t t' :=
    obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Obj_eq_dec En1_eq_dec (map_src M) v c t t'.
  Definition eqT (v : V) (c2 : En2) u u' :=
    obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec En2_eq_dec (map_dst M) v c2 u u'.
  Definition sortI s :=
    talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec
      (sch_ts (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))) AI s.
  Definition sortJ w :=
    talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      (sch_ts (map_dst M)) (sgt_out_talg o) w.
  Definition eqI s s' :=
    talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec Obj_eq_dec
      (sch_ts (inst_sch (repr_inst (Sk := Sk) (map_src M) g c))) AI s s'.
  Definition eqJ w w' :=
    talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec Obj_eq_dec
      (sch_ts (map_dst M)) (sgt_out_talg o) w w'.
  Definition uterm s :=
    unit_t_term V_eq_dec Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec
      M TI (sgt_out_tables o) s.

  (* c has an image. *)
  Definition br_img : Prop := exists c2, map_en_img En1_eq_dec M c = Some c2.
  (* Reading in I's tables is total and keeps the type. *)
  Definition br_tot_S : Prop :=
    forall v tau t, sortS v t = Some (inl tau) ->
      exists s, rdS v t = ta_ok s /\ sortI s = Some (inl tau).
  (* Reading in Sigma_M I's tables is total and keeps the type. *)
  Definition br_tot_T : Prop :=
    forall c2 v tau u, map_en_img En1_eq_dec M c = Some c2 ->
      sortT v c2 u = Some (inl tau) ->
      exists w, rdT v u = ta_ok w /\ sortJ w = Some (inl tau).
  (* Every term of I's type algebra is the reading of an observable. *)
  Definition br_back_S : Prop :=
    forall v tau s, sortI s = Some (inl tau) ->
      exists t, sortS v t = Some (inl tau) /\ rdS v t = ta_ok s.
  (* Every term of Sigma_M I's type algebra is the reading of an
     observable on F c. *)
  Definition br_back_T : Prop :=
    forall c2 v tau w, map_en_img En1_eq_dec M c = Some c2 ->
      sortJ w = Some (inl tau) ->
      exists u, sortT v c2 u = Some (inl tau) /\ rdT v u = ta_ok w.
  (* The type algebra of I presents S_o(c, -): readings are provably
     equal there exactly when the observables are provably equal in S. *)
  Definition br_faith_S : Prop :=
    forall v tau t t' s s',
      sortS v t = Some (inl tau) -> sortS v t' = Some (inl tau) ->
      rdS v t = ta_ok s -> rdS v t' = ta_ok s' ->
      (eqS v t t' <-> eqI s s').
  (* The same for Sigma_M I and T_o(F c, -). *)
  Definition br_faith_T : Prop :=
    forall c2 v tau u u' w w', map_en_img En1_eq_dec M c = Some c2 ->
      sortT v c2 u = Some (inl tau) -> sortT v c2 u' = Some (inl tau) ->
      rdT v u = ta_ok w -> rdT v u' = ta_ok w' ->
      (eqT v c2 u u' <-> eqJ w w').
  (* Translation along M is total on observables and keeps the type. *)
  Definition br_tr_sorted : Prop :=
    forall c2 v tau t, map_en_img En1_eq_dec M c = Some c2 ->
      sortS v t = Some (inl tau) ->
      exists u, trS t = tr_ok u /\ sortT v c2 u = Some (inl tau).
  (* Translation along M keeps provable equality of observables. *)
  Definition br_tr_eq : Prop :=
    forall c2 v tau t t' u u', map_en_img En1_eq_dec M c = Some c2 ->
      sortS v t = Some (inl tau) -> sortS v t' = Some (inl tau) ->
      trS t = tr_ok u -> trS t' = tr_ok u' ->
      eqS v t t' -> eqT v c2 u u'.
  (* The canonical map on a reading is the reading of the translation. *)
  Definition br_commute : Prop :=
    forall v tau t u s, sortS v t = Some (inl tau) ->
      trS t = tr_ok u -> rdS v t = ta_ok s ->
      exists w, uterm s = ut_ok w /\ rdT v u = ta_ok w.

  (* All bridge facts at once. *)
  Definition repr_bridges : Prop :=
    br_img /\ br_tot_S /\ br_tot_T /\ br_back_S /\ br_back_T /\
    br_faith_S /\ br_faith_T /\ br_tr_sorted /\ br_tr_eq /\ br_commute.

  Lemma repr_iff_of_bridges (v0 : V) :
    br_img -> br_tot_S -> br_tot_T -> br_back_S -> br_back_T ->
    br_faith_S -> br_faith_T -> br_tr_sorted -> br_tr_eq -> br_commute ->
    (unit_t_iso V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       M (repr_inst (map_src M) g c) TI AI o
     <->
     map_cartesian_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M c).
  Proof.
    intros Himg HtotS HtotT HbackS HbackT HfS HfT Htrs Htre Hcom.
    split.
    - intro Hiso. unfold map_cartesian_at. cbv zeta.
      intros c2 v tau Hc2.
      unfold unit_t_iso in Hiso. cbv zeta in Hiso.
      destruct (Hiso tau) as [Itot [Iinj [Iwd Ion]]].
      split; [| split].
      + intros t Ht. exact (Htrs c2 v tau t Hc2 Ht).
      + intros t t' u u' Ht Ht' Hu Hu' Heq.
        destruct (HtotS v tau t Ht) as [s [Hs Hss]].
        destruct (HtotS v tau t' Ht') as [s' [Hs' Hss']].
        destruct (Htrs c2 v tau t Hc2 Ht) as [u0 [Hu0 Hsu0]].
        destruct (Htrs c2 v tau t' Hc2 Ht') as [u0' [Hu0' Hsu0']].
        assert (u0 = u) by (unfold trS in Hu0; congruence). subst u0.
        assert (u0' = u') by (unfold trS in Hu0'; congruence). subst u0'.
        destruct (Hcom v tau t u s Ht Hu Hs) as [w [Hw Hrw]].
        destruct (Hcom v tau t' u' s' Ht' Hu' Hs') as [w' [Hw' Hrw']].
        apply (proj2 (HfS v tau t t' s s' Ht Ht' Hs Hs')).
        apply (Iinj s s' w w' Hss Hss' Hw Hw').
        exact (proj1 (HfT c2 v tau u u' w w' Hc2 Hsu0 Hsu0' Hrw Hrw') Heq).
      + intros u Hsu.
        destruct (HtotT c2 v tau u Hc2 Hsu) as [w [Hw Hsw]].
        destruct (Ion w Hsw) as [s [u'' [Hss [Hus HeqJ]]]].
        destruct (HbackS v tau s Hss) as [t [Ht Hrt]].
        destruct (Htrs c2 v tau t Hc2 Ht) as [u1 [Hu1 Hsu1]].
        destruct (Hcom v tau t u1 s Ht Hu1 Hrt) as [w1 [Hw1 Hrw1]].
        assert (w1 = u'') by (unfold uterm in Hw1; congruence). subst w1.
        exists t, u1. split; [exact Ht | split; [exact Hu1 |]].
        exact (proj2 (HfT c2 v tau u1 u u'' w Hc2 Hsu1 Hsu Hrw1 Hw) HeqJ).
    - intro Hcart. unfold map_cartesian_at in Hcart. cbv zeta in Hcart.
      destruct Himg as [c2 Hc2].
      unfold unit_t_iso. cbv zeta. intro tau.
      destruct (Hcart c2 v0 tau Hc2) as [Ctot [Cinj Con]].
      split; [| split; [| split]].
      + intros s Hss.
        destruct (HbackS v0 tau s Hss) as [t [Ht Hrt]].
        destruct (Htrs c2 v0 tau t Hc2 Ht) as [u [Hu Hsu]].
        destruct (Hcom v0 tau t u s Ht Hu Hrt) as [w [Hw Hrw]].
        destruct (HtotT c2 v0 tau u Hc2 Hsu) as [w0 [Hw0 Hsw0]].
        exists w. split; [exact Hw |].
        assert (w0 = w) by (unfold rdT in Hw0, Hrw; congruence). subst w0.
        exact Hsw0.
      + intros s s' w w' Hss Hss' Hw Hw' HeqJ.
        destruct (HbackS v0 tau s Hss) as [t [Ht Hrt]].
        destruct (HbackS v0 tau s' Hss') as [t' [Ht' Hrt']].
        destruct (Htrs c2 v0 tau t Hc2 Ht) as [u [Hu Hsu]].
        destruct (Htrs c2 v0 tau t' Hc2 Ht') as [u' [Hu' Hsu']].
        destruct (Hcom v0 tau t u s Ht Hu Hrt) as [w1 [Hw1 Hrw1]].
        destruct (Hcom v0 tau t' u' s' Ht' Hu' Hrt') as [w1' [Hw1' Hrw1']].
        assert (w1 = w) by (unfold uterm in Hw1; congruence). subst w1.
        assert (w1' = w') by (unfold uterm in Hw1'; congruence). subst w1'.
        apply (proj1 (HfS v0 tau t t' s s' Ht Ht' Hrt Hrt')).
        apply (Cinj t t' u u' Ht Ht' Hu Hu').
        exact (proj2 (HfT c2 v0 tau u u' w w' Hc2 Hsu Hsu' Hrw1 Hrw1') HeqJ).
      + intros s s' w w' Hss Hss' Hw Hw' HeqI.
        destruct (HbackS v0 tau s Hss) as [t [Ht Hrt]].
        destruct (HbackS v0 tau s' Hss') as [t' [Ht' Hrt']].
        destruct (Htrs c2 v0 tau t Hc2 Ht) as [u [Hu Hsu]].
        destruct (Htrs c2 v0 tau t' Hc2 Ht') as [u' [Hu' Hsu']].
        destruct (Hcom v0 tau t u s Ht Hu Hrt) as [w1 [Hw1 Hrw1]].
        destruct (Hcom v0 tau t' u' s' Ht' Hu' Hrt') as [w1' [Hw1' Hrw1']].
        assert (w1 = w) by (unfold uterm in Hw1; congruence). subst w1.
        assert (w1' = w') by (unfold uterm in Hw1'; congruence). subst w1'.
        apply (proj1 (HfT c2 v0 tau u u' w w' Hc2 Hsu Hsu' Hrw1 Hrw1')).
        apply (Htre c2 v0 tau t t' u u' Hc2 Ht Ht' Hu Hu').
        exact (proj2 (HfS v0 tau t t' s s' Ht Ht' Hrt Hrt') HeqI).
      + intros w Hsw.
        destruct (HbackT c2 v0 tau w Hc2 Hsw) as [u [Hsu Hru]].
        destruct (Con u Hsu) as [t [u' [Ht [Hu' Heq]]]].
        destruct (HtotS v0 tau t Ht) as [s [Hs Hss]].
        destruct (Htrs c2 v0 tau t Hc2 Ht) as [u0 [Hu0 Hsu0]].
        assert (u0 = u') by (unfold trS in Hu0; congruence). subst u0.
        destruct (Hcom v0 tau t u' s Ht Hu' Hs) as [w1 [Hw1 Hrw1]].
        exists s, w1. split; [exact Hss | split; [exact Hw1 |]].
        exact (proj1 (HfT c2 v0 tau u' u w1 w Hc2 Hsu0 Hsu Hrw1 Hru) Heq).
  Qed.

End ReprBridges.

(* What is left for sigma_types_repr, as one proposition: in the setting
   of the proposition, at an entity c of M's source whose represented
   instance's runs finished, every bridge fact holds. *)
Definition sigma_repr_bridges : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    In c (sch_ens (map_src M)) ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv dI dJ fuelI fuelJ M (repr_inst (map_src M) g c) TI AI o ->
    repr_bridges V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec M c g TI AI o.

(* sigma_types_repr follows from the bridge facts (fk_var serves as the
   variable name the "cartesian -> iso" direction needs). *)
Lemma sigma_types_repr_of_bridges : sigma_repr_bridges -> sigma_types_repr.
Proof.
  intros Hbr. unfold sigma_types_repr.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         java_tys obj_test fk_var dv dI dJ M c g fuelI fuelJ TI AI o
         Hset Hc Hrun.
  destruct (Hbr V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              java_tys obj_test fk_var dv dI dJ M c g fuelI fuelJ TI AI o
              Hset Hc Hrun)
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
  exact (repr_iff_of_bridges V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec M c g TI AI o fk_var
           B1 B2 B3 B4 B5 B6 B7 B8 B9 B10).
Qed.

(* br_img follows from map_wf (every source entity has an image). *)
Lemma br_img_of {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
      (fk_var : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (c : En1) :
  map_wf java_tys obj_test fk_var M -> In c (sch_ens (map_src M)) ->
  exists c2, map_en_img En1_eq_dec M c = Some c2.
Proof.
  intros Hwf Hc.
  destruct Hwf as (_ & _ & _ & _ & _ & _ & Hens & _).
  unfold map_en_img. exact (assoc_lookup_has En1_eq_dec _ c (Hens c Hc)).
Qed.

(* The one bridge fact not supplied by another row: br_commute, in the
   setting of sigma_types_repr. *)
Definition sigma_commute_gap : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    In c (sch_ens (map_src M)) ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv dI dJ fuelI fuelJ M (repr_inst (map_src M) g c) TI AI o ->
    br_commute V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.

(* Task 2, reduced: the bridge rows plus the br_commute gap give
   sigma_types_repr. *)
Lemma sigma_types_repr_of_bridge_rows_gap :
  Spec.map_trans_respects.map_trans_sorted_obs ->
  Spec.map_trans_respects.map_trans_eq_obs ->
  Spec.sigma_talg_presents_repr.sigma_talg_presents_repr ->
  sigma_commute_gap ->
  sigma_types_repr.
Proof.
  intros Hsort Heq Hpres Hcom.
  apply sigma_types_repr_of_bridges.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         java_tys obj_test fk_var dv dI dJ M c g fuelI fuelJ TI AI o
         Hset Hc Hrun.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & _ & Hwf & Hresp & Hts & _ & _).
  destruct (Hpres V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
              V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
              En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
              java_tys obj_test fk_var dv dI dJ M c g fuelI fuelJ TI AI o
              Hset Hc Hrun)
    as (P1 & P2 & P3 & P4 & P5 & P6).
  unfold repr_bridges.
  split; [exact (br_img_of En1_eq_dec java_tys obj_test fk_var M c Hwf Hc) |].
  split; [exact P1 |]. split; [exact P2 |]. split; [exact P3 |].
  split; [exact P4 |]. split; [exact P5 |]. split; [exact P6 |].
  split; [exact (Hsort V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
                   V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   java_tys obj_test fk_var M Hwf Hts c) |].
  split; [exact (Heq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls
                   V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                   Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec
                   java_tys obj_test fk_var M Hwf Hts Hresp c) |].
  exact (Hcom V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           java_tys obj_test fk_var dv dI dJ M c g fuelI fuelJ TI AI o
           Hset Hc Hrun).
Qed.
