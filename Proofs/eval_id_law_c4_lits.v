(* Step c4_lits of eval-id-law: every literal of the collage equations of
   eil_talg_pres S JA and of P is a shared value (pu_obj_accepted drops
   none). *)
From Stdlib Require Import List ZArith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_sig Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.eval_id_law Spec.base_term_type Spec.base_schema.
From CqlCoq Require Import Proofs.base_term Proofs.base_talg Proofs.lit_bridge_b2.
From CqlCoq Require Spec.pi_universal Spec.base_instance_check
  Spec.base_schema_check Spec.base_typeside_check Spec.eval_coeval_pres
  Spec.base_inst_model_sound.
From CqlCoq Require Proofs.eval_id_law_c4.

Set Warnings "-register-all".

(* Every literal of a term with a sort is accepted at the declared types. *)
Lemma ll_acc {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls)
    (ctxt : list (V * Ty)) (ctxe : list (V * En)) :
  forall (t : term V Ty Sym Fk Att Gen Sk Obj) s,
    has_sort obj_test D ctxt ctxe t s ->
    forall p, In p (term_objs t) ->
      Spec.pi_universal.pu_obj_accepted (td_java_tys D) obj_test Ty_eq_dec
        (sig_sorts (td_sig D)) p = true.
Proof.
  refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
    (fun t => forall s, has_sort obj_test D ctxt ctxe t s ->
      forall p, In p (term_objs t) ->
      Spec.pi_universal.pu_obj_accepted (td_java_tys D) obj_test Ty_eq_dec
        (sig_sorts (td_sig D)) p = true) _ _ _ _ _ _ _).
  - intros x s _ p Hp. destruct Hp.
  - intros f args HF s Hs p Hp.
    inversion Hs; subst.
    match goal with H : Forall2 _ _ _ |- _ => rename H into H2 end.
    cbn [term_objs] in Hp. apply in_flat_map in Hp as [u [Hu Hpu]].
    revert H2 Hu. generalize dom. clear Hs.
    induction HF as [|a l Ha HF' IH]; intros dm H2 Hu; [destruct Hu|].
    inversion H2 as [|? ? ? ? Hh Hr]; subst.
    destruct Hu as [<-|Hu]; [exact (Ha _ Hh p Hpu)|exact (IH _ Hr Hu)].
  - intros a arg IH s Hs p Hp. inversion Hs; subst. cbn in Hp.
    eapply IH; [eassumption|exact Hp].
  - intros a arg IH s Hs p Hp. inversion Hs; subst. cbn in Hp.
    eapply IH; [eassumption|exact Hp].
  - intros g s _ p Hp. destruct Hp.
  - intros g s _ p Hp. destruct Hp.
  - intros o ty s Hs p Hp. cbn [term_objs] in Hp. destruct Hp as [<-|[]].
    inversion Hs; subst.
    unfold Spec.pi_universal.pu_obj_accepted. cbn [fst snd].
    match goal with H : maps_to _ _ _ |- _ => rename H into Hm end.
    match goal with H : sort_declared _ _ |- _ => rename H into Hd end.
    match goal with H : obj_test _ _ = _ |- _ => rename H into Ho end.
    rewrite (lb_mem_dec_of_in Ty Ty_eq_dec ty _ Hd).
    rewrite (lb_assoc_of_maps_to _ _ Ty_eq_dec _ _ _ Hm). rewrite Ho.
    reflexivity.
Qed.

Section TX.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.

  (* trans_x only drops literals. *)
  Lemma tx_objs : forall (t : term V Ty Sym Fk Att Gen Sk Obj) t',
    trans_x Fk_eq_dec Gen_eq_dec T t = ta_ok t' ->
    forall p, In p (term_objs t') -> In p (term_objs t).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => forall t', trans_x Fk_eq_dec Gen_eq_dec T t = ta_ok t' ->
        forall p, In p (term_objs t') -> In p (term_objs t)) _ _ _ _ _ _ _).
    - intros x t' H p Hp. cbn in H. injection H as <-. destruct Hp.
    - intros f args HF t' H p Hp.
      cbn [trans_x] in H.
      case_ta H E; try discriminate H.
      simpl in H. injection H as <-.
      cbn [term_objs] in Hp |- *.
      revert a Hp E.
      induction HF as [|b l Hb HF' IH]; intros a Hp E.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E.
        case_ta E E1; try (simpl in E; discriminate E).
        simpl in E.
        case_ta E E2; try (simpl in E; discriminate E).
        simpl in E. injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ E1 p Hp) | exact (Hb _ (eq_sym E1) p Hp)].
        * right. first [exact (IH _ Hp E2) | exact (IH _ Hp (eq_sym E2))].
    - intros a arg IH t' H p Hp. cbn in H.
      destruct (talg_nf Fk_eq_dec Gen_eq_dec T arg); [|discriminate H].
      injection H as <-. destruct Hp.
    - intros k arg IH t' H p Hp. cbn in H. discriminate H.
    - intros g t' H p Hp. cbn in H. discriminate H.
    - intros s t' H p Hp. cbn in H. injection H as <-. destruct Hp.
    - intros o ty t' H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.
End TX.

Section ACC.
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable acc : Obj * Ty -> Prop.

  Lemma trans_eq_acc (l r : term V Ty Sym Fk Att Gen Sk Obj) k :
    (forall l', trans_x Fk_eq_dec Gen_eq_dec T l = ta_ok l' ->
       forall p, In p (term_objs l') -> acc p) ->
    (forall r', trans_x Fk_eq_dec Gen_eq_dec T r = ta_ok r' ->
       forall p, In p (term_objs r') -> acc p) ->
    trans_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec T l r = ta_ok k ->
    forall a b, In (a, b) k -> forall p, In p (term_objs a) \/ In p (term_objs b) -> acc p.
  Proof.
    intros Hl Hr Hk a b Hin p Hp. unfold trans_eq in Hk.
    case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
    simpl in Hk.
    case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
    simpl in Hk.
    case_if Hk Eb.
    - simpl in Hk. injection Hk as <-. contradiction.
    - simpl in Hk. injection Hk as <-. simpl in Hin.
      destruct Hin as [Heq | []]. injection Heq as <- <-.
      destruct Hp as [Hp|Hp].
      + exact (Hl _ (eq_sym HE1) _ Hp).
      + exact (Hr _ (eq_sym HE2) _ Hp).
  Qed.

  Lemma col_eqs_acc : forall es k,
    (forall e, In e es -> ceq_ctx e = [] ->
       forall p, In p (term_objs (ceq_lhs e)) \/ In p (term_objs (ceq_rhs e)) -> acc p) ->
    talg_col_eqs V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
    forall a b, In (a, b) k -> forall p, In p (term_objs a) \/ In p (term_objs b) -> acc p.
  Proof.
    intros es. induction es as [|e es IH]; intros k He Hk a b Hin p Hp; simpl in Hk.
    - injection Hk as <-. contradiction.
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
             ++ refine (trans_eq_acc (ceq_lhs e) (ceq_rhs e) _ _ _ (eq_sym HE1) _ _ Hin _ Hp).
                { intros l' E q Hq. apply (He e (or_introl eq_refl) (eq_sym Ec)). left.
                  exact (tx_objs _ _ _ _ _ _ _ _ _ _ _ _ _ _ E q Hq). }
                { intros l' E q Hq. apply (He e (or_introl eq_refl) (eq_sym Ec)). right.
                  exact (tx_objs _ _ _ _ _ _ _ _ _ _ _ _ _ _ E q Hq). }
             ++ exact (IH _ (fun e' H' => He e' (or_intror H')) (eq_sym HE2) _ _ Hin _ Hp).
          -- simpl in Hk. exact (IH _ (fun e' H' => He e' (or_intror H')) Hk _ _ Hin _ Hp).
        * simpl in Hk. inversion Hk.
      + simpl in Hk. exact (IH _ (fun e' H' => He e' (or_intror H')) Hk _ _ Hin _ Hp).
  Qed.
End ACC.

Section TX2.
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls.
  Variable ctxe : list (V * En).

  (* A schema term of a type sort, a variable replaced, translated: only
     literals of the term remain. *)
  Lemma tx2 : forall (t : sch_term V Ty Sym Fk Att Obj),
    forall ty, has_sort obj_test D [] ctxe t (s_ty ty) ->
    forall w (q : term V Ty Sym Fk Att Gen Sk Obj) t',
    trans_x Fk_eq_dec Gen_eq_dec T
      (subst1 V_eq_dec w q (col_sch_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok t' ->
    forall p, In p (term_objs t') -> In p (term_objs t).
  Proof.
    refine (term_induction_proof V Ty Sym Fk Att Empty_set Empty_set Obj
      (fun t => forall ty, has_sort obj_test D [] ctxe t (s_ty ty) ->
        forall w (q : term V Ty Sym Fk Att Gen Sk Obj) t',
        trans_x Fk_eq_dec Gen_eq_dec T
          (subst1 V_eq_dec w q (col_sch_lift (Gen := Gen) (Sk := Sk) t)) = ta_ok t' ->
        forall p, In p (term_objs t') -> In p (term_objs t)) _ _ _ _ _ _ _).
    - intros x ty Hs. inversion Hs; subst.
      match goal with H : maps_to _ _ _ |- _ => destruct H as (l1 & l2 & Hm & _) end.
      destruct l1; discriminate Hm.
    - intros f args HF ty Hs w q t' H p Hp.
      inversion Hs; subst.
      match goal with H : Forall2 _ _ _ |- _ => rename H into H2 end.
      cbn [col_sch_lift subst1 trans_x] in H.
      case_ta H E; try discriminate H.
      simpl in H. injection H as <-.
      cbn [term_objs] in Hp |- *.
      clear - HF H2 Hp E.
      revert dom a Hp E H2.
      induction HF as [|b l Hb HF' IH]; intros dom a Hp E H2.
      + simpl in E. injection E as ->. destruct Hp.
      + simpl in E.
        inversion H2 as [|? ? ? ? Hh Hr]; subst.
        case_ta E E1; try (simpl in E; discriminate E).
        simpl in E.
        case_ta E E2; try (simpl in E; discriminate E).
        simpl in E. injection E as ->.
        cbn [flat_map] in Hp |- *. apply in_app_or in Hp as [Hp|Hp]; apply in_or_app.
        * left. first [exact (Hb _ Hh _ _ _ E1 p Hp) | exact (Hb _ Hh _ _ _ (eq_sym E1) p Hp)].
        * right. first [exact (IH _ _ Hp E2 Hr) | exact (IH _ _ Hp (eq_sym E2) Hr)].
    - intros a arg IH ty Hs w q t' H p Hp.
      cbn [col_sch_lift subst1 trans_x] in H.
      destruct (talg_nf Fk_eq_dec Gen_eq_dec T _); [|discriminate H].
      injection H as <-. destruct Hp.
    - intros k arg IH ty Hs. inversion Hs.
    - intros g. destruct g.
    - intros s. destruct s.
    - intros o ty0 ty Hs w q t' H p Hp. cbn in H. injection H as <-. exact Hp.
  Qed.
End TX2.

Section ACC2.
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
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable acc : Obj * Ty -> Prop.

  Definition lit_okl (e : sch_eq V Ty En Sym Fk Att Obj) : Prop :=
    forall q l', trans_x Fk_eq_dec Gen_eq_dec T
        (subst1 V_eq_dec (sch_eq_var e) q (col_sch_lift (sch_eq_lhs e))) = ta_ok l' ->
      forall p, In p (term_objs l') -> acc p.
  Definition lit_okr (e : sch_eq V Ty En Sym Fk Att Obj) : Prop :=
    forall q l', trans_x Fk_eq_dec Gen_eq_dec T
        (subst1 V_eq_dec (sch_eq_var e) q (col_sch_lift (sch_eq_rhs e))) = ta_ok l' ->
      forall p, In p (term_objs l') -> acc p.

  Lemma sch_eq_acc (e : sch_eq V Ty En Sym Fk Att Obj) :
    lit_okl e -> lit_okr e -> forall k,
    talg_sch_eq V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T e = ta_ok k ->
    forall a b, In (a, b) k -> forall p, In p (term_objs a) \/ In p (term_objs b) -> acc p.
  Proof.
    intros H1 H2. unfold talg_sch_eq.
    generalize (sat_en En_eq_dec T (sch_eq_en e)) as xs.
    intro xs. induction xs as [|x xs IH]; intros k Hk a b Hin p Hp; simpl in Hk.
    - injection Hk as <-. contradiction.
    - remember (sat_repr T x) as Rq eqn:Eq in Hk; destruct Rq as [q|].
      + simpl in Hk.
        case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk.
        case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk. injection Hk as <-.
        apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        * exact (trans_eq_acc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T acc _ _ _
            (fun l' E => H1 q l' E) (fun l' E => H2 q l' E) (eq_sym HE1) _ _ Hin _ Hp).
        * exact (IH _ (eq_sym HE2) _ _ Hin _ Hp).
      + simpl in Hk. inversion Hk.
  Qed.

  Lemma sch_eqs_acc : forall es k,
    (forall e, In e es -> sch_side_is_entity (sch_eq_lhs e) = false -> lit_okl e /\ lit_okr e) ->
    talg_sch_eqs V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec T es = ta_ok k ->
    forall a b, In (a, b) k -> forall p, In p (term_objs a) \/ In p (term_objs b) -> acc p.
  Proof.
    intros es. induction es as [|e es IH]; intros k He Hk a b Hin p Hp; simpl in Hk.
    - injection Hk as <-. contradiction.
    - remember (sch_side_is_entity (sch_eq_lhs e)) as Rs eqn:Es in Hk; destruct Rs.
      + simpl in Hk. exact (IH _ (fun e' H' => He e' (or_intror H')) Hk _ _ Hin _ Hp).
      + simpl in Hk.
        case_ta Hk HE1; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk.
        case_ta Hk HE2; try (simpl in Hk; solve [inversion Hk]).
        simpl in Hk. injection Hk as <-.
        apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        * destruct (He e (or_introl eq_refl) (eq_sym Es)) as [H1 H2].
          exact (sch_eq_acc e H1 H2 _ (eq_sym HE1) _ _ Hin _ Hp).
        * exact (IH _ (fun e' H' => He e' (or_intror H')) (eq_sym HE2) _ _ Hin _ Hp).
  Qed.

  Lemma talg_of_acc (sc : schema V Ty En Sym Fk Att Obj)
      (C : collage V Ty En Sym Fk Att Gen Sk Obj) A :
    (forall e, In e (col_eqs C) -> ceq_ctx e = [] ->
       forall p, In p (term_objs (ceq_lhs e)) \/ In p (term_objs (ceq_rhs e)) -> acc p) ->
    (forall e, In e (sch_eqs sc) -> sch_side_is_entity (sch_eq_lhs e) = false ->
       lit_okl e /\ lit_okr e) ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec sc C T = ta_ok A ->
    forall a b, In (a, b) (talg_eqs A) ->
      forall p, In p (term_objs a) \/ In p (term_objs b) -> acc p.
  Proof.
    intros H1 H2 HA a b Hin p Hp.
    unfold talg_of in HA.
    case_ta HA HE1; try (simpl in HA; solve [inversion HA]).
    simpl in HA.
    case_ta HA HE2; try (simpl in HA; solve [inversion HA]).
    simpl in HA. injection HA as <-.
    cbn in Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - exact (col_eqs_acc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T acc _ _ H1 (eq_sym HE1) _ _ Hin _ Hp).
    - exact (sch_eqs_acc _ _ H2 (eq_sym HE2) _ _ Hin _ Hp).
  Qed.
End ACC2.

From CqlCoq Require Spec.base_typeside Proofs.delta_inst_provable.
Import Spec.base_typeside_check Spec.base_schema_check Spec.base_instance_check.

Lemma ts_objs_lift {V Ty Sym Fk Att Gen Sk Obj : Type} (t : Spec.base_typeside.ts_term V Ty Sym Obj) :
  term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t) = term_objs t.
Proof.
  revert t.
  refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
    (fun t => term_objs (col_ts_lift (Fk := Fk) (Att := Att) (Gen := Gen) (Sk := Sk) t)
      = term_objs t) _ _ _ _ _ _ _); intros; cbn; try reflexivity.
  - induction H as [|a l Ha _ IH]; [reflexivity|].
    cbn. rewrite Ha, IH. reflexivity.
  - destruct a. - destruct k. - destruct g. - destruct s.
Qed.

Section Lits.
  Variables V Ty En Sym Fk Att Obj Cls : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Definition accd (sorts : list Ty) (p : Obj * Ty) : Prop :=
    Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p = true.

  Lemma ts_lits (Ts : Spec.base_typeside.typeside V Ty Sym Obj) :
    ts_wf java_tys obj_test Ts ->
    forall e, In e (Spec.base_typeside.ts_eqs Ts) ->
    forall p, In p (term_objs (Spec.base_typeside.ts_eq_lhs e))
           \/ In p (term_objs (Spec.base_typeside.ts_eq_rhs e)) ->
      accd (sig_sorts (Spec.base_typeside.ts_sig Ts)) p.
  Proof.
    intros [_ Hw] e He p Hp. destruct (Hw e He) as (_ & _ & ty & H1 & H2).
    destruct Hp as [Hp|Hp].
    - exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H1 p Hp).
    - exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H2 p Hp).
  Qed.

  Lemma sch_lits (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) :
    sch_wf java_tys obj_test S ->
    forall e, In e (Spec.base_schema.sch_eqs S) ->
    forall p, In p (term_objs (Spec.base_schema.sch_eq_lhs e))
           \/ In p (term_objs (Spec.base_schema.sch_eq_rhs e)) ->
      accd (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))) p.
  Proof.
    intros Hw e He p Hp. destruct Hw as (_ & _ & _ & _ & _ & Hw).
    destruct (Hw e He) as (_ & s & H1 & H2).
    destruct Hp as [Hp|Hp].
    - exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H1 p Hp).
    - exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H2 p Hp).
  Qed.

  Lemma inst_lits {Gen Sk : Type}
      (X : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    inst_wf java_tys obj_test X ->
    forall e, In e (Spec.base_instance.inst_eqs X) ->
    forall p, In p (term_objs (Spec.base_instance.ieq_lhs e))
           \/ In p (term_objs (Spec.base_instance.ieq_rhs e)) ->
      accd (sig_sorts (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch X)))) p.
  Proof.
    intros Hw e He p Hp. destruct Hw as (_ & _ & _ & _ & Hw).
    destruct (Hw e He) as (s & H1 & H2).
    destruct Hp as [Hp|Hp].
    - exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H1 p Hp).
    - exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H2 p Hp).
  Qed.
End Lits.

Section Lits2.
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Lemma col_lits (X : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    sch_wf java_tys obj_test (Spec.base_instance.inst_sch X) ->
    inst_wf java_tys obj_test X ->
    forall e, In e (col_eqs (inst_collage X)) ->
    forall p, In p (term_objs (ceq_lhs e)) \/ In p (term_objs (ceq_rhs e)) ->
      accd Ty Obj Cls Ty_eq_dec java_tys obj_test
        (sig_sorts (Spec.base_typeside.ts_sig
          (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch X)))) p.
  Proof.
    intros Hs Hi e He p Hp.
    unfold inst_collage, sch_collage in He. cbn [col_eqs] in He.
    apply in_app_or in He as [He|He].
    - apply in_app_or in He as [He|He].
      + apply in_map_iff in He as [e0 [<- He]].
        unfold sch_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
        rewrite !Proofs.delta_inst_provable.lift_objs in Hp.
        exact (sch_lits V Ty En Sym Fk Att Obj Cls Ty_eq_dec java_tys obj_test _ Hs e0 He p Hp).
      + apply in_map_iff in He as [e0 [<- He]].
        unfold ts_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
        rewrite !ts_objs_lift in Hp.
        exact (ts_lits V Ty Sym Obj Cls Ty_eq_dec java_tys obj_test _ (proj1 Hs) e0 He p Hp).
    - apply in_map_iff in He as [e0 [<- He]].
      unfold inst_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      exact (inst_lits V Ty En Sym Fk Att Obj Cls Ty_eq_dec java_tys obj_test _ Hi e0 He p Hp).
  Qed.

  Lemma incl_of_acc (X : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) :
    (forall e, In e (col_eqs (inst_collage X)) ->
     forall p, In p (term_objs (ceq_lhs e)) \/ In p (term_objs (ceq_rhs e)) ->
       accd Ty Obj Cls Ty_eq_dec java_tys obj_test
         (sig_sorts (col_sig (inst_collage X))) p) ->
    incl (Spec.base_inst_model_sound.ims_col_values X)
      (eil_pres_values java_tys obj_test Ty_eq_dec X).
  Proof.
    intros H p Hp. unfold Spec.base_inst_model_sound.ims_col_values in Hp.
    apply in_flat_map in Hp as [e [He Hpe]].
    unfold eil_pres_values, Spec.pi_universal.pu_term_values.
    apply filter_In. split.
    - apply in_flat_map.
      apply in_app_or in Hpe as [Hpe|Hpe].
      + exists (ceq_lhs e). split; [|exact Hpe].
        apply in_flat_map. exists e. split; [exact He|]. simpl. auto.
      + exists (ceq_rhs e). split; [|exact Hpe].
        apply in_flat_map. exists e. split; [exact He|]. simpl. auto.
    - apply (H e He p). apply in_app_or in Hpe as [Hpe|Hpe]; [left|right]; exact Hpe.
  Qed.
End Lits2.

(* A schema equation with a type-sorted left side: translated literals are accepted. *)
Lemma side_ty {V Ty En Sym Fk Att Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls)
    (ctxt : list (V * Ty)) (ctxe : list (V * En))
    (t : sch_term V Ty Sym Fk Att Obj) s :
  has_sort obj_test D ctxt ctxe t s -> sch_side_is_entity t = false ->
  exists ty, s = s_ty ty.
Proof.
  intros Hs Hf. destruct t as [x|f args|a arg|k arg|g|g|o ty].
  - discriminate Hf.
  - inversion Hs; subst. eexists; reflexivity.
  - inversion Hs; subst. eexists; reflexivity.
  - discriminate Hf.
  - destruct g.
  - destruct g.
  - inversion Hs; subst. eexists; reflexivity.
Qed.

From CqlCoq Require Proofs.eval_coeval_id_presents_one Proofs.eval_coeval_id_presents_two.
From CqlCoq Require Proofs.eval_coeval Proofs.eval_id_law_c3.

Section Main.
  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable T : sat_tables V Ty En Sym Fk Att Gen Sk Obj.

  Lemma sch_ok_wf (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) :
    sch_wf java_tys obj_test S ->
    forall e, In e (Spec.base_schema.sch_eqs S) ->
    sch_side_is_entity (Spec.base_schema.sch_eq_lhs e) = false ->
    lit_okl V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Fk_eq_dec Gen_eq_dec T
      (accd Ty Obj Cls Ty_eq_dec java_tys obj_test
         (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)))) e
    /\ lit_okr V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Fk_eq_dec Gen_eq_dec T
      (accd Ty Obj Cls Ty_eq_dec java_tys obj_test
         (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S)))) e.
  Proof.
    intros Hw e He Hf. destruct Hw as (_ & _ & _ & _ & _ & Hw).
    destruct (Hw e He) as (_ & s & H1 & H2).
    destruct (side_ty _ _ _ _ _ _ H1 Hf) as [ty ->].
    split.
    - intros q l' E p Hp.
      exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H1 p
        (tx2 V Ty En Sym Fk Att Gen Sk Obj Cls V_eq_dec Fk_eq_dec Gen_eq_dec T
          obj_test _ _ _ ty H1 _ _ _ E p Hp)).
    - intros q l' E p Hp.
      exact (ll_acc obj_test Ty_eq_dec _ _ _ _ _ H2 p
        (tx2 V Ty En Sym Fk Att Gen Sk Obj Cls V_eq_dec Fk_eq_dec Gen_eq_dec T
          obj_test _ _ _ ty H2 _ _ _ E p Hp)).
  Qed.

  Lemma sch_col_lits (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj) :
    sch_wf java_tys obj_test S ->
    forall e, In e (col_eqs (sch_collage (Gen := Gen) (Sk := Sk) S)) ->
    forall p, In p (term_objs (ceq_lhs e)) \/ In p (term_objs (ceq_rhs e)) ->
      accd Ty Obj Cls Ty_eq_dec java_tys obj_test
        (sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))) p.
  Proof.
    intros Hs e He p Hp.
    unfold sch_collage in He. cbn [col_eqs] in He.
    apply in_app_or in He as [He|He].
    - apply in_map_iff in He as [e0 [<- He]].
      unfold sch_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      rewrite !Proofs.delta_inst_provable.lift_objs in Hp.
      exact (sch_lits V Ty En Sym Fk Att Obj Cls Ty_eq_dec java_tys obj_test _ Hs e0 He p Hp).
    - apply in_map_iff in He as [e0 [<- He]].
      unfold ts_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      rewrite !ts_objs_lift in Hp.
      exact (ts_lits V Ty Sym Obj Cls Ty_eq_dec java_tys obj_test _ (proj1 Hs) e0 He p Hp).
  Qed.
End Main.

Lemma c4_lits_proof : Proofs.eval_id_law_c4.c4_lits.
Proof.
  unfold Proofs.eval_id_law_c4.c4_lits. cbv zeta.
  intros TE IM OK OV NM RT OX V Ty Sym En Fk Att Gen Sk Obj
    TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec
    V_eq_dec Ty_eq_dec Sym_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec Cls java_tys obj_test v IJ dJ fuelJ JT JA
    o d fuel order reduction require fast XJ XQ out
    HwfS HwfI HJ HT HA Hcv Hd.
  pose proof (Proofs.eval_coeval.coeval_tables_ok_iff_proof TE IM OK OV NM RT OX
    V Ty Sym En Fk Att En Fk Att Gen Sk Obj TE_eq_dec IM_eq_dec OK_eq_dec
    OV_eq_dec NM_eq_dec RT_eq_dec OX_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec
    En_eq_dec Fk_eq_dec Att_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec
    Obj_eq_dec o d fuel order reduction require fast XJ XQ (inst_sch IJ) JT JA
    (Spec.eval_query_id.query_id v (inst_sch IJ)) out) as Hok.
  cbv zeta in Hok.
  destruct (proj1 Hok Hcv) as (P & C & T & A & R & Hout & HCHK & _).
  clear Hok.
  unfold Spec.eval_coeval_check.coeval_checked in HCHK.
  repeat match type of HCHK with
    | context [if ?b then _ else _] => destruct b; try discriminate HCHK
    end.
  injection HCHK as HP.
  subst out. cbn [Spec.eval_coeval.cv_out_pres Spec.eval_coeval.cv_out_tables] in *.
  pose proof (Proofs.eval_coeval_id_presents_two.idp_sch _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ HP) as Hsch.
  assert (Hta : forall a b, In (a, b) (talg_eqs JA) ->
    forall p, In p (term_objs a) \/ In p (term_objs b) ->
      accd Ty Obj Cls Ty_eq_dec java_tys obj_test
        (sig_sorts (Spec.base_typeside.ts_sig
          (Spec.base_schema.sch_ts (inst_sch IJ)))) p).
  { exact (talg_of_acc _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec JT _ _ _ _
      (fun e He _ p Hp => col_lits V Ty En Sym Fk Att Gen Sk Obj Cls Ty_eq_dec
         java_tys obj_test IJ HwfS HwfI e He p Hp)
      (sch_ok_wf V Ty En Sym Fk Att Gen Sk Obj Cls V_eq_dec Ty_eq_dec Fk_eq_dec
         Gen_eq_dec java_tys obj_test JT (inst_sch IJ) HwfS) HA). }
  unfold eil_shared_values. split.
  - intros p Hp. apply in_or_app. left.
    revert p Hp. apply incl_of_acc.
    intros e He p Hp.
    unfold inst_collage, sch_collage in He. simpl in He.
    apply in_app_or in He as [He|He].
    + apply in_map_iff in He as [e0 [<- He]].
      unfold ts_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      rewrite !ts_objs_lift in Hp.
      exact (ts_lits V Ty Sym Obj Cls Ty_eq_dec java_tys obj_test _ (proj1 HwfS) e0 He p Hp).
    + apply in_map_iff in He as [e0 [<- He]].
      apply in_map_iff in He as [[a b] [<- He]].
      exact (Hta a b He p Hp).
  - intros p Hp. apply in_or_app. right.
    revert p Hp. apply incl_of_acc.
    intros e He p Hp.
    assert (Hs : sig_sorts (col_sig (inst_collage P))
      = sig_sorts (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (inst_sch IJ)))).
    { change (sig_sorts (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts (inst_sch P))) = sig_sorts (Spec.base_typeside.ts_sig
        (Spec.base_schema.sch_ts (inst_sch IJ)))).
      rewrite Hsch. reflexivity. }
    rewrite Hs.
    unfold inst_collage in He. cbn [col_eqs] in He.
    apply in_app_or in He as [He|He].
    + assert (HwfP : sch_wf java_tys obj_test (inst_sch P)) by (rewrite Hsch; exact HwfS).
      pose proof (sch_col_lits _ _ _ _ _ _ _ _ _ _ Ty_eq_dec java_tys obj_test
        (inst_sch P) HwfP e He p Hp) as H0.
      rewrite Hsch in H0. exact H0.
    + apply in_map_iff in He as [e0 [<- He]].
      unfold inst_eq_to_col in Hp. cbn [ceq_lhs ceq_rhs] in Hp.
      destruct (Proofs.eval_coeval_id_presents_two.idp_eqs_in _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ HP e0 He)
        as [Ht|[(t & j & k & t2 & j' & _ & _ & _ & ->)|(t & j & a & _ & _ & _ & ->)]].
      * unfold Spec.eval_coeval_pres.ce_talg_eqs in Ht.
        apply in_flat_map in Ht as [[u w] [Huw He']].
        unfold Spec.eval_coeval_pres.ce_eq_if in He'.
        match type of He' with In _ (if ?b then _ else _) => destruct b end;
          [destruct He'|].
        destruct He' as [<-|[]].
        cbn [ieq_lhs ieq_rhs] in Hp.
        rewrite !Proofs.eval_coeval_id_presents_one.objs_ce_up in Hp.
        exact (Hta u w Huw p Hp).
      * cbn in Hp. destruct Hp as [[]|[]].
      * cbn in Hp. destruct Hp as [[]|[]].
Qed.

Print Assumptions c4_lits_proof.
