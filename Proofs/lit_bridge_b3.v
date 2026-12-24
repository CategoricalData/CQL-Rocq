(* Helper file for piece lit-bridge, part B3.

   All seven are proved:
   lit_provable_refl_proof, _sym_proof, _trans_proof, _well_sorted_proof,
   _cong_sym_proof, _cong_att_proof, _cong_fk_proof; no admits, no axioms.
   Method: lb3_prov_mono (provable monotone under lookup extension lb3_ext, by
   lb3_pv_mut), lb3_ext_incl (with_lits L1 -> with_lits L2 when incl L1 L2;
   a literal entry is determined by its head), lb3_wl_mono / lb3_wl_sort_mono,
   lb3_wl_args (Forall2 of lit_provable -> one list, provable_args),
   lb3_*_transfer (argument sorts agree by provable_well_sorted). *)

From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.sigma_pointwise.
From CqlCoq Require Spec.lit_bridge.
From CqlCoq Require Proofs.base_decide_sound.

(* Constructors of term and head take the carriers as explicit leading
   arguments; these notations fill them in. *)
Abbreviation tvar := (@Spec.base_term.t_var _ _ _ _ _ _ _ _).
Abbreviation tsym := (@Spec.base_term.t_sym _ _ _ _ _ _ _ _).
Abbreviation tatt := (@Spec.base_term.t_att _ _ _ _ _ _ _ _).
Abbreviation tfk := (@Spec.base_term.t_fk _ _ _ _ _ _ _ _).
Abbreviation tgen := (@Spec.base_term.t_gen _ _ _ _ _ _ _ _).
Abbreviation tsk := (@Spec.base_term.t_sk _ _ _ _ _ _ _ _).
Abbreviation tobj := (@Spec.base_term.t_obj _ _ _ _ _ _ _ _).
Abbreviation hsym := (@Spec.base_term.h_sym _ _ _ _ _ _ _).
Abbreviation hatt := (@Spec.base_term.h_att _ _ _ _ _ _ _).
Abbreviation hfk := (@Spec.base_term.h_fk _ _ _ _ _ _ _).
Abbreviation hgen := (@Spec.base_term.h_gen _ _ _ _ _ _ _).
Abbreviation hsk := (@Spec.base_term.h_sk _ _ _ _ _ _ _).
Abbreviation hobj := (@Spec.base_term.h_obj _ _ _ _ _ _ _).

(* Scheme for the mutual induction on provable / provable_args. *)
Scheme lb3_pv_mut := Induction for Spec.base_decide_sound.provable Sort Prop
  with lb3_pa_mut := Induction for Spec.base_decide_sound.provable_args Sort Prop.

(* Term induction with a Forall over argument lists (copied from
   Proofs/prov_eq_transform_cong.v, term_ind'). *)
Fixpoint lb3_term_ind {V Ty Sym Fk Att Gen Sk Obj : Type}
    (P : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj -> Prop)
    (Hvar : forall x, P (tvar x))
    (Hsym : forall f args, Forall P args -> P (tsym f args))
    (Hatt : forall a u, P u -> P (tatt a u))
    (Hfk : forall k u, P u -> P (tfk k u))
    (Hgen : forall g, P (tgen g))
    (Hsk : forall s, P (tsk s))
    (Hobj : forall o ty, P (tobj o ty))
    (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj) {struct t} : P t :=
  match t with
  | tvar x => Hvar x
  | tsym f args =>
      Hsym f args
        ((fix go (l : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
              {struct l} : Forall P l :=
          match l with
          | [] => Forall_nil P
          | u :: l' => Forall_cons u
              (lb3_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u) (go l')
          end) args)
  | tatt a u =>
      Hatt a u (lb3_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u)
  | tfk k u =>
      Hfk k u (lb3_term_ind P Hvar Hsym Hatt Hfk Hgen Hsk Hobj u)
  | tgen g => Hgen g
  | tsk s => Hsk s
  | tobj o ty => Hobj o ty
  end.

Section B3.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation SL := (@Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation HDEQ := (@Spec.base_decide_cong.head_eqb _ _ _ _ _ _ _ Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation SE := (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj *
    (list (Ty + En) * (Ty + En)))%type.

  (* Lookup extension: every entry S finds first, T finds the same. *)
  Definition lb3_ext (S T : list SE) : Prop :=
    forall h e, SL h S = Some e -> SL h T = Some e.

  Lemma lb3_ext_app (S X : list SE) : lb3_ext S (S ++ X).
  Proof.
    unfold lb3_ext. induction S as [|[h' e'] S IH]; intros h e H; simpl in *.
    - discriminate.
    - destruct (HDEQ h h') eqn:Eq.
      + exact H.
      + apply IH. exact H.
  Qed.

  (* Argument-list check of a symbol application. *)
  Fixpoint lb3_args (S : list SE) c (ts : list tm) (ss : list (Ty + En)) : bool :=
    match ts, ss with
    | [], [] => true
    | u :: ts', s :: ss' =>
        match KS S c u with
        | Some s' => Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s' && lb3_args S c ts' ss'
        | None => false
        end
    | _, _ => false
    end.

  Lemma lb3_KS_sym (S : list SE) c f args :
    KS S c (tsym f args) =
    match SL (hsym f) S with
    | Some (ss, r) => if lb3_args S c args ss then Some r else None
    | None => None
    end.
  Proof.
    cbn [Spec.base_decide_cong.kb_sort].
    destruct (SL (hsym f) S) as [[ss r]|]; [|reflexivity].
    assert (Hargs : forall (ts : list tm) (ss0 : list (Ty + En)),
      (fix args_ok (ts : list tm) (ss : list (Ty + En)) {struct ts} : bool :=
        match ts, ss with
        | [], [] => true
        | u :: ts', s :: ss' =>
            match KS S c u with
            | Some s' => Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s' && args_ok ts' ss'
            | None => false
            end
        | _, _ => false
        end) ts ss0 = lb3_args S c ts ss0).
    { induction ts as [|u ts IHts]; intros [|s ss0]; cbn [lb3_args]; try reflexivity.
      destruct (KS S c u) as [s'|]; [|reflexivity].
      rewrite <- IHts. reflexivity. }
    rewrite Hargs. reflexivity.
  Qed.

  Lemma lb3_KS_att (S : list SE) c a u :
    KS S c (tatt a u) =
    match SL (hatt a) S with
    | Some ([s], r) =>
        match KS S c u with
        | Some s' => if Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s' then Some r else None
        | None => None
        end
    | _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma lb3_KS_fk (S : list SE) c k u :
    KS S c (tfk k u) =
    match SL (hfk k) S with
    | Some ([s], r) =>
        match KS S c u with
        | Some s' => if Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s' then Some r else None
        | None => None
        end
    | _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma lb3_KS_gen (S : list SE) c g :
    KS S c (tgen g) =
    match SL (hgen g) S with
    | Some ([], r) => Some r
    | _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma lb3_KS_sk (S : list SE) c sk0 :
    KS S c (tsk sk0) =
    match SL (hsk sk0) S with
    | Some ([], r) => Some r
    | _ => None
    end.
  Proof. reflexivity. Qed.

  Lemma lb3_KS_obj (S : list SE) c o ty :
    KS S c (tobj o ty) =
    match SL (hobj o ty) S with
    | Some ([], r) => Some r
    | _ => None
    end.
  Proof. reflexivity. Qed.

  Definition lb3_mono_P (t : tm) : Prop :=
    forall (S T : list SE) c s, lb3_ext S T -> KS S c t = Some s -> KS T c t = Some s.

  Lemma lb3_args_mono (args : list tm) :
    Forall lb3_mono_P args ->
    forall (ss : list (Ty + En)) (S T : list SE) c,
      lb3_ext S T -> lb3_args S c args ss = true -> lb3_args T c args ss = true.
  Proof.
    induction args as [|u args IH]; intros HF ss S T c HE Ha.
    - destruct ss; simpl in *; [reflexivity | discriminate].
    - inversion HF as [|? ? Hu HF']; subst.
      destruct ss as [|s ss]; simpl in Ha |- *; [discriminate|].
      destruct (KS S c u) as [s'|] eqn:Eu; [|discriminate].
      rewrite (Hu S T c s' HE Eu).
      apply andb_true_iff in Ha as [Es Ha].
      apply andb_true_iff. split; [exact Es|].
      apply (IH HF' ss S T c HE Ha).
  Qed.

  Lemma lb3_KS_mono (t : tm) : lb3_mono_P t.
  Proof.
    induction t as [x|f args Hargs|a u IHu|k u IHu|g|sk0|o ty] using lb3_term_ind; unfold lb3_mono_P; intros S T c sr HE Hs.
    - exact Hs.
    - rewrite lb3_KS_sym in Hs |- *.
      destruct (SL (hsym f) S) as [[ss r]|] eqn:E; [|discriminate].
      rewrite (HE _ _ E).
      destruct (lb3_args S c args ss) eqn:A; simpl in Hs; [|discriminate].
      rewrite (lb3_args_mono args Hargs ss S T c HE A). exact Hs.
    - rewrite lb3_KS_att in Hs |- *.
      destruct (SL (hatt a) S) as [[ss r]|] eqn:E; [|discriminate].
      rewrite (HE _ _ E).
      destruct ss as [|s0 [|s1 ss']]; simpl in Hs |- *; try discriminate.
      revert Hs. destruct (KS S c u) as [s'|] eqn:Eu; intro Hs.
      + rewrite (IHu S T c s' HE Eu). simpl in Hs |- *. exact Hs.
      + simpl in Hs. discriminate.
    - rewrite lb3_KS_fk in Hs |- *.
      destruct (SL (hfk k) S) as [[ss r]|] eqn:E; [|discriminate].
      rewrite (HE _ _ E).
      destruct ss as [|s0 [|s1 ss']]; simpl in Hs |- *; try discriminate.
      revert Hs. destruct (KS S c u) as [s'|] eqn:Eu; intro Hs.
      + rewrite (IHu S T c s' HE Eu). simpl in Hs |- *. exact Hs.
      + simpl in Hs. discriminate.
    - rewrite lb3_KS_gen in Hs |- *.
      destruct (SL (hgen g) S) as [[ss r]|] eqn:E; [|discriminate].
      rewrite (HE _ _ E).
      destruct ss; simpl in *; [exact Hs | discriminate].
    - rewrite lb3_KS_sk in Hs |- *.
      destruct (SL (hsk sk0) S) as [[ss r]|] eqn:E; [|discriminate].
      rewrite (HE _ _ E).
      destruct ss; simpl in *; [exact Hs | discriminate].
    - rewrite lb3_KS_obj in Hs |- *.
      destruct (SL (hobj o ty) S) as [[ss r]|] eqn:E; [|discriminate].
      rewrite (HE _ _ E).
      destruct ss; simpl in *; [exact Hs | discriminate].
  Qed.

End B3.


Section B3b.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation KS := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation SL := (@Spec.base_decide_cong.sym_lookup _ _ _ _ _ _ _ _ Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation SE := (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj *
    (list (Ty + En) * (Ty + En)))%type.
  Local Abbreviation KT := (Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation PV := (Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation PVA := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Local Abbreviation EXT := (@lb3_ext Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Definition lb3_lent (L : list (Obj * Ty)) : list SE :=
    map (fun p : Obj * Ty =>
      (hobj (fst p) (snd p), (@nil (Ty + En), @inl Ty En (snd p)))) L.

  Lemma lb3_sl_app h (S R : list SE) :
    SL h (S ++ R) = match SL h S with Some e => Some e | None => SL h R end.
  Proof.
    induction S as [|[h' e'] S IH]; cbn.
    - reflexivity.
    - destruct (Spec.base_decide_cong.head_eqb _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h h');
        [reflexivity | exact IH].
  Qed.

  Lemma lb3_sl_lent_some h L e :
    SL h (lb3_lent L) = Some e ->
    exists o ty, h = hobj o ty /\ In (o, ty) L /\ e = ([], inl ty).
  Proof.
    induction L as [|[o ty] L IH]; cbn; intro H.
    - discriminate H.
    - destruct (Spec.base_decide_cong.head_eqb _ _ _ _ _ _ _ Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec h
        (hobj o ty)) eqn:E.
      + injection H as <-.
        destruct h; try discriminate E.
        cbn in E.
        destruct (Ty_eq_dec ty0 ty) as [e1|]; [|discriminate E].
        destruct (Obj_eq_dec o0 o) as [e2|]; [|discriminate E].
        subst. exists o, ty. split; [reflexivity|]. split; [left; reflexivity|reflexivity].
      + destruct (IH H) as (o' & ty' & E1 & E2 & E3).
        exists o', ty'. split; [exact E1|]. split; [right; exact E2|exact E3].
  Qed.

  Lemma lb3_sl_lent_in o ty L :
    In (o, ty) L -> SL (hobj o ty) (lb3_lent L) = Some ([], inl ty).
  Proof.
    induction L as [|[o1 ty1] L IH]; cbn; intro H.
    - contradiction.
    - destruct (Ty_eq_dec ty ty1) as [e1|n1]; destruct (Obj_eq_dec o o1) as [e2|n2];
        cbn; try (subst; reflexivity);
        (apply IH; destruct H as [H|H]; [|exact H];
         injection H as <- <-; exfalso; first [exact (n1 eq_refl) | exact (n2 eq_refl)]).
  Qed.

  Lemma lb3_ext_incl (S : list SE) (L1 L2 : list (Obj * Ty)) :
    incl L1 L2 -> EXT (S ++ lb3_lent L1) (S ++ lb3_lent L2).
  Proof.
    intros Hi h e H.
    rewrite lb3_sl_app in H |- *.
    destruct (SL h S) as [e0|]; [exact H|].
    apply lb3_sl_lent_some in H as (o' & ty' & E & Hin & E3).
    subst h e.
    rewrite (lb3_sl_lent_in o' ty' L2 (Hi _ Hin)). reflexivity.
  Qed.

  Lemma lb3_KSm (t : tm) (S T : list SE) c s :
    EXT S T -> KS S c t = Some s -> KS T c t = Some s.
  Proof.
    intros HE Hs.
    exact (lb3_KS_mono _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec t S T c s HE Hs).
  Qed.

  Lemma lb3_prov_mono (th1 th2 : KT)
      (Htys : Spec.base_decide_free.kb_tys th1 = Spec.base_decide_free.kb_tys th2)
      (Heqs : Spec.base_decide_free.kb_eqs th1 = Spec.base_decide_free.kb_eqs th2)
      (Hext : EXT (Spec.base_decide_free.kb_syms th1) (Spec.base_decide_free.kb_syms th2))
      c t u :
    PV th1 c t u -> PV th2 c t u.
  Proof.
    assert (Hso : forall c t s, SO th1 c t = Some s -> SO th2 c t = Some s).
    { intros c0 t0 s0. unfold Spec.base_decide_sound.sort_of. apply lb3_KSm. exact Hext. }
    assert (Hdecl : forall c, Spec.base_decide_sound.ctx_declared th1 c ->
                              Spec.base_decide_sound.ctx_declared th2 c).
    { intros c0 H x s Hin. unfold Spec.base_decide_sound.ctx_declared in H.
      rewrite <- Htys. exact (H x s Hin). }
    intro H.
    revert c t u H.
    refine (lb3_pv_mut V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th1
      (fun c t u _ => PV th2 c t u) (fun c ts us _ => PVA th2 c ts us)
      _ _ _ _ _ _ _ _ _ _).
    - intros c0 t0 s0 Hd Hs. eapply Spec.base_decide_sound.pv_refl with (s := s0); [apply Hdecl; exact Hd | apply Hso; exact Hs].
    - intros c0 t0 t1 _ IH. apply Spec.base_decide_sound.pv_symm. exact IH.
    - intros c0 t0 t1 t2 _ IH1 _ IH2. eapply Spec.base_decide_sound.pv_trans; eauto.
    - intros c0 l r s0 Hin Hd Hl Hr.
      eapply Spec.base_decide_sound.pv_ax with (s := s0).
      + rewrite <- Heqs. exact Hin.
      + apply Hdecl. exact Hd.
      + apply Hso. exact Hl.
      + apply Hso. exact Hr.
    - intros c0 f ts us s0 Hd _ IH Hl Hr.
      eapply Spec.base_decide_sound.pv_sym with (s := s0).
      + apply Hdecl. exact Hd.
      + exact IH.
      + apply Hso. exact Hl.
      + apply Hso. exact Hr.
    - intros c0 a u0 u' s0 _ IH Hl Hr.
      eapply Spec.base_decide_sound.pv_att with (s := s0).
      + exact IH.
      + apply Hso. exact Hl.
      + apply Hso. exact Hr.
    - intros c0 k u0 u' s0 _ IH Hl Hr.
      eapply Spec.base_decide_sound.pv_fk with (s := s0).
      + exact IH.
      + apply Hso. exact Hl.
      + apply Hso. exact Hr.
    - intros gam theta t0 t1 sigma _ IH Hd Hm.
      eapply Spec.base_decide_sound.pv_subst.
      + exact IH.
      + apply Hdecl. exact Hd.
      + intros x s0 Hx. apply Hso. apply Hm. exact Hx.
    - intro c0. apply Spec.base_decide_sound.pa_nil.
    - intros c0 t0 u0 ts us _ IH1 _ IH2. apply Spec.base_decide_sound.pa_cons; assumption.
  Qed.

  Lemma lb3_wl_ext (th : KT) (L1 L2 : list (Obj * Ty)) :
    incl L1 L2 ->
    EXT (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L1))
        (Spec.base_decide_free.kb_syms (Spec.sigma_pointwise.with_lits th L2)).
  Proof. intro Hi. cbn. apply lb3_ext_incl. exact Hi. Qed.

  Lemma lb3_wl_mono (th : KT) (L1 L2 : list (Obj * Ty)) c t u :
    incl L1 L2 ->
    PV (Spec.sigma_pointwise.with_lits th L1) c t u ->
    PV (Spec.sigma_pointwise.with_lits th L2) c t u.
  Proof.
    intros Hi H.
    exact (lb3_prov_mono (Spec.sigma_pointwise.with_lits th L1)
      (Spec.sigma_pointwise.with_lits th L2) eq_refl eq_refl (lb3_wl_ext th L1 L2 Hi) c t u H).
  Qed.

  Lemma lb3_wl_sort_mono (th : KT) (L1 L2 : list (Obj * Ty)) c t s :
    incl L1 L2 ->
    SO (Spec.sigma_pointwise.with_lits th L1) c t = Some s ->
    SO (Spec.sigma_pointwise.with_lits th L2) c t = Some s.
  Proof.
    intros Hi H. unfold Spec.base_decide_sound.sort_of in *.
    exact (lb3_KSm t _ _ c s (lb3_wl_ext th L1 L2 Hi) H).
  Qed.

  Local Abbreviation KSsym := (@lb3_KS_sym V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation KSatt := (@lb3_KS_att V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation KSfk := (@lb3_KS_fk V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation ARGS := (@lb3_args V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation LPR := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).

  Lemma lb3_pa_mono (th : KT) (L1 L2 : list (Obj * Ty)) c ts us :
    incl L1 L2 ->
    PVA (Spec.sigma_pointwise.with_lits th L1) c ts us ->
    PVA (Spec.sigma_pointwise.with_lits th L2) c ts us.
  Proof.
    intros Hi. revert us.
    induction ts as [|t ts IH]; intros us H; inversion H; subst.
    - apply Spec.base_decide_sound.pa_nil.
    - apply Spec.base_decide_sound.pa_cons.
      + eapply lb3_wl_mono; eassumption.
      + apply IH. assumption.
  Qed.

  Lemma lb3_wl_args (th : KT) (lok : Obj * Ty -> Prop) c ts us :
    Forall2 (LPR th lok c) ts us ->
    exists L, Forall lok L /\ PVA (Spec.sigma_pointwise.with_lits th L) c ts us.
  Proof.
    intro H. induction H as [|t u ts us [L1 [H1 P1]] _ [L2 [H2 P2]]].
    - exists []. split; [constructor | apply Spec.base_decide_sound.pa_nil].
    - exists (L1 ++ L2). split; [apply Forall_app; split; assumption|].
      apply Spec.base_decide_sound.pa_cons.
      + eapply lb3_wl_mono; [|exact P1]. apply incl_appl, incl_refl.
      + eapply lb3_pa_mono; [|exact P2]. apply incl_appr, incl_refl.
  Qed.

  Lemma lb3_ws (th : KT) c t u :
    PV th c t u -> exists s,
      KS (Spec.base_decide_free.kb_syms th) c t = Some s /\
      KS (Spec.base_decide_free.kb_syms th) c u = Some s.
  Proof.
    intro H.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec th c t u H) as [_ [s [Hst Hsu]]].
    exists s. split; assumption.
  Qed.

  Lemma lb3_args_transfer (th : KT) c ts us :
    PVA th c ts us -> forall ss,
      ARGS (Spec.base_decide_free.kb_syms th) c ts ss = true ->
      ARGS (Spec.base_decide_free.kb_syms th) c us ss = true.
  Proof.
    revert us.
    induction ts as [|t ts IH]; intros us H ss Ha; inversion H as [|c' t' u0 ts' us0 Hp Hr]; subst.
    - exact Ha.
    - destruct ss as [|s0 ss]; [discriminate|].
      cbn [lb3_args] in Ha |- *.
      destruct (KS (Spec.base_decide_free.kb_syms th) c t) as [s'|] eqn:Et; [|discriminate].
      destruct (lb3_ws th c t u0 Hp) as [s2 [E1 E2]].
      rewrite Et in E1. injection E1 as <-.
      rewrite E2.
      apply andb_true_iff in Ha as [Hs Ha].
      apply andb_true_iff. split; [exact Hs|].
      apply (IH us0 Hr ss Ha).
  Qed.

  Lemma lb3_att_transfer (S : list SE) c a u u' s :
    KS S c (tatt a u) = Some s ->
    (forall s', KS S c u = Some s' -> KS S c u' = Some s') ->
    KS S c (tatt a u') = Some s.
  Proof.
    intros H Hy. rewrite KSatt in H |- *.
    destruct (SL (hatt a) S) as [[ss r]|]; [|discriminate].
    destruct ss as [|s0 [|s1 ss']]; try discriminate.
    destruct (KS S c u) as [s'|] eqn:Eu; [|discriminate].
    rewrite (Hy s' eq_refl). exact H.
  Qed.

  Lemma lb3_fk_transfer (S : list SE) c k u u' s :
    KS S c (tfk k u) = Some s ->
    (forall s', KS S c u = Some s' -> KS S c u' = Some s') ->
    KS S c (tfk k u') = Some s.
  Proof.
    intros H Hy. rewrite KSfk in H |- *.
    destruct (SL (hfk k) S) as [[ss r]|]; [|discriminate].
    destruct ss as [|s0 [|s1 ss']]; try discriminate.
    destruct (KS S c u) as [s'|] eqn:Eu; [|discriminate].
    rewrite (Hy s' eq_refl). exact H.
  Qed.

  Lemma lb3_sym_transfer (S : list SE) c f ts us s :
    KS S c (tsym f ts) = Some s ->
    (forall ss, ARGS S c ts ss = true -> ARGS S c us ss = true) ->
    KS S c (tsym f us) = Some s.
  Proof.
    intros H Hy. rewrite KSsym in H |- *.
    destruct (SL (hsym f) S) as [[ss r]|]; [|discriminate].
    destruct (ARGS S c ts ss) eqn:A; [|discriminate].
    rewrite (Hy ss A). exact H.
  Qed.

End B3b.

Lemma lit_provable_refl_proof : Spec.lit_bridge.lit_provable_refl.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c t s Hd Hs.
  destruct Hs as [L [HL Hsort]].
  exists L. split; [exact HL|].
  eapply Spec.base_decide_sound.pv_refl with (s := s).
  - exact Hd.
  - exact Hsort.
Qed.

Lemma lit_provable_sym_proof : Spec.lit_bridge.lit_provable_sym.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c t u Hp.
  destruct Hp as [L [HL Hp]].
  exists L. split; [exact HL|].
  apply Spec.base_decide_sound.pv_symm. exact Hp.
Qed.

Lemma lit_provable_well_sorted_proof : Spec.lit_bridge.lit_provable_well_sorted.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c t u Hp.
  destruct Hp as [L [HL Hp]].
  destruct (Proofs.base_decide_sound.provable_well_sorted_proof _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec (Spec.sigma_pointwise.with_lits th L) c t u Hp)
    as [Hd [s [Hst Hsu]]].
  split.
  - exact Hd.
  - exists s. split.
    + exists L. split; [exact HL | exact Hst].
    + exists L. split; [exact HL | exact Hsu].
Qed.


Lemma lit_provable_trans_proof : Spec.lit_bridge.lit_provable_trans.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c t u w H1 H2.
  destruct H1 as [L1 [HL1 P1]]. destruct H2 as [L2 [HL2 P2]].
  exists (L1 ++ L2). split; [apply Forall_app; split; assumption|].
  eapply Spec.base_decide_sound.pv_trans.
  - eapply lb3_wl_mono; [|exact P1]. apply incl_appl, incl_refl.
  - eapply lb3_wl_mono; [|exact P2]. apply incl_appr, incl_refl.
Qed.

Lemma lit_provable_cong_sym_proof : Spec.lit_bridge.lit_provable_cong_sym.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c f ts us s Hd Hf Hs.
  destruct Hs as [L0 [HL0 Hs0]].
  destruct (lb3_wl_args _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c ts us Hf) as [L1 [HL1 PA]].
  exists (L0 ++ L1). split; [apply Forall_app; split; assumption|].
  assert (Hs1 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c (tsym f ts) = Some s).
  { eapply lb3_wl_sort_mono; [|exact Hs0]. apply incl_appl, incl_refl. }
  assert (PA' := lb3_pa_mono _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th L1 (L0 ++ L1) c ts us
    (incl_appr _ (incl_refl _)) PA).
  assert (Hs2 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c (tsym f us) = Some s).
  { unfold Spec.base_decide_sound.sort_of in *.
    eapply lb3_sym_transfer; [exact Hs1|].
    intros ss A. eapply lb3_args_transfer; eassumption. }
  eapply Spec.base_decide_sound.pv_sym with (s := s).
  - exact Hd.
  - exact PA'.
  - exact Hs1.
  - exact Hs2.
Qed.

Lemma lit_provable_cong_att_proof : Spec.lit_bridge.lit_provable_cong_att.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c a u u' s Hp Hs.
  destruct Hp as [L1 [HL1 P]]. destruct Hs as [L0 [HL0 Hs0]].
  exists (L0 ++ L1). split; [apply Forall_app; split; assumption|].
  assert (P' : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c u u').
  { eapply lb3_wl_mono; [|exact P]. apply incl_appr, incl_refl. }
  assert (Hs1 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c (tatt a u) = Some s).
  { eapply lb3_wl_sort_mono; [|exact Hs0]. apply incl_appl, incl_refl. }
  assert (Hs2 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c (tatt a u') = Some s).
  { unfold Spec.base_decide_sound.sort_of in *.
    eapply lb3_att_transfer; [exact Hs1|].
    intros s' E.
    destruct (lb3_ws _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ P') as [s2 [E1 E2]].
    rewrite E in E1. injection E1 as <-. exact E2. }
  eapply Spec.base_decide_sound.pv_att with (s := s); eassumption.
Qed.

Lemma lit_provable_cong_fk_proof : Spec.lit_bridge.lit_provable_cong_fk.
Proof.
  intros V Ty En Sym Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec th lok c k u u' s Hp Hs.
  destruct Hp as [L1 [HL1 P]]. destruct Hs as [L0 [HL0 Hs0]].
  exists (L0 ++ L1). split; [apply Forall_app; split; assumption|].
  assert (P' : Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c u u').
  { eapply lb3_wl_mono; [|exact P]. apply incl_appr, incl_refl. }
  assert (Hs1 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c (tfk k u) = Some s).
  { eapply lb3_wl_sort_mono; [|exact Hs0]. apply incl_appl, incl_refl. }
  assert (Hs2 : Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (Spec.sigma_pointwise.with_lits th (L0 ++ L1)) c (tfk k u') = Some s).
  { unfold Spec.base_decide_sound.sort_of in *.
    eapply lb3_fk_transfer; [exact Hs1|].
    intros s' E.
    destruct (lb3_ws _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ _ _ _ P') as [s2 [E1 E2]].
    rewrite E in E1. injection E1 as <-. exact E2. }
  eapply Spec.base_decide_sound.pv_fk with (s := s); eassumption.
Qed.
