(* Piece sigma-by-chase: sbc3_rename_lit (generic rename
   transport of sorts and of provability with literals).

   Plan.  Renaming w by ch_rename fg fs preserves kb_sort when the symbol
   table of the target is related to the source's by Sim (every symbol
   table lookup of the source has the renamed one in the target).  Sim
   holds for the tables of inst_collage Q1 / Q2 (same schema, gens and
   nulls carried by fg / fs, functional gens and nulls in Q2, equations
   carried), and stays true after adding the same list of literals.
   Provability is carried by mutual induction on provable. *)
From Stdlib Require Import List Bool.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_saturate Spec.rel_chase.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sigma_pointwise Spec.base_term_type.
From CqlCoq Require Proofs.sigma_by_chase_iface3 Proofs.sigma_by_chase_iface2
  Proofs.base_term Proofs.base_inst_model_sound_lookup.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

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

Scheme srl_pv_mut := Induction for Spec.base_decide_sound.provable Sort Prop
  with srl_pa_mut := Induction for Spec.base_decide_sound.provable_args Sort Prop.

(* key_lookup facts. *)
Lemma srl_kl_in {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  key_lookup Kd k l = Some v -> In (k, v) l.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [discriminate|].
  destruct (Kd k k') as [<-|N].
  - intro H. injection H as <-. left. reflexivity.
  - intro H. right. exact (IH H).
Qed.

Lemma srl_kl_ex {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) (v : X) :
  In (k, v) l -> exists v', key_lookup Kd k l = Some v'.
Proof.
  induction l as [|[k' v'] l IH]; cbn; [intros []|].
  intros [E|H].
  - injection E as H1 H2. rewrite H1. destruct (Kd k k) as [_|N]; [eexists; reflexivity|].
    exfalso. exact (N eq_refl).
  - destruct (Kd k k') as [_|N]; [eexists; reflexivity|]. exact (IH H).
Qed.


Section Lits.
  Variables Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Local Notation SL := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).

  Definition srl_lits (L : list (Obj * Ty))
      : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En))) :=
    map (fun p : Obj * Ty =>
           (h_obj (fst p) (snd p), (@nil (Ty + En), @inl Ty En (snd p)))) L.

  Lemma srl_lits_none (h : head Ty Sym Fk Att Gen Sk Obj) L :
    (match h with h_obj _ _ => False | _ => True end) ->
    SL h (srl_lits L) = None.
  Proof.
    intros Hh. unfold srl_lits.
    induction L as [|p L IH]; [reflexivity|].
    destruct h; cbn in Hh; try contradiction; simpl; exact IH.
  Qed.

  Lemma srl_lits_some o ty r L :
    SL (h_obj o ty) (srl_lits L) = Some r -> r = ([], inl ty) /\ In (o, ty) L.
  Proof.
    unfold srl_lits.
    induction L as [|[o' ty'] l IH]; cbn; [discriminate|].
    destruct (Ty_eq_dec ty ty') as [<-|N].
    - destruct (Obj_eq_dec o o') as [<-|N].
      + intro H. injection H as <-. auto.
      + intro H. destruct (IH H) as [H1 H2]. auto.
    - intro H. destruct (IH H) as [H1 H2]. auto.
  Qed.

  Lemma srl_lits_in o ty L :
    In (o, ty) L -> SL (h_obj o ty) (srl_lits L) = Some ([], inl ty).
  Proof.
    intro H. unfold srl_lits.
    induction L as [|[o' ty'] l IH]; [destruct H|].
    cbn. destruct (Ty_eq_dec ty ty') as [<-|N].
    - destruct (Obj_eq_dec o o') as [<-|N]; [reflexivity|].
      destruct H as [E|H]; [injection E as <-; congruence|]. exact (IH H).
    - destruct H as [E|H]; [injection E as _ <-; congruence|]. exact (IH H).
  Qed.
End Lits.
Arguments srl_lits_none {Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec} h L _.
Arguments srl_lits_some {Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec} o ty r L _.
Arguments srl_lits_in {Ty En Sym Fk Att Gen Sk Obj Ty_eq_dec Sym_eq_dec
  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec} o ty L _.

Section Gen.
  Variables V Ty En Sym Fk Att G1 S1 G2 S2 Obj Cls : Type.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec : forall x y : V, {x = y} + {x <> y}.
  Variable Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G1_eq_dec : forall x y : G1, {x = y} + {x <> y}.
  Variable S1_eq_dec : forall x y : S1, {x = y} + {x <> y}.
  Variable G2_eq_dec : forall x y : G2, {x = y} + {x <> y}.
  Variable S2_eq_dec : forall x y : S2, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec : forall x y : En, {x = y} + {x <> y}.
  Variable fg : G1 -> G2.
  Variable fs : S1 -> S2.

  Local Notation rn := (@ch_rename V Ty Sym Fk Att G1 S1 G2 S2 Obj fg fs).
  Local Notation SL1 := (sym_lookup Ty En Sym Fk Att G1 S1 Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec).
  Local Notation SL2 := (sym_lookup Ty En Sym Fk Att G2 S2 Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec).
  Local Notation KS1 := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation KS2 := (kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation HE1 := (head_eqb Ty Sym Fk Att G1 S1 Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec).
  Local Notation HE2 := (head_eqb Ty Sym Fk Att G2 S2 Obj Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec).

  Definition SrlSim
      (T1 : list (head Ty Sym Fk Att G1 S1 Obj * (list (Ty + En) * (Ty + En))))
      (T2 : list (head Ty Sym Fk Att G2 S2 Obj * (list (Ty + En) * (Ty + En))))
      : Prop :=
    (forall f r, SL1 (h_sym f) T1 = Some r -> SL2 (h_sym f) T2 = Some r) /\
    (forall k r, SL1 (h_fk k) T1 = Some r -> SL2 (h_fk k) T2 = Some r) /\
    (forall a r, SL1 (h_att a) T1 = Some r -> SL2 (h_att a) T2 = Some r) /\
    (forall g r, SL1 (h_gen g) T1 = Some r -> SL2 (h_gen (fg g)) T2 = Some r) /\
    (forall s r, SL1 (h_sk s) T1 = Some r -> SL2 (h_sk (fs s)) T2 = Some r) /\
    (forall o ty r, SL1 (h_obj o ty) T1 = Some r ->
                    SL2 (h_obj o ty) T2 = Some r).

  (* renaming commutes with the constructors *)
  Lemma srl_rn_sym f (args : list (term V Ty Sym Fk Att G1 S1 Obj)) :
    rn (t_sym f args) = t_sym f (map rn args).
  Proof. reflexivity. Qed.
  Lemma srl_rn_att a (u : term V Ty Sym Fk Att G1 S1 Obj) :
    rn (t_att a u) = t_att a (rn u).
  Proof. reflexivity. Qed.
  Lemma srl_rn_fk k (u : term V Ty Sym Fk Att G1 S1 Obj) :
    rn (t_fk k u) = t_fk k (rn u).
  Proof. reflexivity. Qed.

  (* Sorts are carried. *)
  Lemma srl_sort_sim T1 T2 : SrlSim T1 T2 ->
    forall t c s, KS1 T1 c t = Some s -> KS2 T2 c (rn t) = Some s.
  Proof.
    intros (Hs & Hk & Ha & Hg & Hsk & Ho).
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
      (fun t => forall c s, KS1 T1 c t = Some s -> KS2 T2 c (rn t) = Some s)
      _ _ _ _ _ _ _).
    - intros x c s H. exact H.
    - intros f args HF c s H.
      apply Proofs.base_inst_model_sound_lookup.ks_sym_iff in H as [ss [Hl Hf]].
      rewrite srl_rn_sym.
      apply Proofs.base_inst_model_sound_lookup.ks_sym_iff.
      exists ss. split; [apply Hs; exact Hl|].
      clear Hl. revert HF.
      induction Hf as [|u s0 us ss0 Hu Hus IH]; intro HF; cbn; constructor.
      + inversion HF as [|u1 us1 Hu' Hus']; subst. exact (Hu' _ _ Hu).
      + inversion HF as [|u1 us1 Hu' Hus']; subst. exact (IH Hus').
    - intros a u IH c s H.
      apply Proofs.base_inst_model_sound_lookup.ks_att_inv in H as [s0 [Hl Hu]].
      rewrite srl_rn_att.
      eapply Proofs.base_inst_model_sound_lookup.ks_att_intro;
        [apply Ha; exact Hl | exact (IH _ _ Hu)].
    - intros k u IH c s H.
      apply Proofs.base_inst_model_sound_lookup.ks_fk_inv in H as [s0 [Hl Hu]].
      rewrite srl_rn_fk.
      eapply Proofs.base_inst_model_sound_lookup.ks_fk_intro;
        [apply Hk; exact Hl | exact (IH _ _ Hu)].
    - intros g c s H.
      apply Proofs.base_inst_model_sound_lookup.ks_gen_iff in H.
      change (rn (@t_gen V Ty Sym Fk Att G1 S1 Obj g)) with (@t_gen V Ty Sym Fk Att G2 S2 Obj (fg g)).
      apply Proofs.base_inst_model_sound_lookup.ks_gen_iff. apply Hg. exact H.
    - intros y c s H.
      apply Proofs.base_inst_model_sound_lookup.ks_sk_iff in H.
      change (rn (@t_sk V Ty Sym Fk Att G1 S1 Obj y)) with (@t_sk V Ty Sym Fk Att G2 S2 Obj (fs y)).
      apply Proofs.base_inst_model_sound_lookup.ks_sk_iff. apply Hsk. exact H.
    - intros o ty c s H.
      apply Proofs.base_inst_model_sound_lookup.ks_obj_iff in H.
      change (rn (@t_obj V Ty Sym Fk Att G1 S1 Obj o ty)) with (@t_obj V Ty Sym Fk Att G2 S2 Obj o ty).
      apply Proofs.base_inst_model_sound_lookup.ks_obj_iff. apply Ho. exact H.
  Qed.

  (* Renaming commutes with substitution. *)
  Lemma srl_rn_subst (sigma : V -> term V Ty Sym Fk Att G1 S1 Obj)
      (t : term V Ty Sym Fk Att G1 S1 Obj) :
    rn (Spec.base_decide_sound.tm_subst sigma t)
    = Spec.base_decide_sound.tm_subst (fun x => rn (sigma x)) (rn t).
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
      _ _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF.
      change (Spec.base_decide_sound.tm_subst sigma (t_sym f args))
        with (t_sym f (map (Spec.base_decide_sound.tm_subst sigma) args)).
      rewrite srl_rn_sym. rewrite srl_rn_sym.
      change (Spec.base_decide_sound.tm_subst (fun x => rn (sigma x))
                (t_sym f (map rn args)))
        with (t_sym f (map (Spec.base_decide_sound.tm_subst (fun x => rn (sigma x)))
                (map rn args))).
      f_equal. rewrite !map_map.
      induction HF as [|u l Hu HF IH]; cbn [map]; [reflexivity|].
      f_equal; [exact Hu | exact IH].
    - intros a u IH.
      change (Spec.base_decide_sound.tm_subst sigma (t_att a u))
        with (t_att a (Spec.base_decide_sound.tm_subst sigma u)).
      rewrite srl_rn_att, srl_rn_att. cbn [Spec.base_decide_sound.tm_subst].
      f_equal. exact IH.
    - intros k u IH.
      change (Spec.base_decide_sound.tm_subst sigma (t_fk k u))
        with (t_fk k (Spec.base_decide_sound.tm_subst sigma u)).
      rewrite srl_rn_fk, srl_rn_fk. cbn [Spec.base_decide_sound.tm_subst].
      f_equal. exact IH.
    - intros g. reflexivity.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  (* Provability is carried. *)
  Lemma srl_pv_rename
      (th1 : kb_theory V Ty En Sym Fk Att G1 S1 Obj)
      (th2 : kb_theory V Ty En Sym Fk Att G2 S2 Obj) :
    SrlSim (kb_syms th1) (kb_syms th2) ->
    kb_tys th1 = kb_tys th2 ->
    (forall c l r, In (c, l, r) (kb_eqs th1) ->
                   In (c, rn l, rn r) (kb_eqs th2)) ->
    forall c t t',
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec th1 c t t' ->
      Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec th2 c (rn t) (rn t').
  Proof.
    intros Hsim Htys Heqs c t t' Hp.
    assert (Hsort : forall c t s,
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec th1 c t = Some s ->
      Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec th2 c (rn t) = Some s).
    { intros c0 t0 s0. unfold Spec.base_decide_sound.sort_of.
      exact (srl_sort_sim _ _ Hsim t0 c0 s0). }
    assert (Hdecl : forall c,
      Spec.base_decide_sound.ctx_declared th1 c ->
      Spec.base_decide_sound.ctx_declared th2 c).
    { intros c0 Hd x s Hin. rewrite <- Htys. exact (Hd x s Hin). }
    induction Hp as
      [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
      | c l r s Hin Hd Hl Hr | c f ts us s Hd _ IH Hl Hr
      | c a u u' s _ IH Hl Hr | c k u u' s _ IH Hl Hr
      | gamma theta t t' sigma _ IH Hd Hm | c | c t u ts us _ IH _ IH0]
      using srl_pv_mut with
        (P0 := fun c ts us _ =>
          Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec Sym_eq_dec
            Fk_eq_dec Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec th2 c
            (map rn ts) (map rn us)).
    all: try (apply Spec.base_decide_sound.pa_nil).
    all: try (cbn [map]; apply Spec.base_decide_sound.pa_cons; assumption).
    all: try (apply Spec.base_decide_sound.pv_symm; assumption).
    all: try (eapply Spec.base_decide_sound.pv_trans; eassumption).
    - (* refl *)
      eapply Spec.base_decide_sound.pv_refl;
        [ exact (Hdecl _ Hd) | exact (Hsort _ _ _ Hs) ].
    - (* ax *)
      eapply Spec.base_decide_sound.pv_ax;
        [ exact (Heqs _ _ _ Hin) | exact (Hdecl _ Hd)
        | exact (Hsort _ _ _ Hl) | exact (Hsort _ _ _ Hr) ].
    - (* sym *)
      pose proof (Hsort _ _ _ Hl) as Hl'. pose proof (Hsort _ _ _ Hr) as Hr'.
      rewrite srl_rn_sym in Hl', Hr' |- *.
      eapply Spec.base_decide_sound.pv_sym;
        [ exact (Hdecl _ Hd) | exact IH | exact Hl' | exact Hr' ].
    - (* att *)
      pose proof (Hsort _ _ _ Hl) as Hl'. pose proof (Hsort _ _ _ Hr) as Hr'.
      rewrite srl_rn_att in Hl', Hr' |- *.
      eapply Spec.base_decide_sound.pv_att; [ exact IH | exact Hl' | exact Hr' ].
    - (* fk *)
      pose proof (Hsort _ _ _ Hl) as Hl'. pose proof (Hsort _ _ _ Hr) as Hr'.
      rewrite srl_rn_fk in Hl', Hr' |- *.
      eapply Spec.base_decide_sound.pv_fk; [ exact IH | exact Hl' | exact Hr' ].
    - (* subst *)
      rewrite !srl_rn_subst.
      eapply Spec.base_decide_sound.pv_subst;
        [ exact IH | exact (Hdecl _ Hd) | ].
      intros x s0 Hs. apply Hsort. apply Hm.
      unfold Spec.base_decide_sound.sort_of in Hs |- *.
      cbn [kb_sort] in Hs |- *. exact Hs.
  Qed.


  Local Notation lits1 := (srl_lits Ty En Sym Fk Att G1 S1 Obj).
  Local Notation lits2 := (srl_lits Ty En Sym Fk Att G2 S2 Obj).

  Lemma srl_app_trans (h1 : head Ty Sym Fk Att G1 S1 Obj)
      (h2 : head Ty Sym Fk Att G2 S2 Obj) T1 T2 L :
    (match h1 with h_obj _ _ => False | _ => True end) ->
    (forall r, SL1 h1 T1 = Some r -> SL2 h2 T2 = Some r) ->
    forall r, SL1 h1 (T1 ++ lits1 L) = Some r ->
              SL2 h2 (T2 ++ lits2 L) = Some r.
  Proof.
    intros Hn Hi r H.
    rewrite Proofs.base_inst_model_sound_lookup.sl_app in H.
    rewrite Proofs.base_inst_model_sound_lookup.sl_app.
    destruct (SL1 h1 T1) as [r0|] eqn:E.
    - injection H as <-. rewrite (Hi _ eq_refl). reflexivity.
    - rewrite (srl_lits_none h1 L Hn) in H.
      discriminate.
  Qed.

  Lemma srl_sim_lits T1 T2 L : SrlSim T1 T2 ->
    (forall o ty r, SL2 (h_obj o ty) T2 = Some r -> r = ([], inl ty)) ->
    SrlSim (T1 ++ lits1 L) (T2 ++ lits2 L).
  Proof.
    intros (Hs & Hk & Ha & Hg & Hsk & Ho) Hov.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - intros f r. apply srl_app_trans; [exact I|]. intros r' H. exact (Hs _ _ H).
    - intros f r. apply srl_app_trans; [exact I|]. intros r' H. exact (Hk _ _ H).
    - intros f r. apply srl_app_trans; [exact I|]. intros r' H. exact (Ha _ _ H).
    - intros f r. apply srl_app_trans; [exact I|]. intros r' H. exact (Hg _ _ H).
    - intros f r. apply srl_app_trans; [exact I|]. intros r' H. exact (Hsk _ _ H).
    - intros o ty r H.
      rewrite Proofs.base_inst_model_sound_lookup.sl_app in H.
      rewrite Proofs.base_inst_model_sound_lookup.sl_app.
      destruct (SL1 (h_obj o ty) T1) as [r0|] eqn:E.
      + injection H as <-. rewrite (Ho _ _ _ E). reflexivity.
      + destruct (srl_lits_some _ _ _ _ H) as [-> Hin].
        destruct (SL2 (h_obj o ty) T2) as [r'|] eqn:E2.
        * rewrite (Hov _ _ _ E2). reflexivity.
        * exact (srl_lits_in _ _ _ Hin).
  Qed.

  (* Lifted typeside and schema terms are fixed by renaming. *)
  Lemma srl_rn_sch_lift (t : term V Ty Sym Fk Att Empty_set Empty_set Obj) :
    rn (col_sch_lift (Gen := G1) (Sk := S1) t)
    = col_sch_lift (Gen := G2) (Sk := S2) t.
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att
      Empty_set Empty_set Obj _ _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [col_sch_lift]. rewrite srl_rn_sym. f_equal.
      rewrite map_map.
      induction HF as [|u l Hu HF IH]; cbn [map]; [reflexivity|].
      f_equal; [exact Hu | exact IH].
    - intros a u IH. cbn [col_sch_lift]. rewrite srl_rn_att. f_equal. exact IH.
    - intros k u IH. cbn [col_sch_lift]. rewrite srl_rn_fk. f_equal. exact IH.
    - intros [].
    - intros [].
    - intros o ty. reflexivity.
  Qed.

  Lemma srl_rn_ts_lift (t : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj) :
    rn (col_ts_lift (Gen := G1) (Sk := S1) (Fk := Fk) (Att := Att) t)
    = col_ts_lift (Gen := G2) (Sk := S2) (Fk := Fk) (Att := Att) t.
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Empty_set Empty_set
      Empty_set Empty_set Obj _ _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [col_ts_lift]. rewrite srl_rn_sym. f_equal.
      rewrite map_map.
      induction HF as [|u l Hu HF IH]; cbn [map]; [reflexivity|].
      f_equal; [exact Hu | exact IH].
    - intros [].
    - intros [].
    - intros [].
    - intros [].
    - intros o ty. reflexivity.
  Qed.

  Lemma srl_objs_rn (t : term V Ty Sym Fk Att G1 S1 Obj) :
    term_objs (rn t) = term_objs t.
  Proof.
    revert t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G1 S1 Obj
      _ _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. rewrite srl_rn_sym. cbn [term_objs].
      induction HF as [|u l Hu HF IH]; cbn [map flat_map]; [reflexivity|].
      rewrite Hu. f_equal. exact IH.
    - intros a u IH. rewrite srl_rn_att. cbn [term_objs]. exact IH.
    - intros k u IH. rewrite srl_rn_fk. cbn [term_objs]. exact IH.
    - intros g. reflexivity.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.

  (* The equations of the collage of Q1 are carried into Q2's. *)
  Lemma srl_eqmap_sch (S : schema V Ty En Sym Fk Att Obj)
      (e : col_eq V Ty En Sym Fk Att G1 S1 Obj) :
    In e (col_eqs (sch_collage (Gen := G1) (Sk := S1) S)) ->
    exists e' : col_eq V Ty En Sym Fk Att G2 S2 Obj,
      In e' (col_eqs (sch_collage (Gen := G2) (Sk := S2) S)) /\
      ceq_ctx e' = ceq_ctx e /\ ceq_lhs e' = rn (ceq_lhs e) /\
      ceq_rhs e' = rn (ceq_rhs e).
  Proof.
    intro H. cbn [sch_collage col_eqs] in H |- *.
    apply in_app_or in H as [H|H].
    - apply in_map_iff in H as [x [<- Hx]].
      exists (sch_eq_to_col x). split; [apply in_or_app; left; apply in_map; exact Hx|].
      cbn [sch_eq_to_col ceq_ctx ceq_lhs ceq_rhs].
      split; [reflexivity|]. split; symmetry; apply srl_rn_sch_lift.
    - apply in_map_iff in H as [x [<- Hx]].
      exists (ts_eq_to_col x). split; [apply in_or_app; right; apply in_map; exact Hx|].
      cbn [ts_eq_to_col ceq_ctx ceq_lhs ceq_rhs].
      split; [reflexivity|]. split; symmetry; apply srl_rn_ts_lift.
  Qed.

  Lemma srl_eqmap (Q1 : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
      (Q2 : inst_pres V Ty En Sym Fk Att G2 S2 Obj) :
    inst_sch Q2 = inst_sch Q1 ->
    (forall q, In q (inst_eqs Q1) ->
       In (Build_inst_eq (rn (ieq_lhs q)) (rn (ieq_rhs q))) (inst_eqs Q2)) ->
    forall e, In e (col_eqs (inst_collage Q1)) ->
      exists e', In e' (col_eqs (inst_collage Q2)) /\
        ceq_ctx e' = ceq_ctx e /\ ceq_lhs e' = rn (ceq_lhs e) /\
        ceq_rhs e' = rn (ceq_rhs e).
  Proof.
    intros Hs Hq e He.
    change (col_eqs (inst_collage Q1))
      with (col_eqs (sch_collage (inst_sch Q1))
            ++ map inst_eq_to_col (inst_eqs Q1)) in He.
    apply in_app_or in He as [He|He].
    - destruct (srl_eqmap_sch _ _ He) as [e' [H1 H2]].
      exists e'. split; [|exact H2].
      change (col_eqs (inst_collage Q2))
        with (col_eqs (sch_collage (inst_sch Q2))
              ++ map inst_eq_to_col (inst_eqs Q2)).
      apply in_or_app. left. rewrite Hs. exact H1.
    - apply in_map_iff in He as [x [<- Hx]].
      exists (inst_eq_to_col (Build_inst_eq (rn (ieq_lhs x)) (rn (ieq_rhs x)))).
      split.
      + change (col_eqs (inst_collage Q2))
          with (col_eqs (sch_collage (inst_sch Q2))
                ++ map inst_eq_to_col (inst_eqs Q2)).
        apply in_or_app. right. apply in_map. exact (Hq _ Hx).
      + cbn. repeat split; reflexivity.
  Qed.

  Lemma srl_col_same (Q1 : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
      (Q2 : inst_pres V Ty En Sym Fk Att G2 S2 Obj) :
    inst_sch Q2 = inst_sch Q1 ->
    col_sig (inst_collage Q2) = col_sig (inst_collage Q1) /\
    col_ens (inst_collage Q2) = col_ens (inst_collage Q1) /\
    col_atts (inst_collage Q2) = col_atts (inst_collage Q1) /\
    col_fks (inst_collage Q2) = col_fks (inst_collage Q1).
  Proof.
    intros Hs. repeat split; unfold inst_collage; cbn; rewrite Hs; reflexivity.
  Qed.

  Lemma srl_sim_coll (Q1 : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
      (Q2 : inst_pres V Ty En Sym Fk Att G2 S2 Obj) :
    inst_sch Q2 = inst_sch Q1 ->
    (forall g e, In (g, e) (inst_gens Q1) -> In (fg g, e) (inst_gens Q2)) ->
    (forall s ty, In (s, ty) (inst_sks Q1) -> In (fs s, ty) (inst_sks Q2)) ->
    (forall q, In q (inst_eqs Q1) ->
       In (Build_inst_eq (rn (ieq_lhs q)) (rn (ieq_rhs q))) (inst_eqs Q2)) ->
    (forall g e e', In (g, e) (inst_gens Q2) -> In (g, e') (inst_gens Q2) -> e = e') ->
    (forall s ty ty', In (s, ty) (inst_sks Q2) -> In (s, ty') (inst_sks Q2) ->
       ty = ty') ->
    SrlSim (kb_syms_of (inst_collage Q1)) (kb_syms_of (inst_collage Q2)).
  Proof.
    intros Hs Hg Hk Hq Hfg Hfs.
    destruct (srl_col_same Q1 Q2 Hs) as (Hsig & Hens & Hatts & Hfks).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - intros f r H.
      rewrite Proofs.base_inst_model_sound_lookup.sym_lk in H |- *.
      rewrite Hsig. exact H.
    - intros f r H.
      rewrite Proofs.base_inst_model_sound_lookup.fk_lk in H |- *.
      rewrite Hfks. exact H.
    - intros f r H.
      rewrite Proofs.base_inst_model_sound_lookup.att_lk in H |- *.
      rewrite Hatts. exact H.
    - intros g r H.
      rewrite Proofs.base_inst_model_sound_lookup.gen_lk in H |- *.
      change (col_gens (inst_collage Q1)) with (inst_gens Q1) in H.
      change (col_gens (inst_collage Q2)) with (inst_gens Q2).
      destruct (key_lookup G1_eq_dec g (inst_gens Q1)) as [e|] eqn:E;
        cbn in H; [|discriminate].
      injection H as <-.
      pose proof (srl_kl_in _ _ _ _ E) as Hin.
      pose proof (Hg _ _ Hin) as Hin2.
      destruct (srl_kl_ex G2_eq_dec _ _ _ Hin2) as [e' E'].
      rewrite (Hfg _ _ _ (srl_kl_in _ _ _ _ E') Hin2) in E'.
      rewrite E'. reflexivity.
    - intros g r H.
      rewrite Proofs.base_inst_model_sound_lookup.sk_lk in H |- *.
      change (col_sks (inst_collage Q1)) with (inst_sks Q1) in H.
      change (col_sks (inst_collage Q2)) with (inst_sks Q2).
      destruct (key_lookup S1_eq_dec g (inst_sks Q1)) as [e|] eqn:E;
        cbn in H; [|discriminate].
      injection H as <-.
      pose proof (srl_kl_in _ _ _ _ E) as Hin.
      pose proof (Hk _ _ Hin) as Hin2.
      destruct (srl_kl_ex S2_eq_dec _ _ _ Hin2) as [e' E'].
      rewrite (Hfs _ _ _ (srl_kl_in _ _ _ _ E') Hin2) in E'.
      rewrite E'. reflexivity.
    - intros o ty r H.
      apply Proofs.base_inst_model_sound_lookup.obj_lk_some in H as [-> Hin].
      apply Proofs.base_inst_model_sound_lookup.obj_lk_in.
      unfold Proofs.base_inst_model_sound_lookup.col_objs in Hin |- *.
      apply in_flat_map in Hin as [e [He Hin]].
      destruct (srl_eqmap Q1 Q2 Hs Hq e He) as [e' [He' [_ [Hl Hr]]]].
      apply in_flat_map. exists e'. split; [exact He'|].
      rewrite Hl, Hr, !srl_objs_rn. exact Hin.
  Qed.

  Lemma srl_main
      (Q1 : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
      (Q2 : inst_pres V Ty En Sym Fk Att G2 S2 Obj) :
    inst_sch Q2 = inst_sch Q1 ->
    (forall g e, In (g, e) (inst_gens Q1) -> In (fg g, e) (inst_gens Q2)) ->
    (forall s ty, In (s, ty) (inst_sks Q1) -> In (fs s, ty) (inst_sks Q2)) ->
    (forall q, In q (inst_eqs Q1) ->
       In (Build_inst_eq (ch_rename fg fs (ieq_lhs q)) (ch_rename fg fs (ieq_rhs q)))
          (inst_eqs Q2)) ->
    (forall g e e', In (g, e) (inst_gens Q2) -> In (g, e') (inst_gens Q2) -> e = e') ->
    (forall s ty ty', In (s, ty) (inst_sks Q2) -> In (s, ty') (inst_sks Q2) ->
       ty = ty') ->
    (forall w srt,
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q1)) [] w = Some srt ->
       Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec
         (Spec.base_saturate_correct.col_theory (inst_collage Q2)) []
         (ch_rename fg fs w) = Some srt) /\
    (forall w w',
       Proofs.sigma_by_chase_iface2.sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G1_eq_dec S1_eq_dec Obj_eq_dec En_eq_dec Q1 w w' ->
       Proofs.sigma_by_chase_iface2.sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
         Att_eq_dec G2_eq_dec S2_eq_dec Obj_eq_dec En_eq_dec Q2
         (ch_rename fg fs w) (ch_rename fg fs w')).
  Proof.
    intros Hs Hg Hk Hq Hfg Hfs.
    assert (Hsim : SrlSim (kb_syms_of (inst_collage Q1))
                          (kb_syms_of (inst_collage Q2)))
      by (exact (srl_sim_coll Q1 Q2 Hs Hg Hk Hq Hfg Hfs)).
    split.
    - intros w srt H. exact (srl_sort_sim _ _ Hsim w [] srt H).
    - intros w w' H.
      unfold Proofs.sigma_by_chase_iface2.sbc2_litp,
        Spec.sigma_pointwise.lit_provable in H |- *.
      destruct H as (L & HL & Hp).
      exists L. split.
      + rewrite Hs. exact HL.
      + eapply srl_pv_rename; [ | | | exact Hp].
        * change (SrlSim (kb_syms_of (inst_collage Q1) ++ lits1 L)
                         (kb_syms_of (inst_collage Q2) ++ lits2 L)).
          apply srl_sim_lits; [exact Hsim|].
          intros o ty r H.
          apply Proofs.base_inst_model_sound_lookup.obj_lk_some in H as [E _].
          exact E.
        * change (kb_tys_of (inst_collage Q1) = kb_tys_of (inst_collage Q2)).
          destruct (srl_col_same Q1 Q2 Hs) as (Hsig & Hens & _ & _).
          unfold kb_tys_of. rewrite Hsig, Hens. reflexivity.
        * intros c l r H.
          change (In (c, l, r) (map col_eq_to_kb (col_eqs (inst_collage Q1)))) in H.
          change (In (c, rn l, rn r) (map col_eq_to_kb (col_eqs (inst_collage Q2)))).
          apply in_map_iff in H as [e [E He]].
          destruct (srl_eqmap Q1 Q2 Hs Hq e He) as [e' [He' [H1 [H2 H3]]]].
          apply in_map_iff. exists e'. split; [|exact He'].
          unfold col_eq_to_kb. rewrite H1, H2, H3.
          injection E as <- <- <-. reflexivity.
  Qed.

End Gen.

Theorem sbc3_rename_lit_proof : Proofs.sigma_by_chase_iface3.sbc3_rename_lit.
Proof.
  unfold Proofs.sigma_by_chase_iface3.sbc3_rename_lit.
  exact @srl_main.
Qed.

Print Assumptions sbc3_rename_lit_proof.
