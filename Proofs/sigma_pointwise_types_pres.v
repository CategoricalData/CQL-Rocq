(* Helper for piece sigma-pointwise: proof of pa_pres_core of
   Proofs/sigma_pointwise_types_pa.v, and so of the gap pw_ty_gap_pres
   of Proofs/sigma_pointwise_types.v (translation keeps provable
   equality between the instance collages with external values).
   The proof is the instance form of the main lemma of
   Proofs/map_trans_respects_core.v (any context, any sort): schema
   equations go through map_respects_eqs (lit_provable) and the lift of
   Proofs/sigma_pointwise_types_pa.v, typeside equations stay, instance
   equations go through sigma_pres. No axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_reflect_tab
  Proofs.sigma_pointwise_types_lpa Proofs.sigma_pointwise_types_pa.
From CqlCoq Require Proofs.sigma_pointwise_types Proofs.sigma_pw_trans_prov.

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

(* ------------------------------------------------------------------ *)
(* More external values: sorts and provable equality carry over.       *)
(* ------------------------------------------------------------------ *)

Section LitsMono.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation PV := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).

  Lemma ks_litsM : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) W L c t s,
    incl W L ->
    ksort (kb_syms (with_lits th W)) c t = Some s ->
    ksort (kb_syms (with_lits th L)) c t = Some s.
  Proof.
    intros th W L c t s Hi H. eapply ksort_mono; [|exact H].
    intros h e He. exact (lk_lits_mono _ W L Hi h e He).
  Qed.

  Lemma pv_litsM : forall (th : kb_theory V Ty En Sym Fk Att Gen Sk Obj) W L c t u,
    incl W L -> PV (with_lits th W) c t u -> PV (with_lits th L) c t u.
  Proof.
    intros th W L c t u Hi H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End
          (with_lits th L) c ts us);
      unfold sort_of in *.
    - apply pv_refl with (s := s); [exact Hd | exact (ks_litsM th W L c t s Hi Hs)].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - apply pv_ax with (s := s);
        [exact Hin | exact Hd | exact (ks_litsM th W L _ _ _ Hi H1)
        | exact (ks_litsM th W L _ _ _ Hi H2)].
    - apply pv_sym with (s := s);
        [exact Hd | exact IH | exact (ks_litsM th W L _ _ _ Hi H1)
        | exact (ks_litsM th W L _ _ _ Hi H2)].
    - apply pv_att with (s := s);
        [exact IH | exact (ks_litsM th W L _ _ _ Hi H1)
        | exact (ks_litsM th W L _ _ _ Hi H2)].
    - apply pv_fk with (s := s);
        [exact IH | exact (ks_litsM th W L _ _ _ Hi H1)
        | exact (ks_litsM th W L _ _ _ Hi H2)].
    - apply pv_subst with (theta := theta); [exact IH | exact Hd |].
      unfold ctx_morphism, sort_of in *. intros x s Hx.
      apply (ks_litsM th W L). exact Hi. apply Hm. exact Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.
End LitsMono.

Lemma p_collect : forall {A B : Type} (Q : B -> Prop) (P : A -> list B -> Prop)
  (xs : list A),
  (forall x, In x xs -> exists W, (forall b, In b W -> Q b) /\ P x W) ->
  exists Wall, (forall b, In b Wall -> Q b) /\
    forall x, In x xs -> exists W, incl W Wall /\ P x W.
Proof.
  intros A B Q P xs. induction xs as [|a xs IH]; intros H.
  - exists []. split; [intros b []| intros x []].
  - destruct (H a (or_introl eq_refl)) as [Wa [Qa Pa]].
    destruct IH as [Wr [Qr HWr]]; [intros x Hx; apply H; right; exact Hx|].
    exists (Wa ++ Wr). split.
    + intros b Hb. apply in_app_iff in Hb. destruct Hb as [Hb|Hb];
        [exact (Qa b Hb) | exact (Qr b Hb)].
    + intros x [<-|Hx].
      * exists Wa. split; [intros q Hq; apply in_or_app; left; exact Hq | exact Pa].
      * destruct (HWr x Hx) as [W [Hi Pw]]. exists W.
        split; [intros q Hq; apply in_or_app; right; apply Hi; exact Hq | exact Pw].
Qed.

(* ------------------------------------------------------------------ *)
(* Translation keeps provable equality, any context, any sort.         *)
(* ------------------------------------------------------------------ *)

Section Pres.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {En1d : forall x y : En1, {x = y} + {x <> y}}.
  Context {Fk1d : forall x y : Fk1, {x = y} + {x <> y}}.
  Context {Att1d : forall x y : Att1, {x = y} + {x <> y}}.
  Context {En2d : forall x y : En2, {x = y} + {x <> y}}.
  Context {Fk2d : forall x y : Fk2, {x = y} + {x <> y}}.
  Context {Att2d : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.

  Context {java_tys : list (Ty * Cls)}.
  Context {obj_test : Cls -> Obj -> obj_verdict}.
  Context {fk_var : V}.
  Context {M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}.
  Context {I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj}.
  Context {J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj}.
  Context {Hwf : map_wf java_tys obj_test fk_var M}.
  Context {Hts : sch_ts (map_src M) = sch_ts (map_dst M)}.
  Context {Hsch : inst_sch I = map_src M}.
  Context {HJ : inst_sch J = map_dst M}.
  Context {Hsk : inst_sks J = inst_sks I}.
  Context {Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J)}.
  Context {Heqs : Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term Vd Fk1d Att1d M (ieq_lhs q) = tr_ok (ieq_lhs q') /\
          map_trans_term Vd Fk1d Att1d M (ieq_rhs q) = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J)}.
  Context {L1 L2 : list (Obj * Ty)}.
  Context {HL : forall p, In p (col_objs (inst_collage I)) \/ In p L1 -> In p L2}.
  Context {HA : forall a img p, In (a, img) (map_atts M) ->
    In p (term_objs (ai_term img)) -> In p L2}.

  Local Abbreviation E0 := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation FL := (with_lits (col_to_kb (inst_collage I)) L1).
  Local Abbreviation GL := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation S1L := (kb_syms (with_lits (col_to_kb (inst_collage I)) L1)).
  Local Abbreviation S2L := (kb_syms (with_lits (col_to_kb (inst_collage J)) L2)).
  Local Abbreviation PV1 := (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation PV2 := (provable Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation PVL := (provable Vd Tyd Symd Fk2d Att2d E0 E0 Objd En2d).
  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk) Vd Fk1d Att1d M).
  Local Abbreviation tr0 := (map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                               Vd Fk1d Att1d M).
  Local Abbreviation trl := (trlG (Gen := Gen) (Sk := Sk) Vd Fk1d Att1d M).
  Local Abbreviation D2 := (dst_decls java_tys M).

  Context {HLr : forall e, In e (sch_eqs (map_src M)) ->
    exists en2 (l2 r2 : stm2), map_en_img En1d M (sch_eq_en e) = Some en2
      /\ tr0 (sch_eq_lhs e) = tr_ok l2 /\ tr0 (sch_eq_rhs e) = tr_ok r2
      /\ PVL (with_lits (sch_theory (map_dst M)) L2) [(sch_eq_var e, inr en2)] l2 r2}.

  Definition psimg (s : Ty + En1) : option (Ty + En2) :=
    match s with
    | inl t => Some (inl t)
    | inr e => match map_en_img En1d M e with Some e2 => Some (inr e2) | None => None end
    end.

  Fixpoint pcimg (G : dp_ctx V Ty En1) : option (dp_ctx V Ty En2) :=
    match G with
    | [] => Some []
    | (x, s) :: G' =>
        match psimg s, pcimg G' with
        | Some s2, Some G2 => Some ((x, s2) :: G2)
        | _, _ => None
        end
    end.

  Definition pconv (s : sort Ty En2) : Ty + En2 :=
    match s with s_ty ty => inl ty | s_en e => inr e end.

  (* ---- lookups ---- *)

  Lemma p_sym1 : forall f,
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_sym f) S1L =
    match assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_src M)))) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros f. rewrite lkX by discriminate. rewrite lk_symI.
    change (col_sig (inst_collage I)) with (ts_sig (sch_ts (inst_sch I))).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma p_sym2 : forall f,
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_sym f) S2L =
    match assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_dst M)))) with
    | Some (d, c) => Some (map inl d, inl c)
    | None => None
    end.
  Proof.
    intros f. rewrite lkX by discriminate. rewrite lk_symI.
    change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))).
    rewrite HJ. reflexivity.
  Qed.

  Lemma p_att1 : forall a,
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_att a) S1L =
    match assoc_lookup Att1d a (sch_atts (map_src M)) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros a. rewrite lkX by discriminate. rewrite lk_attI.
    change (col_atts (inst_collage I)) with (sch_atts (inst_sch I)).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma p_att2 : forall a,
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_att a) S2L =
    match assoc_lookup Att2d a (sch_atts (map_dst M)) with
    | Some (e, t) => Some ([inr e], inl t)
    | None => None
    end.
  Proof.
    intros a. rewrite lkX by discriminate. rewrite lk_attI.
    change (col_atts (inst_collage J)) with (sch_atts (inst_sch J)).
    rewrite HJ. reflexivity.
  Qed.

  Lemma p_fk1 : forall k,
    sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Symd Fk1d Att1d Gend Skd Objd
      (h_fk k) S1L =
    match assoc_lookup Fk1d k (sch_fks (map_src M)) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros k. rewrite lkX by discriminate. rewrite ks_fk.
    change (col_fks (inst_collage I)) with (sch_fks (inst_sch I)).
    rewrite Hsch. reflexivity.
  Qed.

  Lemma p_fk2 : forall k,
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_fk k) S2L =
    match assoc_lookup Fk2d k (sch_fks (map_dst M)) with
    | Some (a, b) => Some ([inr a], inr b)
    | None => None
    end.
  Proof.
    intros k. rewrite lkX by discriminate. rewrite ks_fk.
    change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)).
    rewrite HJ. reflexivity.
  Qed.

  Lemma p_HLJ2 : forall k a b, maps_to (sch_fks (map_dst M)) k (a, b) ->
    sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Symd Fk2d Att2d Gend Skd Objd
      (h_fk k) S2L = Some ([inr a], inr b).
  Proof.
    intros k a b Hm. rewrite p_fk2. apply (maps_to_lookup Fk2d) in Hm.
    rewrite Hm. reflexivity.
  Qed.

  Lemma p_tys1 : kb_tys FL =
    map inl (sig_sorts (ts_sig (sch_ts (map_src M)))) ++ map inr (sch_ens (map_src M)).
  Proof. rewrite <- Hsch. reflexivity. Qed.

  Lemma p_tys2 : kb_tys GL =
    map inl (sig_sorts (ts_sig (sch_ts (map_dst M)))) ++ map inr (sch_ens (map_dst M)).
  Proof. rewrite <- HJ. reflexivity. Qed.

  (* ---- contexts ---- *)

  Lemma p_cvar : forall (G : dp_ctx V Ty En1) G2, pcimg G = Some G2 ->
    forall syms1 syms2 x,
    ks2 syms2 G2 (t_var x) =
    match ks1 syms1 G (t_var x) with
    | Some s => psimg s
    | None => None
    end.
  Proof.
    induction G as [|[y s] G IH]; intros G2 H syms1 syms2 x; cbn in H.
    - injection H as <-. reflexivity.
    - destruct (psimg s) as [s2|] eqn:E1; [|discriminate].
      destruct (pcimg G) as [G2'|] eqn:E2; [|discriminate].
      injection H as <-. cbn. destruct (Vd x y) as [_|_]; [exact (eq_sym E1)|].
      specialize (IH G2' eq_refl syms1 syms2 x). cbn in IH. exact IH.
  Qed.

  Lemma p_cin : forall (G : dp_ctx V Ty En1) G2, pcimg G = Some G2 ->
    forall x s2, In (x, s2) G2 -> exists s, In (x, s) G /\ psimg s = Some s2.
  Proof.
    induction G as [|[y s] G IH]; intros G2 H x s2 Hin; cbn in H.
    - injection H as <-. destruct Hin.
    - destruct (psimg s) as [s2'|] eqn:E1; [|discriminate].
      destruct (pcimg G) as [G2'|] eqn:E2; [|discriminate].
      injection H as <-. destruct Hin as [E|Hin].
      + injection E as -> ->. exists s. split; [left; reflexivity | exact E1].
      + destruct (IH G2' eq_refl x s2 Hin) as [s0 [A B]].
        exists s0. split; [right; exact A | exact B].
  Qed.

  Lemma p_ctotal : forall (G : dp_ctx V Ty En1),
    (forall x s, In (x, s) G -> exists s2, psimg s = Some s2) ->
    exists G2, pcimg G = Some G2.
  Proof.
    induction G as [|[y s] G IH]; intros H; [exists []; reflexivity|].
    destruct (H y s (or_introl eq_refl)) as [s2 E1].
    destruct IH as [G2 E2]; [intros x s' Hin; apply (H x s'); right; exact Hin|].
    exists ((y, s2) :: G2). cbn. rewrite E1, E2. reflexivity.
  Qed.

  Lemma p_cts : forall c : list (V * Ty),
    pcimg (ts_ctx_to_col (En := En1) c) = Some (ts_ctx_to_col (En := En2) c).
  Proof.
    unfold ts_ctx_to_col.
    induction c as [|[x ty] c IH]; [reflexivity|]. cbn [map pcimg fst snd].
    rewrite IH. reflexivity.
  Qed.

  Lemma p_decl : forall (G : dp_ctx V Ty En1),
    ctx_declared FL G -> exists G2, pcimg G = Some G2.
  Proof.
    intros G Hd. apply p_ctotal. intros x s Hin.
    specialize (Hd x s Hin). rewrite p_tys1 in Hd.
    destruct s as [ty|e]; [exists (inl ty); reflexivity|].
    apply in_app_iff in Hd. destruct Hd as [Hd|Hd].
    - apply in_map_iff in Hd. destruct Hd as [z [Hz _]]. discriminate.
    - apply in_map_iff in Hd. destruct Hd as [z [Hz Hin2]]. injection Hz as Ez. subst e.
      destruct Hwf as [_ [_ [_ [_ [_ [_ [W7 _]]]]]]].
      destruct (has_key_lookup En1d _ _ (W7 z Hin2)) as [e2 He2].
      exists (inr e2). cbn. unfold map_en_img. rewrite He2. reflexivity.
  Qed.

  Lemma p_decl2 : forall (G : dp_ctx V Ty En1) G2,
    ctx_declared FL G -> pcimg G = Some G2 -> ctx_declared GL G2.
  Proof.
    intros G G2 Hd Hc x s2 Hin.
    destruct (p_cin G G2 Hc x s2 Hin) as [s [Hin1 Hs]].
    specialize (Hd x s Hin1). rewrite p_tys1 in Hd. rewrite p_tys2.
    destruct s as [ty|e].
    - cbn in Hs. injection Hs as <-. apply in_app_iff in Hd. apply in_app_iff.
      left. destruct Hd as [Hd|Hd].
      + apply in_map_iff in Hd. destruct Hd as [z [Hz Hz']].
        injection Hz as Ez. subst ty. apply in_map. rewrite <- Hts. exact Hz'.
      + apply in_map_iff in Hd. destruct Hd as [z [Hz _]]. discriminate.
    - cbn in Hs. destruct (map_en_img En1d M e) as [e2|] eqn:He2; [|discriminate].
      injection Hs as <-.
      apply in_app_iff. right. apply in_map.
      destruct Hwf as [_ [_ [_ [W4 _]]]].
      apply (W4 e e2). apply maps_to_in. apply (lk_some En1d). exact He2.
  Qed.

  Lemma p_ws : forall c (t t' : tm1), PV1 FL c t t' ->
    ctx_declared FL c /\ exists s, ks1 S1L c t = Some s /\ ks1 S1L c t' = Some s.
  Proof.
    intros c t t' H.
    exact (provable_well_sorted_proof _ _ _ _ _ _ _ _ _
             Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d _ c t t' H).
  Qed.

  (* ---- sorts of substituted images in J ---- *)

  Lemma p_subst_sort : forall c2 x en (r : tm2) (t : stm2) srt,
    has_sort obj_test D2 [] [(x, en)] t srt ->
    ks2 S2L c2 r = Some (inr en) ->
    (forall p, In p (term_objs t) -> In p L2) ->
    ks2 S2L c2 (term_subst1 Vd x r (sch_term_lift (Gen := Gen) (Sk := Sk) t))
      = Some (pconv srt).
  Proof.
    intros c2 x en r.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D2 [] [(x, en)] t srt ->
        ks2 S2L c2 r = Some (inr en) ->
        (forall p, In p (term_objs t) -> In p L2) ->
        ks2 S2L c2 (term_subst1 Vd x r (sch_term_lift (Gen := Gen) (Sk := Sk) t))
          = Some (pconv srt))
      _ _ _ _ _ _ _).
    - intros y srt H Hr _. apply hs_var1 in H. destruct H as [-> ->].
      cbn [sch_term_lift term_subst1].
      destruct (Vd x x) as [_|C]; [exact Hr | exfalso; apply C; reflexivity].
    - intros f args HF srt H Hr Ho.
      destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 pconv].
      apply (ksort_sym_intro _ _ _ _ (map inl dom)).
      + rewrite p_sym2. cbn in H1.
        rewrite (maps_to_lookup Symd _ _ _ H1). reflexivity.
      + cbn [term_objs] in Ho. clear H1 H. revert HF Ho.
        induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; cbn [map]; constructor.
        * inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had Hr).
          intros p Hp. apply Ho. apply in_or_app. left. exact Hp.
        * apply IH; [inversion HF; assumption|].
          intros p Hp. apply Ho. apply in_or_app. right. exact Hp.
    - intros a arg IH srt H Hr Ho.
      destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 pconv].
      apply (ksort_att_intro _ _ _ _ (inr en')).
      + rewrite p_att2. cbn in H1.
        rewrite (maps_to_lookup Att2d _ _ _ H1). reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros k arg IH srt H Hr Ho.
      destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [-> [H1 H2]]]].
      cbn [sch_term_lift term_subst1 pconv].
      apply (ksort_fk_intro _ _ _ _ (inr e1)).
      + rewrite p_fk2. cbn in H1.
        rewrite (maps_to_lookup Fk2d _ _ _ H1). reflexivity.
      + exact (IH _ H2 Hr Ho).
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt H _ Ho. apply hs_obj_inv in H. subst srt.
      cbn [sch_term_lift term_subst1 pconv].
      apply ksort_obj_intro. apply lkO_in. apply Ho. left. reflexivity.
  Qed.

  Lemma p_cong : forall (G2 : dp_ctx V Ty En2) x en (r r' : tm2),
    ctx_declared GL G2 ->
    ks2 S2L G2 r = Some (inr en) -> ks2 S2L G2 r' = Some (inr en) ->
    PV2 GL G2 r r' ->
    forall (t : stm2) srt, has_sort obj_test D2 [] [(x, en)] t srt ->
    (forall p, In p (term_objs t) -> In p L2) ->
    PV2 GL G2 (term_subst1 Vd x r (sch_term_lift (Gen := Gen) (Sk := Sk) t))
              (term_subst1 Vd x r' (sch_term_lift (Gen := Gen) (Sk := Sk) t)).
  Proof.
    intros G2 x en r r' Hd Hr Hr' Hp.
    refine (term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
      (fun t => forall srt, has_sort obj_test D2 [] [(x, en)] t srt ->
        (forall p, In p (term_objs t) -> In p L2) ->
        PV2 GL G2 (term_subst1 Vd x r (sch_term_lift (Gen := Gen) (Sk := Sk) t))
                  (term_subst1 Vd x r' (sch_term_lift (Gen := Gen) (Sk := Sk) t)))
      _ _ _ _ _ _ _).
    - intros y srt H _. apply hs_var1 in H. destruct H as [-> _].
      cbn [sch_term_lift term_subst1].
      destruct (Vd x x) as [_|C]; [exact Hp | exfalso; apply C; reflexivity].
    - intros f args HF srt H Ho.
      pose proof (p_subst_sort G2 x en r _ _ H Hr Ho) as S1.
      pose proof (p_subst_sort G2 x en r' _ _ H Hr' Ho) as S2.
      destruct (hs_sym_inv _ _ _ _ _ _ _ H) as [dom [cod [-> [_ H2]]]].
      cbn [sch_term_lift term_subst1] in S1, S2 |- *.
      eapply pv_sym; [exact Hd | | exact S1 | exact S2].
      cbn [term_objs] in Ho. clear S1 S2 H. revert HF Ho.
      induction H2 as [|a d0 l0 dl Had _ IH]; intros HF Ho; cbn [map]; constructor.
      + inversion HF as [|? ? Ha _]; subst. apply (Ha _ Had).
        intros p Hq. apply Ho. apply in_or_app. left. exact Hq.
      + apply IH; [inversion HF; assumption|].
        intros p Hq. apply Ho. apply in_or_app. right. exact Hq.
    - intros a arg IH srt H Ho.
      pose proof (p_subst_sort G2 x en r _ _ H Hr Ho) as S1.
      pose proof (p_subst_sort G2 x en r' _ _ H Hr' Ho) as S2.
      destruct (hs_att_inv _ _ _ _ _ _ _ H) as [en' [ty [-> [_ H2]]]].
      cbn [sch_term_lift term_subst1] in S1, S2 |- *.
      eapply pv_att; [exact (IH _ H2 Ho) | exact S1 | exact S2].
    - intros k arg IH srt H Ho.
      pose proof (p_subst_sort G2 x en r _ _ H Hr Ho) as S1.
      pose proof (p_subst_sort G2 x en r' _ _ H Hr' Ho) as S2.
      destruct (hs_fk_inv _ _ _ _ _ _ _ H) as [e1 [e2 [-> [_ H2]]]].
      cbn [sch_term_lift term_subst1] in S1, S2 |- *.
      eapply pv_fk; [exact (IH _ H2 Ho) | exact S1 | exact S2].
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty srt H Ho.
      pose proof (p_subst_sort G2 x en r _ _ H Hr Ho) as S1.
      cbn [sch_term_lift term_subst1] in S1 |- *. eapply pv_refl; [exact Hd | exact S1].
  Qed.

  Lemma p_cong_path : forall path e0 e (r r' : tm2) c,
    pathty (sch_fks (map_dst M)) path e0 e ->
    ks2 S2L c r = Some (inr e0) -> ks2 S2L c r' = Some (inr e0) ->
    PV2 GL c r r' ->
    PV2 GL c (apply_path path r) (apply_path path r').
  Proof.
    induction path as [|k p IH]; intros e0 e r r' c Hp Hr Hr' H.
    - exact H.
    - destruct Hp as [e1 [Hm Hp]].
      change (apply_path (k :: p) r) with (apply_path p (t_fk k r)).
      change (apply_path (k :: p) r') with (apply_path p (t_fk k r')).
      assert (K : ks2 S2L c (t_fk k r) = Some (inr e1))
        by (eapply ksort_fk_intro; [exact (p_HLJ2 _ _ _ Hm) | exact Hr]).
      assert (K' : ks2 S2L c (t_fk k r') = Some (inr e1))
        by (eapply ksort_fk_intro; [exact (p_HLJ2 _ _ _ Hm) | exact Hr']).
      apply (IH e1 e (t_fk k r) (t_fk k r') c Hp K K').
      eapply pv_fk; [exact H | exact K | exact K'].
  Qed.

  (* ---- the core: translation keeps sorts ---- *)

  Lemma p_core : forall (c : dp_ctx V Ty En1) c2, pcimg c = Some c2 ->
    forall (t : tm1) s, ks1 S1L c t = Some s ->
    exists u s2, tr t = tr_ok u /\ psimg s = Some s2 /\ ks2 S2L c2 u = Some s2.
  Proof.
    intros c c2 Hc.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall s, ks1 S1L c t = Some s ->
        exists u s2, tr t = tr_ok u /\ psimg s = Some s2 /\ ks2 S2L c2 u = Some s2)
      _ _ _ _ _ _ _).
    - intros x s H. exists (t_var x).
      rewrite (p_cvar c c2 Hc S1L S2L x).
      rewrite H. destruct (psimg s) as [s2|] eqn:E.
      + exists s2. split; [reflexivity | split; reflexivity].
      + destruct s as [ty|e]; [discriminate|].
        exfalso. clear -Hc H E.
        revert c2 Hc. induction c as [|[y s'] c IH]; intros c2 Hc;
          [discriminate|].
        cbn in H, Hc. destruct (Vd x y).
        * injection H as ->. rewrite E in Hc. discriminate.
        * destruct (psimg s'); [|discriminate].
          destruct (pcimg c) eqn:E2; [|discriminate]. exact (IH H _ eq_refl).
    - intros f args HF s H.
      destruct (ksort_sym_inv _ _ _ _ _ H) as [ss [H1 H2]].
      rewrite p_sym1 in H1.
      destruct (assoc_lookup Symd f (sig_syms (ts_sig (sch_ts (map_src M)))))
        as [[d cod]|] eqn:Ea; [|discriminate].
      injection H1 as <- <-.
      assert (A : exists us, trl args = inl us /\
                 Forall2 (fun u x => ks2 S2L c2 u = Some x) us (map inl d)).
      { clear H Ea. revert d H2.
        induction HF as [|a0 l0 Ha _ IH]; intros d H2.
        - destruct d; inversion H2. exists []. split; constructor.
        - destruct d as [|ty d]; inversion H2; subst.
          destruct (Ha _ H3) as [u0 [s0 [Hu0 [Hs0 Hk0]]]].
          cbn in Hs0. injection Hs0 as <-.
          destruct (IH d H5) as [us [Hus Hf]].
          exists (u0 :: us). cbn [trlG]. rewrite Hu0, Hus.
          split; [reflexivity | constructor; assumption]. }
      destruct A as [us [Hus Hf]].
      exists (t_sym f us), (inl cod). rewrite (tr_symX Vd Fk1d Att1d M), Hus.
      split; [reflexivity | split; [reflexivity|]].
      apply (ksort_sym_intro _ _ _ _ (map inl d)); [|exact Hf].
      rewrite p_sym2. rewrite <- Hts, Ea. reflexivity.
    - intros a arg IH s H.
      destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      rewrite p_att1 in H1.
      destruct (assoc_lookup Att1d a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
        [|discriminate].
      injection H1 as <- <-.
      destruct (att_step (En1d := En1d) (Hwf := Hwf) a en ty Ea)
        as [img [Himg [Hin [Hen Hhs]]]].
      destruct (IH _ H2) as [r [s2 [Hr [Hs2 Hk]]]].
      cbn in Hs2. rewrite Hen in Hs2. injection Hs2 as <-.
      exists (term_subst1 Vd (ai_var img) r (sch_term_lift (ai_term img))), (inl ty).
      split; [cbn [map_trans_term]; rewrite Hr, Himg; reflexivity|].
      split; [reflexivity|].
      exact (p_subst_sort c2 _ _ r _ _ Hhs Hk (fun p Hp => HA a img p Hin Hp)).
    - intros k arg IH s H.
      destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
      rewrite p_fk1 in H1.
      destruct (assoc_lookup Fk1d k (sch_fks (map_src M))) as [[a b]|] eqn:Ea;
        [|discriminate].
      injection H1 as <- <-.
      destruct (fk_step' (En1d := En1d) java_tys obj_test fk_var M Hwf k a b Ea)
        as [st [path [t2 [Hfk [Hsa [Hb2 Hhs]]]]]].
      destruct (IH _ H2) as [u' [s2 [Hu [Hs2 Hk]]]].
      cbn in Hs2. rewrite Hsa in Hs2. injection Hs2 as <-.
      exists (apply_path path u'), (inr t2).
      split; [cbn [map_trans_term]; rewrite Hu, Hfk; reflexivity|].
      split; [cbn; rewrite Hb2; reflexivity|].
      destruct (pathA obj_test (dst_decls java_tys M) path (t_var fk_var) _ _ Hhs)
        as [e0 [Hv Hp]].
      destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
      injection E2 as <-.
      exact (pathB S2L (sch_fks (map_dst M)) p_HLJ2 path e0 t2 u' c2 Hp Hk).
    - intros g s H. cbn [kb_sort] in H. rewrite lkX in H by discriminate.
      rewrite ks_gen in H.
      destruct (assoc_lookup Gend g (col_gens (inst_collage I))) as [e|] eqn:E;
        [|discriminate].
      cbn in H. injection H as <-.
      assert (E' : assoc_lookup Gend g (inst_gens I) = Some e) by exact E.
      destruct (lk_gen_forall2 _ (map_en_img En1d M) _ _ Hg g e E')
        as [e' [E2 E3]].
      exists (t_gen g), (inr e'). split; [reflexivity|].
      split; [cbn; rewrite E3; reflexivity|].
      cbn [kb_sort]. rewrite lkX by discriminate. rewrite ks_gen.
      assert (E4 : assoc_lookup Gend g (col_gens (inst_collage J)) = Some e')
        by exact E2.
      rewrite E4. reflexivity.
    - intros sk s H. cbn [kb_sort] in H. rewrite lkX in H by discriminate.
      rewrite ks_sk in H.
      destruct (assoc_lookup Skd sk (col_sks (inst_collage I))) as [t|] eqn:E;
        [|discriminate].
      cbn in H. injection H as <-.
      exists (t_sk sk), (inl t). split; [reflexivity|]. split; [reflexivity|].
      cbn [kb_sort]. rewrite lkX by discriminate. rewrite ks_sk.
      assert (E4 : assoc_lookup Skd sk (col_sks (inst_collage J)) = Some t).
      { change (col_sks (inst_collage J)) with ([] ++ inst_sks J).
        rewrite Hsk. exact E. }
      rewrite E4. reflexivity.
    - intros o ty s H. apply ksort_obj_inv in H. apply lkO_out in H.
      destruct H as [E Hin]. injection E as Es. subst s.
      exists (t_obj o ty), (inl ty). split; [reflexivity|]. split; [reflexivity|].
      apply ksort_obj_intro. apply lkO_in. apply HL. exact Hin.
  Qed.

  (* ---- translation and the lifts ---- *)

  Lemma p_tr_ts : forall t : term V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj,
    tr (col_ts_lift (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk) t)
    = tr_ok (col_ts_lift t).
  Proof.
    refine (term_induction_proof V Ty Sym Empty_set Empty_set Empty_set Empty_set Obj
      (fun t => tr (col_ts_lift (Fk := Fk1) (Att := Att1) (Gen := Gen) (Sk := Sk) t)
                = tr_ok (col_ts_lift t)) _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [col_ts_lift]. rewrite (tr_symX Vd Fk1d Att1d M).
      assert (E : trl (map col_ts_lift args) = inl (map col_ts_lift args)).
      { induction HF as [|a l Ha _ IH]; [reflexivity|].
        cbn [map trlG]. rewrite Ha, IH. reflexivity. }
      rewrite E. reflexivity.
    - intros a. destruct a.
    - intros a. destruct a.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty. reflexivity.
  Qed.

  Lemma p_TRL : forall (g : stm1) g', tr0 g = tr_ok g' ->
    tr (col_sch_lift (Gen := Gen) (Sk := Sk) g)
    = tr_ok (col_sch_lift (Gen := Gen) (Sk := Sk) g').
  Proof.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Empty_set Empty_set Obj
      (fun g => forall g', tr0 g = tr_ok g' ->
        tr (col_sch_lift (Gen := Gen) (Sk := Sk) g)
        = tr_ok (col_sch_lift (Gen := Gen) (Sk := Sk) g')) _ _ _ _ _ _ _).
    - intros x g' H. cbn [map_trans_term] in H. injection H as <-. reflexivity.
    - intros f args HF g' H. rewrite (tr_symX Vd Fk1d Att1d M) in H.
      destruct (trlG Vd Fk1d Att1d M args) as [gs|e] eqn:Eg; [|discriminate].
      injection H as <-.
      cbn [col_sch_lift]. rewrite (tr_symX Vd Fk1d Att1d M).
      assert (K : trl (map (col_sch_lift (Gen := Gen) (Sk := Sk)) args)
                  = inl (map (col_sch_lift (Gen := Gen) (Sk := Sk)) gs)).
      { revert gs Eg. induction HF as [|a l Ha _ IH]; intros gs Eg.
        - cbn in Eg. injection Eg as <-. reflexivity.
        - cbn [trlG] in Eg.
          destruct (tr0 a) as [a2|e] eqn:Ea; [|discriminate].
          destruct (trlG Vd Fk1d Att1d M l) as [l2|e] eqn:El; [|discriminate].
          injection Eg as <-. cbn [map trlG].
          rewrite (Ha _ eq_refl), (IH _ eq_refl). reflexivity. }
      rewrite K. reflexivity.
    - intros a u IH g' H. cbn [map_trans_term] in H.
      destruct (tr0 u) as [u2|e] eqn:Eu; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ea; [|discriminate].
      injection H as <-.
      cbn [col_sch_lift map_trans_term]. rewrite (IH _ eq_refl), Ea.
      rewrite (lift_subst1 Vd), lift_stl. reflexivity.
    - intros k u IH g' H. cbn [map_trans_term] in H.
      destruct (tr0 u) as [u2|e] eqn:Eu; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[x path]|] eqn:Ek; [|discriminate].
      injection H as <-.
      cbn [col_sch_lift map_trans_term]. rewrite (IH _ eq_refl), Ek.
      rewrite lift_path. reflexivity.
    - intros g. destruct g.
    - intros g. destruct g.
    - intros o ty g' H. cbn [map_trans_term] in H. injection H as <-. reflexivity.
  Qed.

  Definition psg2 (sg : V -> tm1) : V -> tm2 :=
    fun y => match tr (sg y) with tr_ok v => v | tr_err _ => t_var y end.

  Lemma p_tr_subst : forall (sg : V -> tm1) (t : tm1) u ut,
    tr (tm_subst sg t) = tr_ok u -> tr t = tr_ok ut -> u = tm_subst (psg2 sg) ut.
  Proof.
    intros sg.
    refine (term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
      (fun t => forall u ut, tr (tm_subst sg t) = tr_ok u -> tr t = tr_ok ut ->
         u = tm_subst (psg2 sg) ut) _ _ _ _ _ _ _).
    - intros y u ut H1 H2. cbn [tm_subst] in H1. cbn [map_trans_term] in H2.
      injection H2 as <-. cbn [tm_subst]. unfold psg2. rewrite H1. reflexivity.
    - intros f args HF u ut H1 H2. rewrite tm_subst_symG in H1.
      rewrite (tr_symX Vd Fk1d Att1d M) in H1, H2.
      destruct (trl (map (tm_subst sg) args)) as [us|] eqn:E1; [|discriminate].
      injection H1 as <-.
      destruct (trl args) as [uts|] eqn:E2; [|discriminate].
      injection H2 as <-.
      rewrite tm_subst_symG. f_equal.
      revert us uts E1 E2. induction HF as [|a al Ha _ IH]; intros us uts E1 E2.
      + cbn in E1, E2. injection E1 as <-. injection E2 as <-. reflexivity.
      + cbn [map trlG] in E1, E2.
        destruct (tr (tm_subst sg a)) as [ra|] eqn:Ea; [|discriminate].
        destruct (trl (map (tm_subst sg) al)) as [ras|] eqn:Eal; [|discriminate].
        injection E1 as <-.
        destruct (tr a) as [rb|] eqn:Eb; [|discriminate].
        destruct (trl al) as [rbs|] eqn:Ebl; [|discriminate].
        injection E2 as <-.
        cbn [map]. f_equal; [exact (Ha _ _ eq_refl eq_refl) | exact (IH _ _ eq_refl eq_refl)].
    - intros a arg IH u ut H1 H2. cbn [tm_subst] in H1.
      cbn [map_trans_term] in H1, H2.
      destruct (tr (tm_subst sg arg)) as [r|] eqn:E1; [|discriminate].
      destruct (tr arg) as [rx|] eqn:E2; [|discriminate].
      destruct (map_att_img Att1d M a) as [img|] eqn:Ei; [|discriminate].
      injection H1 as <-. injection H2 as <-.
      destruct (img_has_sort_att (Hwf := Hwf) a img Ei) as [ty Hhs].
      rewrite (subst_comm_lift Vd obj_test D2 (psg2 sg) _ _ rx _ _ Hhs).
      rewrite (IH _ _ eq_refl eq_refl). reflexivity.
    - intros k arg IH u ut H1 H2. cbn [tm_subst] in H1.
      cbn [map_trans_term] in H1, H2.
      destruct (tr (tm_subst sg arg)) as [r|] eqn:E1; [|discriminate].
      destruct (tr arg) as [rx|] eqn:E2; [|discriminate].
      destruct (map_fk_img Fk1d M k) as [[st path]|] eqn:Ei; [|discriminate].
      injection H1 as <-. injection H2 as <-.
      rewrite subst_path. rewrite (IH _ _ eq_refl eq_refl). reflexivity.
    - intros g u ut H1 H2. cbn in H1, H2. injection H1 as <-. injection H2 as <-.
      reflexivity.
    - intros g u ut H1 H2. cbn in H1, H2. injection H1 as <-. injection H2 as <-.
      reflexivity.
    - intros o ty u ut H1 H2. cbn in H1, H2. injection H1 as <-. injection H2 as <-.
      reflexivity.
  Qed.

  (* ---- source shapes ---- *)

  Lemma p_src_att : forall c a (x : tm1) s, ks1 S1L c (t_att a x) = Some s ->
    exists en ty img, s = inl ty /\ ks1 S1L c x = Some (inr en)
      /\ map_att_img Att1d M a = Some img /\ In (a, img) (map_atts M)
      /\ map_en_img En1d M en = Some (ai_en img)
      /\ has_sort obj_test D2 [] [(ai_var img, ai_en img)] (ai_term img) (s_ty ty).
  Proof.
    intros c a x s H.
    destruct (ksort_att_inv _ _ _ _ _ H) as [s1 [H1 H2]].
    rewrite p_att1 in H1.
    destruct (assoc_lookup Att1d a (sch_atts (map_src M))) as [[en ty]|] eqn:Ea;
      [|discriminate].
    injection H1 as <- <-.
    destruct (att_step (En1d := En1d) (Hwf := Hwf) a en ty Ea)
      as [img [Himg [Hin [Hen Hhs]]]].
    exists en, ty, img. split; [reflexivity|]. split; [exact H2|].
    split; [exact Himg|]. split; [exact Hin|]. split; [exact Hen | exact Hhs].
  Qed.

  Lemma p_src_fk : forall c k (x : tm1) s, ks1 S1L c (t_fk k x) = Some s ->
    exists a st path t2, ks1 S1L c x = Some (inr a)
      /\ map_fk_img Fk1d M k = Some (st, path)
      /\ map_en_img En1d M a = Some st
      /\ pathty (sch_fks (map_dst M)) path st t2.
  Proof.
    intros c k x s H.
    destruct (ksort_fk_inv _ _ _ _ _ H) as [s1 [H1 H2]].
    rewrite p_fk1 in H1.
    destruct (assoc_lookup Fk1d k (sch_fks (map_src M))) as [[a b]|] eqn:Ea;
      [|discriminate].
    injection H1 as <- <-.
    destruct (fk_step' (En1d := En1d) java_tys obj_test fk_var M Hwf k a b Ea)
      as [st [path [t2 [Hfk [Hsa [_ Hhs]]]]]].
    destruct (pathA obj_test (dst_decls java_tys M) path (t_var fk_var) _ _ Hhs)
      as [e0 [Hv Hp]].
    destruct (my_hs_var1 obj_test (dst_decls java_tys M) _ _ _ _ Hv) as [_ E2].
    injection E2 as <-.
    exists a. do 3 eexists. split; [exact H2|]. split; [exact Hfk|].
    split; eassumption.
  Qed.

  (* ---- provable equality ---- *)

  Lemma p_refl : forall c G2 (t : tm1) s u, pcimg c = Some G2 ->
    ctx_declared FL c -> ks1 S1L c t = Some s -> tr t = tr_ok u ->
    PV2 GL G2 u u.
  Proof.
    intros c G2 t s u Hc Hd Hs Hu.
    destruct (p_core c G2 Hc t s Hs) as [u0 [s2 [Hu0 [_ Hk]]]].
    rewrite Hu in Hu0. injection Hu0 as <-.
    eapply pv_refl; [exact (p_decl2 c G2 Hd Hc) | exact Hk].
  Qed.

  Lemma p_main : forall c (t t' : tm1), PV1 FL c t t' ->
    forall G2 u u', pcimg c = Some G2 -> tr t = tr_ok u -> tr t' = tr_ok u' ->
    PV2 GL G2 u u'.
  Proof.
    intros c t t' H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' H1 IH1 H2 IH2
                   | c l0 r0 s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a x x' s Hx IH H1 H2 | c k x x' s Hx IH H1 H2
                   | gamma theta x x' sg Hx IH Hd Hm | c
                   | c x y xs ys _ IH _ IH2]
      using pv_mut with (P0 := fun c ts us _ => forall G2 rs rs',
        pcimg c = Some G2 -> trl ts = inl rs -> trl us = inl rs' ->
        provable_args Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d GL G2 rs rs');
      intros G2 u u' Hc Hu Hu'.
    - (* refl *)
      rewrite Hu in Hu'. injection Hu' as <-. exact (p_refl c G2 t s u Hc Hd Hs Hu).
    - (* symm *)
      apply pv_symm. exact (IH G2 u' u Hc Hu' Hu).
    - (* trans *)
      destruct (p_ws c t t' H1) as [Hd [s [Hs1 Hs2]]].
      destruct (p_core c G2 Hc t' s Hs2) as [w [s2 [Hw _]]].
      eapply pv_trans; [exact (IH1 G2 u w Hc Hu Hw) | exact (IH2 G2 w u' Hc Hw Hu')].
    - (* ax *)
      pose proof Hin as Hin0.
      cbn [with_lits kb_eqs col_to_kb inst_collage col_eqs sch_collage] in Hin0.
      apply in_map_iff in Hin0. destruct Hin0 as [ce [Ece Hce]].
      apply in_app_iff in Hce. destruct Hce as [Hce|Hce];
        [apply in_app_iff in Hce; destruct Hce as [Hce|Hce]|].
      + (* schema equation *)
        apply in_map_iff in Hce. destruct Hce as [e [Ee He]]. subst ce.
        unfold col_eq_to_kb, sch_eq_to_col in Ece.
        cbn [ceq_ctx ceq_lhs ceq_rhs] in Ece.
        injection Ece as Ec El Er. subst c l0 r0.
        rewrite Hsch in He.
        destruct (HLr e He) as [en2 [l2 [r2 [Hen [Hl [Hr Hp]]]]]].
        rewrite (p_TRL _ _ Hl) in Hu. injection Hu as <-.
        rewrite (p_TRL _ _ Hr) in Hu'. injection Hu' as <-.
        cbn in Hc. rewrite Hen in Hc. cbn in Hc. injection Hc as <-.
        exact (LIFTall (Gend := Gend) (Skd := Skd) (map_dst M) J HJ L2 _ _ _ Hp).
      + (* typeside equation *)
        apply in_map_iff in Hce. destruct Hce as [e [Ee He]]. subst ce.
        unfold col_eq_to_kb, ts_eq_to_col in Ece.
        cbn [ceq_ctx ceq_lhs ceq_rhs] in Ece.
        injection Ece as Ec El Er. subst c l0 r0.
        destruct (p_core _ G2 Hc _ s H1) as [w1 [s2 [Ew1 [Es1 K1]]]].
        destruct (p_core _ G2 Hc _ s H2) as [w2 [s3 [Ew2 [Es2 K2]]]].
        rewrite Es1 in Es2. injection Es2 as <-.
        rewrite Hu in Ew1. injection Ew1 as <-. rewrite Hu' in Ew2. injection Ew2 as <-.
        pose proof (p_decl2 _ G2 Hd Hc) as Hd2.
        rewrite p_tr_ts in Hu, Hu'. injection Hu as <-. injection Hu' as <-.
        rewrite p_cts in Hc. injection Hc as <-.
        eapply pv_ax; [ | exact Hd2 | exact K1 | exact K2].
        cbn [with_lits kb_eqs col_to_kb inst_collage col_eqs sch_collage].
        apply in_map_iff. exists (ts_eq_to_col e). split; [reflexivity|].
        apply in_or_app. left. apply in_or_app. right. apply in_map.
        rewrite HJ, <- Hts, <- Hsch. exact He.
      + (* instance equation *)
        apply in_map_iff in Hce. destruct Hce as [q [Eq Hq]]. subst ce.
        unfold col_eq_to_kb, inst_eq_to_col in Ece.
        cbn [ceq_ctx ceq_lhs ceq_rhs] in Ece.
        injection Ece as Ec El Er. subst c l0 r0.
        destruct (Proofs.sigma_pw_trans_prov.F2_in _ _ _ q Heqs Hq)
          as [q' [Hq' [El' Er']]].
        cbn in Hc. injection Hc as <-.
        destruct (p_core [] [] eq_refl _ s H1) as [w1 [s2 [Ew1 [Es1 K1]]]].
        destruct (p_core [] [] eq_refl _ s H2) as [w2 [s3 [Ew2 [Es2 K2]]]].
        rewrite Es1 in Es2. injection Es2 as <-.
        rewrite El' in Ew1. injection Ew1 as <-. rewrite Er' in Ew2. injection Ew2 as <-.
        rewrite El' in Hu. injection Hu as <-. rewrite Er' in Hu'. injection Hu' as <-.
        eapply pv_ax; [ | intros ? ? [] | exact K1 | exact K2].
        cbn [with_lits kb_eqs col_to_kb inst_collage col_eqs sch_collage].
        apply in_map_iff. exists (inst_eq_to_col q'). split; [reflexivity|].
        apply in_or_app. right. apply in_map. exact Hq'.
    - (* sym *)
      rewrite (tr_symX Vd Fk1d Att1d M) in Hu, Hu'.
      destruct (trl ts) as [rs|] eqn:E1; [|discriminate]. injection Hu as <-.
      destruct (trl us) as [rs'|] eqn:E2; [|discriminate]. injection Hu' as <-.
      destruct (p_core c G2 Hc _ s H1) as [w1 [s2 [Ew1 [Es1 K1]]]].
      destruct (p_core c G2 Hc _ s H2) as [w2 [s3 [Ew2 [Es2 K2]]]].
      rewrite Es1 in Es2. injection Es2 as <-.
      rewrite (tr_symX Vd Fk1d Att1d M), E1 in Ew1. injection Ew1 as <-.
      rewrite (tr_symX Vd Fk1d Att1d M), E2 in Ew2. injection Ew2 as <-.
      eapply pv_sym; [exact (p_decl2 c G2 Hd Hc)
                     | exact (IH G2 rs rs' Hc eq_refl eq_refl) | exact K1 | exact K2].
    - (* att *)
      destruct (p_src_att c a x s H1)
        as [en [ty [img [Es [Kx [Ei [Hin [Hen Hhs]]]]]]]].
      destruct (p_src_att c a x' s H2)
        as [en' [ty' [img' [_ [Kx' [Ei' [_ [Hen' _]]]]]]]].
      rewrite Ei in Ei'. injection Ei' as <-.
      destruct (p_core c G2 Hc x _ Kx) as [r [s2 [Er [Es2 K]]]].
      cbn in Es2. rewrite Hen in Es2. injection Es2 as <-.
      destruct (p_core c G2 Hc x' _ Kx') as [r' [s3 [Er' [Es3 K']]]].
      cbn in Es3. rewrite Hen' in Es3. injection Es3 as <-.
      assert (E : tr (t_att a x) =
                  tr_ok (term_subst1 Vd (ai_var img) r (sch_term_lift (ai_term img))))
        by (cbn [map_trans_term]; rewrite Er, Ei; reflexivity).
      assert (E' : tr (t_att a x') =
                  tr_ok (term_subst1 Vd (ai_var img) r' (sch_term_lift (ai_term img))))
        by (cbn [map_trans_term]; rewrite Er', Ei; reflexivity).
      rewrite E in Hu. injection Hu as <-. rewrite E' in Hu'. injection Hu' as <-.
      destruct (p_ws c x x' Hx) as [Hd _].
      exact (p_cong G2 _ _ r r' (p_decl2 c G2 Hd Hc) K K'
               (IH G2 r r' Hc Er Er') _ _ Hhs (fun p Hp => HA a img p Hin Hp)).
    - (* fk *)
      destruct (p_src_fk c k x s H1) as [a1 [st [path [t2 [Kx [Ei [Ha1 Hpt]]]]]]].
      destruct (p_src_fk c k x' s H2)
        as [a2 [st' [path' [t2' [Kx' [Ei' [Ha2 _]]]]]]].
      rewrite Ei in Ei'. injection Ei' as <- <-.
      destruct (p_core c G2 Hc x _ Kx) as [r [s2 [Er [Es2 K]]]].
      cbn in Es2. rewrite Ha1 in Es2. injection Es2 as <-.
      destruct (p_core c G2 Hc x' _ Kx') as [r' [s3 [Er' [Es3 K']]]].
      cbn in Es3. rewrite Ha2 in Es3. injection Es3 as <-.
      assert (E : tr (t_fk k x) = tr_ok (apply_path path r))
        by (cbn [map_trans_term]; rewrite Er, Ei; reflexivity).
      assert (E' : tr (t_fk k x') = tr_ok (apply_path path r'))
        by (cbn [map_trans_term]; rewrite Er', Ei; reflexivity).
      rewrite E in Hu. injection Hu as <-. rewrite E' in Hu'. injection Hu' as <-.
      exact (p_cong_path path st t2 r r' G2 Hpt K K' (IH G2 r r' Hc Er Er')).
    - (* subst *)
      destruct (p_ws theta x x' Hx) as [Hdt [s [Ks Ks']]].
      destruct (p_decl theta Hdt) as [th2 Hth].
      destruct (p_core theta th2 Hth x s Ks) as [ux [s2 [Ex _]]].
      destruct (p_core theta th2 Hth x' s Ks') as [ux' [s3 [Ex' _]]].
      rewrite (p_tr_subst sg x u ux Hu Ex), (p_tr_subst sg x' u' ux' Hu' Ex').
      apply pv_subst with (theta := th2).
      + exact (IH th2 ux ux' Hth Ex Ex').
      + exact (p_decl2 gamma G2 Hd Hc).
      + intros y s4 Hy. unfold sort_of in Hy |- *.
        rewrite (p_cvar theta th2 Hth S1L S2L y) in Hy.
        destruct (ks1 S1L theta (t_var y)) as [s5|] eqn:E5; [|discriminate].
        pose proof (Hm y s5 E5) as Hs5.
        destruct (p_core gamma G2 Hc (sg y) s5 Hs5) as [w [s6 [Ew [Es6 Kw]]]].
        rewrite Hy in Es6. injection Es6 as <-. unfold psg2. rewrite Ew. exact Kw.
    - (* nil *)
      cbn in Hu, Hu'. injection Hu as <-. injection Hu' as <-. constructor.
    - (* cons *)
      cbn [trlG] in Hu, Hu'.
      destruct (tr x) as [rx|] eqn:Ex; [|discriminate].
      destruct (trl xs) as [rxs|] eqn:Exs; [|discriminate]. injection Hu as <-.
      destruct (tr y) as [ry|] eqn:Ey; [|discriminate].
      destruct (trl ys) as [rys|] eqn:Eys; [|discriminate]. injection Hu' as <-.
      constructor; [exact (IH G2 rx ry Hc eq_refl eq_refl)
                   | exact (IH2 G2 rxs rys Hc eq_refl eq_refl)].
  Qed.
End Pres.

(* ------------------------------------------------------------------ *)
(* The named Prop pa_pres_core, and the gap pw_ty_gap_pres.            *)
(* ------------------------------------------------------------------ *)

Lemma pa_pres_core_proof : pa_pres_core.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od java_tys obj_test fk_var
    dv d fuel M I TI o tau Hset.
  destruct Hset as (Hws & _ & Hts & Hwf & Hre & _ & Hiwf & Hsch & _ & _ & Hsgt).
  assert (Hsp : Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I
                = Spec.sigma_pres.sp_ok (Spec.sigma_tables.sgt_out_pres o)).
  { unfold Spec.sigma_tables.sigma_tables in Hsgt.
    destruct (Spec.sigma_pres.sigma_pres Vd E1d F1d A1d M I) as [J|e];
      [|discriminate].
    repeat match type of Hsgt with
           | context [match ?x with _ => _ end] => destruct x
           end; try discriminate.
    injection Hsgt as <-. reflexivity. }
  destruct (proj1 (sigma_pres_ok_iff_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
              Gen Sk Obj Vd E1d F1d A1d M I _) Hsp)
    as (HJ & Hsk & Hg & Heqs).
  cbv zeta. intros L1 HF1.
  set (J := sgt_out_pres o) in *.
  assert (Hall : forall e, In e (sch_eqs (map_src M)) -> exists W,
    (forall b, In b W -> lit_ok java_tys obj_test (map_dst M) b) /\
    exists en2 l2 r2, map_en_img E1d M (sch_eq_en e) = Some en2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_lhs e) = tr_ok l2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_rhs e) = tr_ok r2
      /\ provable Vd Tyd Syd F2d A2d Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec Od E2d
           (with_lits (sch_theory (map_dst M)) W) [(sch_eq_var e, inr en2)] l2 r2).
  { intros e He. destruct (Hre e He) as [en2 [l2 [r2 [A [B [C [W [HW D]]]]]]]].
    exists W. split; [rewrite Forall_forall in HW; exact HW|].
    exists en2, l2, r2. split; [exact A|]. split; [exact B|].
    split; [exact C | exact D]. }
  destruct (p_collect _ _ _ Hall) as [Wall [HWq HW]].
  set (AO := flat_map (fun q => term_objs (ai_term (snd q))) (map_atts M)).
  set (L2 := L1 ++ col_objs (inst_collage I) ++ AO ++ Wall).
  assert (HL : forall p, In p (col_objs (inst_collage I)) \/ In p L1 -> In p L2).
  { intros p [Hp|Hp]; unfold L2; apply in_or_app;
      [right; apply in_or_app; left | left]; exact Hp. }
  assert (HA : forall a img p, In (a, img) (map_atts M) ->
            In p (term_objs (ai_term img)) -> In p L2).
  { intros a img p H1 H2. unfold L2. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. left.
    unfold AO. apply in_flat_map. exists (a, img). split; assumption. }
  assert (HLr : forall e, In e (sch_eqs (map_src M)) ->
    exists en2 l2 r2, map_en_img E1d M (sch_eq_en e) = Some en2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_lhs e) = tr_ok l2
      /\ map_trans_term (Gen := Empty_set) (Sk := Empty_set) Vd F1d A1d M
           (sch_eq_rhs e) = tr_ok r2
      /\ provable Vd Tyd Syd F2d A2d Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec Od E2d
           (with_lits (sch_theory (map_dst M)) L2) [(sch_eq_var e, inr en2)] l2 r2).
  { intros e He. destruct (HW e He) as [W [Hi [en2 [l2 [r2 [A [B [C D]]]]]]]].
    exists en2, l2, r2. split; [exact A|]. split; [exact B|]. split; [exact C|].
    apply (pv_litsM _ W L2); [|exact D].
    intros q Hq. unfold L2. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. exact (Hi q Hq). }
  exists L2. split.
  - assert (ETs : sch_ts (map_src M) = sch_ts (inst_sch J)) by (rewrite HJ; exact Hts).
    apply Forall_forall. intros p Hp. unfold L2 in Hp.
    apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
    + rewrite Forall_forall in HF1. apply (lok_ts java_tys obj_test (inst_sch I));
        [rewrite Hsch; exact ETs | exact (HF1 p Hp)].
    + apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
      * unfold col_objs in Hp. apply in_flat_map in Hp. destruct Hp as [e [He Hp]].
        cbn [inst_collage col_eqs sch_collage] in He.
        rewrite !in_app_iff in He. destruct He as [[He|He]|He];
          apply in_map_iff in He; destruct He as [q [<- Hq]].
        -- cbn [sch_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_sch_lift in Hp.
           rewrite Hsch in Hq.
           destruct Hws as (_ & _ & _ & _ & _ & Heqw).
           destruct (Heqw q Hq) as [_ [s [Hl Hr]]].
           apply in_app_iff in Hp.
           assert (HP : objP obj_test (sch_decls java_tys (map_src M)) p)
             by (destruct Hp as [Hp|Hp];
                 [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
                 |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
           refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
             [reflexivity | cbn; rewrite ETs; reflexivity].
        -- cbn [ts_eq_to_col ceq_lhs ceq_rhs] in Hp. rewrite !objs_ts_lift in Hp.
           rewrite Hsch in Hq.
           destruct Hws as ([_ Htw] & _).
           destruct (Htw q Hq) as [_ [_ [ty [Hl Hr]]]].
           apply in_app_iff in Hp.
           assert (HP : objP obj_test (ts_decls java_tys (ts_sig (sch_ts (map_src M)))) p)
             by (destruct Hp as [Hp|Hp];
                 [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
                 |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
           refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
             [reflexivity | cbn; rewrite ETs; reflexivity].
        -- cbn [inst_eq_to_col ceq_lhs ceq_rhs] in Hp.
           destruct Hiwf as (_ & _ & _ & _ & Hiq).
           destruct (Hiq q Hq) as [s [Hl Hr]].
           apply in_app_iff in Hp.
           assert (HP : objP obj_test (ic_decls java_tys I) p)
             by (destruct Hp as [Hp|Hp];
                 [exact (hs_objs obj_test _ _ _ _ _ Hl p Hp)
                 |exact (hs_objs obj_test _ _ _ _ _ Hr p Hp)]).
           refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
             [reflexivity | cbn; rewrite Hsch, ETs; reflexivity].
      * apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        -- unfold AO in Hp. apply in_flat_map in Hp. destruct Hp as [[a img] [Hq Hp]].
           cbn [snd] in Hp.
           destruct Hwf as (_ & _ & _ & _ & _ & W6 & _).
           destruct (W6 a img Hq) as [en' [ty' [_ [_ H3]]]].
           assert (HP : objP obj_test (dst_decls java_tys M) p)
             by exact (hs_objs obj_test _ _ _ _ _ H3 p Hp).
           refine (lok_of_objP java_tys obj_test _ _ p _ _ HP);
             [reflexivity | cbn; rewrite HJ; reflexivity].
        -- rewrite HJ. exact (HWq p Hp).
  - intros u w u' w' Hp Hu Hw.
    exact (p_main (Vd := Vd) (Tyd := Tyd) (Symd := Syd) (En1d := E1d) (Fk1d := F1d)
             (Att1d := A1d) (En2d := E2d) (Fk2d := F2d) (Att2d := A2d) (Gend := Gd)
             (Skd := Skd) (Objd := Od)
             (java_tys := java_tys) (obj_test := obj_test) (fk_var := fk_var)
             (M := M) (I := I) (J := J) (Hwf := Hwf) (Hts := Hts) (Hsch := Hsch)
             (HJ := HJ) (Hsk := Hsk) (Hg := Hg) (Heqs := Heqs)
             (L1 := L1) (L2 := L2) (HL := HL) (HA := HA) (HLr := HLr)
             [] u w Hp [] u' w' eq_refl Hu Hw).
Qed.

Lemma pw_ty_gap_pres_proof : Proofs.sigma_pointwise_types.pw_ty_gap_pres.
Proof. exact (pw_ty_gap_pres_of pa_pres_core_proof). Qed.

Print Assumptions pa_pres_core_proof.
Print Assumptions pw_ty_gap_pres_proof.
