(* Helpers for piece sigma-pw-reflect: EQsch, the schema-equation
   case of the obligation EQ of Proofs/sigma_pw_reflect_k.v (Section RK),
   which with EQ_of_sch (sigma_pw_reflect_hs.v) gives all of EQ.
     ks2_lift_inv  an entity-sorted lifted schema term in J's collage is
                   entity-sorted in the target schema theory;
     den_ren       renaming the one variable of an entity-sorted schema
                   term to the fixed variable v keeps its denotation;
     EQsch         EQ on the schema equations of J: both sides are lifted
                   along the discrete opfibration from the element b0
                   picked by rho; the two lifts lift the same arrow up to
                   provability (the schema equation), so are provably
                   equal (uniqueness of lifts), and m1_cor and the path
                   lemma PL close the chain.
   No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_instance_check Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_mapping_eqs Spec.sigma_pointwise.
From CqlCoq Require Import Proofs.base_decide_sound Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab Proofs.sigma_pw_reflect_m1
  Proofs.sigma_pw_reflect_j Proofs.sigma_pw_reflect_pl Proofs.sigma_pw_reflect_hs.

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

Section RE.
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

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HsS : sch_wf java_tys obj_test (map_src M).
  Variable Hdopf : is_dopf Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd
    java_tys obj_test M.
  Variable Hiwf : inst_wf java_tys obj_test I.
  Variable Hsch : inst_sch I = map_src M.
  Variable HJ : inst_sch J = map_dst M.

  Local Abbreviation Ed := Spec.base_mapping_eqs.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tm2 := (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation stm1 := (term V Ty Sym Fk1 Att1 Empty_set Empty_set Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d).
  Local Abbreviation ks2 := (kb_sort Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d).
  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation G := (col_to_kb (inst_collage J)).
  Local Abbreviation S1 := (kb_syms (col_to_kb (inst_collage I))).
  Local Abbreviation S2 := (kb_syms (col_to_kb (inst_collage J))).
  Local Abbreviation img := (map_en_img En1d M).
  Local Abbreviation srtG := (sort_of Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G).
  Local Notation PI a b :=
    (provable Vd Tyd Symd Fk1d Att1d Gend Skd Objd En1d F [] a b).
  Local Notation TD L := (with_lits (sch_theory (map_dst M)) L).
  Local Notation ksD L c t :=
    (kb_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (kb_syms (TD L)) c t).
  Local Notation PD L c a b :=
    (provable Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d (TD L) c a b).
  Local Notation LSD c f s :=
    (lit_sort Vd Tyd Symd Fk2d Att2d Ed Ed Objd En2d
       (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M)) c f s).
  Local Notation LIFT c c2 f s2 s1 g :=
    (is_lift Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Objd java_tys obj_test M
       c c2 v f s2 s1 g).
  Local Notation lift t := (col_sch_lift (Gen := Gen) (Sk := Sk) t).
  Local Abbreviation elM := (@elJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd M I).
  Local Abbreviation GiM := (@GiJ V Ty Sym En1 Fk1 Att1 Gen Sk Obj
    Vd Tyd Symd En1d Fk1d Att1d Gend Skd Objd I).
  Local Abbreviation FiM := (@FiJ V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    Vd Tyd Symd En1d Fk1d Att1d En2d Fk2d Att2d Gend Skd Objd java_tys obj_test v M I).
  Local Abbreviation denM := (den tm1 GiM FiM).
  Local Abbreviation validM := (@valid V Ty En2 Sym Fk2 Att2 Gen Sk Obj
    Vd Tyd Symd Fk2d Att2d Gend Skd Objd En2d G tm1 elM (fun a b => PI a b)).

  Lemma ks2_lift_inv : forall (t : stm2) v0 s e,
    ks2 S2 [(v0, s)] (lift t) = Some (inr e) -> ksD [] [(v0, s)] t = Some (inr e).
  Proof.
    induction t as [x|f args|a u IH|k u IH|g|g|o ty]; intros v0 s e H.
    - cbn [col_sch_lift] in H. apply lookup1 in H. destruct H as [-> <-].
      apply ks_var1.
    - exfalso. cbn [col_sch_lift] in H.
      destruct (hd_inr _ _ _ _ H) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
    - exfalso. cbn [col_sch_lift] in H.
      destruct (hd_inr _ _ _ _ H) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
    - cbn [col_sch_lift] in H. apply ksort_fk_inv in H. destruct H as [s1 [H1 H2]].
      rewrite Proofs.sigma_pw_trans_sort.ks_fk in H1.
      change (col_fks (inst_collage J)) with (sch_fks (inst_sch J)) in H1.
      rewrite HJ in H1.
      destruct (assoc_lookup Fk2d k (sch_fks (map_dst M))) as [[a1 b1]|] eqn:Ek;
        [|discriminate].
      injection H1 as E1 E2. subst s1. subst e.
      apply (ksort_fk_intro _ _ _ _ (inr a1)); [rewrite fkS, Ek; reflexivity|].
      exact (IH _ _ _ H2).
    - destruct g.
    - destruct g.
    - exfalso. cbn [col_sch_lift] in H.
      destruct (hd_inr _ _ _ _ H) as [[? E]|[[? E]|[? [? E]]]]; discriminate.
  Qed.

  Lemma den_ren : forall (t : stm2) v0 s e rho a,
    ksD [] [(v0, s)] t = Some (inr e) ->
    denM rho (lift t) a ->
    denM (fun _ => rho v0) (lift (tm_subst (fun _ => t_var v) t)) a.
  Proof.
    induction t as [x|f args|a0 u IH|k u IH|g|g|o ty]; intros v0 s e rho a H Hd;
      destruct (ent_cases (map_dst M) [] _ _ _ H)
        as [[x' E]|[k' [u' [e1 [E [H1 H2]]]]]];
      try discriminate.
    - apply lookup1 in H. destruct H as [-> _]. exact Hd.
    - injection E as <- <-.
      cbn [col_sch_lift den tm_subst] in Hd |- *. destruct Hd as [b [Hb Hf]].
      exists b. split; [exact (IH _ _ _ _ _ H1 Hb) | exact Hf].
  Qed.

  Lemma PIr0 : forall a s, ks1 S1 [] a = Some s -> PI a a.
  Proof.
    intros a s H. apply pv_refl with (s := s).
    - intros x y Hx. destruct Hx.
    - exact H.
  Qed.

  Lemma EQsch : forall c l r e rho a a',
    In (c, l, r) (map col_eq_to_kb (map sch_eq_to_col (sch_eqs (inst_sch J)))) ->
    ctx_declared G c ->
    srtG c l = Some (inr e) -> srtG c r = Some (inr e) ->
    validM rho c -> denM rho l a -> denM rho r a' -> PI a a'.
  Proof.
    intros c l r e rho a a' Hin _ Hl Hr Hv Ha Ha'.
    rewrite map_map in Hin. apply in_map_iff in Hin. destruct Hin as [q [Eq Hq]].
    unfold col_eq_to_kb, sch_eq_to_col in Eq. cbn [ceq_ctx ceq_lhs ceq_rhs] in Eq.
    injection Eq as <- <- <-.
    rewrite HJ in Hq.
    unfold sort_of in Hl, Hr.
    pose proof (ks2_lift_inv _ _ _ _ Hl) as Kl.
    pose proof (ks2_lift_inv _ _ _ _ Hr) as Kr.
    destruct (Hv (sch_eq_var q) (sch_eq_en q) ltac:(unfold sort_of; apply ks_var1))
      as [[b0 [Hb0 Hel]] [_ Hpair]].
    destruct Hel as [s0 [Hs0 Hi0]].
    set (v' := sch_eq_var q) in *. set (c2 := sch_eq_en q) in *.
    set (fl := tm_subst (fun _ => t_var v) (sch_eq_lhs q) : stm2).
    set (fr := tm_subst (fun _ => t_var v) (sch_eq_rhs q) : stm2).
    assert (Kl' : ksD [] [(v, inr c2)] fl = Some (inr e)).
    { exact (ks_subst1 (map_dst M) [] _ v' c2 e [(v, inr c2)] (t_var v) Kl
               (ks_var1 _ _ _)). }
    assert (Kr' : ksD [] [(v, inr c2)] fr = Some (inr e)).
    { exact (ks_subst1 (map_dst M) [] _ v' c2 e [(v, inr c2)] (t_var v) Kr
               (ks_var1 _ _ _)). }
    assert (HFl : LSD [(v, inr c2)] fl (inr e)).
    { exists []. split; [constructor | exact Kl']. }
    assert (HFr : LSD [(v, inr c2)] fr (inr e)).
    { exists []. split; [constructor | exact Kr']. }
    pose proof (ens_of java_tys obj_test M I HsS Hiwf Hsch b0 s0 Hs0) as Hens.
    destruct (proj1 (Hdopf s0 c2 v fl (inr e) Hens Hi0 HFl)) as (s1 & gl & Hll).
    destruct (proj1 (Hdopf s0 c2 v fr (inr e) Hens Hi0 HFr)) as (s1r & gr & Hlr).
    set (rho' := fun _ : V => rho v').
    assert (Hrho : forall b, rho' v b -> PI b b0).
    { intros b Hb. exact (Hpair b b0 Hb Hb0). }
    pose proof (PL java_tys obj_test v M I HsS Hdopf Hiwf Hsch fl e s0 c2 b0 rho' s1 gl a
                  HFl Hs0 Hi0 Hll Hrho (den_ren _ _ _ _ rho a Kl Ha)) as P1.
    pose proof (PL java_tys obj_test v M I HsS Hdopf Hiwf Hsch fr e s0 c2 b0 rho' s1r gr a'
                  HFr Hs0 Hi0 Hlr Hrho (den_ren _ _ _ _ rho a' Kr Ha')) as P2.
    (* gr is also a lift of fl *)
    assert (Hlr' : LIFT s0 c2 fl (inr e) s1r gr).
    { destruct Hlr as [HS [Hsi [g' [Ht [Lr [HFr' Hpr]]]]]].
      split; [exact HS|]. split; [exact Hsi|]. exists g'. split; [exact Ht|].
      destruct (well_sorted_gen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hpr)
        as [Hcd _].
      exists Lr. split; [exact HFr'|].
      eapply pv_trans; [exact Hpr|].
      apply pv_symm. unfold fl, fr.
      apply pv_subst with (theta := [(v', inr c2)]).
      - apply pv_ax with (s := inr e).
        + change (In ([(v', inr c2)], sch_eq_lhs q, sch_eq_rhs q)
            (map col_eq_to_kb (col_eqs (sch_collage (Gen := Empty_set) (Sk := Empty_set)
               (map_dst M))))).
          cbn [sch_collage col_eqs]. rewrite map_app. apply in_or_app. left.
          rewrite map_map. apply in_map_iff. exists q. split; [|exact Hq].
          unfold col_eq_to_kb, sch_eq_to_col. cbn [ceq_ctx ceq_lhs ceq_rhs].
          rewrite !col_sch_lift_id. reflexivity.
        + intros x s Hx. destruct Hx as [Ex|[]]. injection Ex as _ <-.
          exact (Hcd v (inr c2) (or_introl eq_refl)).
        + unfold sort_of. exact (ent_L (map_dst M) [] Lr _ _ _ Kl).
        + unfold sort_of. exact (ent_L (map_dst M) [] Lr _ _ _ Kr).
      - exact Hcd.
      - intros z s Hz. unfold sort_of in Hz |- *. apply lookup1 in Hz.
        destruct Hz as [_ ->]. apply ks_var1. }
    destruct (proj2 (Hdopf s0 c2 v fl (inr e) Hens Hi0 HFl) _ _ _ _ Hll Hlr')
      as [<- [L3 [_ HP]]].
    pose proof Hll as [[La0 [_ Hsg]] [Hsi _]].
    destruct s1 as [ty|x]; [unfold sort_img in Hsi; discriminate|].
    unfold sort_of in Hsg.
    pose proof (m1_cor (Gend := Gend) (Skd := Skd) (map_src M) I Hsch L3 v s0
                  gl gr x b0 b0 HP (ent_L (map_src M) La0 L3 _ _ _ Hsg) Hs0
                  (PIr0 _ _ Hs0)) as Hm.
    eapply pv_trans; [exact P1|]. eapply pv_trans; [exact Hm|].
    apply pv_symm. exact P2.
  Qed.
End RE.

Print Assumptions EQsch.
