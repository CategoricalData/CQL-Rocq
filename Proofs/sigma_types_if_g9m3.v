(* Piece sigma-types-iff, gap G9 (gap_conserv), part 3: the type part of
   the model of J's theory with external values L2 (carrier tm1 +
   (Gen * stm2) of sigma_types_if_g9m2). A type element is inl x, x a
   closed I-term; two are equal (eqT) when I-provably equal with some
   external values (R3.eqL with every value allowed). Symbols, labelled
   nulls and values read syntactically (Si, Ki, Oi); an attribute at0 on
   the pair (g, q) reads the I-value of the target observable at0(q) at g
   (Ai, through RD of sigma_types_if_g9m1). Proved here: the fields
   eqT_sym, eqT_trans, the sat/fun/resp/tot fields of Si, Ki, Oi, Ai.
   No Admitted, no axioms. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_instance_check Spec.base_typeside_check
  Spec.base_talg Spec.sigma_types_iff.
From CqlCoq Require Import Proofs.base_term Proofs.base_term_type
  Proofs.map_trans_respects_tables Proofs.map_trans_respects_core Proofs.sigma_pres
  Proofs.base_decide_sound Proofs.sigma_pw_trans_sort Proofs.sigma_pointwise_types_lpa
  Proofs.sigma_types_if_g7 Proofs.sigma_pw_reflect_sem.
From CqlCoq Require Proofs.sigma_pointwise_types_onto Proofs.sigma_pointwise_types_pa
  Proofs.sigma_pw_onto Proofs.sigma_pw_reflect_pl Proofs.sigma_types_if
  Proofs.sigma_types_if_g8 Proofs.sigma_pointwise_types_refl
  Proofs.sigma_pointwise_types_refl2 Proofs.sigma_pointwise_types_refl3
  Proofs.sigma_types_if_g9 Proofs.sigma_types_if_g9m1 Proofs.sigma_types_if_g9m2.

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

Module R3 := Proofs.sigma_pointwise_types_refl3.
Module PA := Proofs.sigma_pointwise_types_pa.
Module G9 := Proofs.sigma_types_if_g9.
Module M1 := Proofs.sigma_types_if_g9m1.
Module M2 := Proofs.sigma_types_if_g9m2.
Module R2 := Proofs.sigma_pointwise_types_refl2.
Module LPA := Proofs.sigma_pointwise_types_lpa.

Section Typ.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
  Context {Vd   : forall x y : V,    {x = y} + {x <> y}}.
  Context {E1d  : forall x y : En1,  {x = y} + {x <> y}}.
  Context {F1d  : forall x y : Fk1,  {x = y} + {x <> y}}.
  Context {A1d  : forall x y : Att1, {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,   {x = y} + {x <> y}}.
  Context {Syd  : forall x y : Sym,  {x = y} + {x <> y}}.
  Context {E2d  : forall x y : En2,  {x = y} + {x <> y}}.
  Context {F2d  : forall x y : Fk2,  {x = y} + {x <> y}}.
  Context {A2d  : forall x y : Att2, {x = y} + {x <> y}}.
  Context {Gd   : forall x y : Gen,  {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,   {x = y} + {x <> y}}.
  Context {Od   : forall x y : Obj,  {x = y} + {x <> y}}.

  Local Abbreviation E0 := Spec.base_talg.empty_set_eq_dec.
  Local Abbreviation tm1 := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation stm2 := (term V Ty Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation AA := (tm1 + (Gen * stm2))%type.

  Variable v : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable Hsch : inst_sch I = map_src M.
  Variable HGE : forall g en, In (g, en) (inst_gens I) -> In en (sch_ens (map_src M)).
  Variable HC : map_cartesian Vd Tyd Syd E1d F1d A1d E2d F2d A2d Od M.
  Variable J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable HJ : inst_sch J = map_dst M.
  Variable Hg : Forall2 (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img E1d M (snd p) = Some (snd p'))
          (inst_gens I) (inst_gens J).
  Variable L2 : list (Obj * Ty).

  Local Abbreviation th2 := (with_lits (col_to_kb (inst_collage J)) L2).
  Local Abbreviation symJ :=
    (sym_lookup Ty En2 Sym Fk2 Att2 Gen Sk Obj Tyd Syd F2d A2d Gd Skd Od).
  Local Abbreviation RD := (@M1.RD V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).
  Local Abbreviation eqL := (@R3.eqL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation oT := (obs_sort Vd Tyd Syd F2d A2d Od E2d (map_dst M) v).

  Variable Hts : sch_ts (inst_sch J) = sch_ts (inst_sch I).
  Variable Hsk : inst_sks J = inst_sks I.

  Local Abbreviation F := (col_to_kb (inst_collage I)).
  Local Abbreviation ks1 := (kb_sort Vd Tyd Syd F1d A1d Gd Skd Od E1d).
  Local Abbreviation symI :=
    (sym_lookup Ty En1 Sym Fk1 Att1 Gen Sk Obj Tyd Syd F1d A1d Gd Skd Od).
  Local Abbreviation elL := (@R3.elL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation SiL := (@R3.SiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation KiL := (@R3.KiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation OiL := (@R3.OiL V Ty En1 Sym Fk1 Att1 Gen Sk Obj
    Vd Tyd Syd F1d A1d Gd Skd Od E1d (col_to_kb (inst_collage I)) (fun _ => True)).
  Local Abbreviation elE := (@M2.elE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d Tyd Syd E2d F2d A2d Gd Od v M I).
  Local Abbreviation eqv := (@M2.eqv V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Vd E1d F1d A1d Tyd Syd E2d F2d A2d Gd Skd Od v M I).

  Definition eqT (a b : AA) : Prop :=
    match a, b with inl x, inl y => eqL x y | _, _ => False end.
  Definition elT (ty : Ty) (a : AA) : Prop :=
    match a with inl x => elL ty x | inr _ => False end.
  Definition Si (f : Sym) (xs : list AA) (a : AA) : Prop :=
    exists ys y, xs = map inl ys /\ a = inl y /\ SiL f ys y.
  Definition Ki (s : Sk) (a : AA) : Prop := exists y, a = inl y /\ KiL s y.
  Definition Oi (o : Obj) (ty : Ty) (a : AA) : Prop := exists y, a = inl y /\ OiL o ty y.
  Definition Ai (at0 : Att2) (b a : AA) : Prop :=
    exists g q y e ty, b = inr (g, q) /\ a = inl y /\
      assoc_lookup A2d at0 (sch_atts (map_dst M)) = Some (e, ty) /\
      RD g ty (t_att at0 q) y.

  Local Abbreviation elS' := (@R2.elS Ty En2 AA elT).

  Lemma eqT_sym : forall a b, eqT a b -> eqT b a.
  Proof.
    intros [x|p] [y|p'] H; cbn [eqT] in H |- *; try contradiction.
    apply R3.eqL_sym. exact H.
  Qed.

  Lemma eqT_trans : forall a b c, eqT a b -> eqT b c -> eqT a c.
  Proof.
    intros [x|p] [y|p'] [z|p''] H1 H2; cbn [eqT] in H1, H2 |- *; try contradiction.
    eapply R3.eqL_trans; [exact H1 | exact H2].
  Qed.

  Lemma map_inl_inj : forall (xs ys : list tm1),
    map (@inl tm1 (Gen * stm2)) xs = map inl ys -> xs = ys.
  Proof.
    induction xs as [|x xs IH]; intros [|y ys] H; cbn [map] in H; try discriminate.
    - reflexivity.
    - injection H as E1 E2. subst y. f_equal. exact (IH ys E2).
  Qed.

  Lemma F2map : forall (xs ys : list tm1),
    Forall2 eqT (map inl xs) (map inl ys) -> Forall2 eqL xs ys.
  Proof.
    induction xs as [|x xs IH]; intros [|y ys] H; cbn [map] in H; inversion H; subst.
    - constructor.
    - constructor; [exact H3 | exact (IH ys H5)].
  Qed.

  Lemma Si_sat : forall f xs a b, Si f xs a -> eqT a b -> Si f xs b.
  Proof.
    intros f xs a [y'|p] (ys & y & -> & -> & H) Hab; cbn [eqT] in Hab; [|contradiction].
    exists ys, y'. split; [reflexivity|]. split; [reflexivity|].
    eapply R3.SiL_sat; [exact H | exact Hab].
  Qed.

  Lemma Ki_sat : forall s a b, Ki s a -> eqT a b -> Ki s b.
  Proof.
    intros s a [y'|p] (y & -> & H) Hab; cbn [eqT] in Hab; [|contradiction].
    exists y'. split; [reflexivity|]. eapply R3.KiL_sat; [exact H | exact Hab].
  Qed.

  Lemma Oi_sat : forall o ty a b, Oi o ty a -> eqT a b -> Oi o ty b.
  Proof.
    intros o ty a [y'|p] (y & -> & H) Hab; cbn [eqT] in Hab; [|contradiction].
    exists y'. split; [reflexivity|]. eapply R3.OiL_sat; [exact H | exact Hab].
  Qed.

  Lemma Si_fun : forall f xs ys a b, Forall2 eqT xs ys -> Si f xs a -> Si f ys b -> eqT a b.
  Proof.
    intros f xs ys a b H (xs' & y & -> & -> & Ha) (ys' & y' & -> & -> & Hb).
    cbn [eqT]. eapply R3.SiL_fun; [exact (F2map _ _ H) | exact Ha | exact Hb].
  Qed.

  Lemma Ki_fun : forall s a b, Ki s a -> Ki s b -> eqT a b.
  Proof.
    intros s a b (y & -> & Ha) (y' & -> & Hb). cbn [eqT].
    eapply R3.KiL_fun; [exact Ha | exact Hb].
  Qed.

  Lemma Oi_fun : forall o ty a b, Oi o ty a -> Oi o ty b -> eqT a b.
  Proof.
    intros o ty a b (y & -> & Ha) (y' & -> & Hb). cbn [eqT].
    eapply R3.OiL_fun; [exact Ha | exact Hb].
  Qed.

  Lemma Ai_sat : forall at0 b x y, Ai at0 b x -> eqT x y -> Ai at0 b y.
  Proof.
    intros at0 b x [y'|p] (g & q & y & e & ty & -> & -> & Hl & Hr) Hxy;
      cbn [eqT] in Hxy; [|contradiction].
    exists g, q, y', e, ty. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Hl|]. exact (M1.RD_sat v M I g ty _ y y' Hr Hxy).
  Qed.

  Lemma attJ : forall at0 e ty,
    symJ (h_att at0) (kb_syms th2) = Some ([inr e], inl ty) ->
    assoc_lookup A2d at0 (sch_atts (map_dst M)) = Some (e, ty).
  Proof.
    intros at0 e ty H. rewrite (R3.lkJ J L2) in H by discriminate.
    rewrite LPA.lk_attI in H.
    change (col_atts (inst_collage J)) with (sch_atts (inst_sch J)) in H.
    rewrite HJ in H.
    destruct (assoc_lookup A2d at0 (sch_atts (map_dst M))) as [[e' t']|]; [|discriminate].
    injection H as E1 E2. subst. reflexivity.
  Qed.

  Lemma att_sort : forall at0 e1 ty c q,
    assoc_lookup A2d at0 (sch_atts (map_dst M)) = Some (e1, ty) ->
    oT c q = Some (inr e1) -> oT c (t_att at0 q) = Some (inl ty).
  Proof.
    intros at0 e1 ty c q Ea Hq. unfold obs_sort, vals_sort, sort_of in *.
    cbn [term_objs]. apply (ksort_att_intro _ _ _ _ (inr e1)); [|exact Hq].
    rewrite LPA.lk_attI. cbn [with_vals sch_col sch_collage col_atts]. rewrite Ea.
    reflexivity.
  Qed.

  Lemma Ai_tot : forall at0 e ty b,
    symJ (h_att at0) (kb_syms th2) = Some ([inr e], inl ty) -> elE e b ->
    (exists x, Ai at0 b x) /\ (forall x, Ai at0 b x -> elT ty x).
  Proof.
    intros at0 e ty [x|[g q]] H Hb; [destruct Hb|].
    pose proof (attJ _ _ _ H) as Ha.
    destruct Hb as (e1 & c2 & B1 & B2 & B3). split.
    - assert (Hex : exists x, RD g ty (t_att at0 q) x)
        by exact (M1.RD_ex v M I Hsch HGE HC g e1 c2 ty (t_att at0 q) B1 B2
                    (att_sort at0 e ty c2 q Ha B3)).
      destruct Hex as [x Hx]. exists (inl x), g, q, x, e, ty.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Ha | exact Hx].
    - intros a (g' & q' & y & e' & ty' & E & -> & Hl & Hr).
      injection E as <- <-. rewrite Ha in Hl. injection Hl as <- <-.
      cbn [elT]. exact (M1.RD_el v M I Hsch g ty _ y Hr).
  Qed.

  Lemma Ai_fun : forall at0 e ty b b' x y,
    symJ (h_att at0) (kb_syms th2) = Some ([inr e], inl ty) ->
    elE e b -> elE e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' y -> eqT x y.
  Proof.
    intros at0 e ty b b' x y H Hb Hb' Hbb (g & q & x0 & e0 & ty0 & -> & -> & L1 & R1)
      (g' & q' & y0 & e0' & ty0' & -> & -> & L1' & R1').
    pose proof (attJ _ _ _ H) as Ha.
    rewrite Ha in L1. injection L1 as <- <-. rewrite Ha in L1'. injection L1' as <- <-.
    cbv beta iota delta [M2.eqv] in Hbb. destruct Hbb as (e2 & A1 & A2 & A3).
    pose proof (M2.elE_fun v M I _ _ _ Hb A1) as E. subst e2.
    cbn [eqT].
    exact (A3 (t_att at0 (t_var v)) ty x0 y0
             (att_sort at0 e ty e _ Ha (M2.oT_var v M e)) R1 R1').
  Qed.

  Lemma Ai_resp : forall at0 e ty b b' x,
    symJ (h_att at0) (kb_syms th2) = Some ([inr e], inl ty) ->
    elE e b -> elE e b' -> eqv b b' -> Ai at0 b x -> Ai at0 b' x.
  Proof.
    intros at0 e ty b [x'|[g' q']] x H Hb Hb' Hbb
      (g & q & x0 & e0 & ty0 & -> & -> & L1 & R1); [destruct Hb'|].
    pose proof (attJ _ _ _ H) as Ha.
    rewrite Ha in L1. injection L1 as <- <-.
    pose proof Hb' as Hb2. destruct Hb2 as (e1 & c2 & B1 & B2 & B3).
    assert (Hex : exists x, RD g' ty (t_att at0 q') x)
      by exact (M1.RD_ex v M I Hsch HGE HC g' e1 c2 ty (t_att at0 q') B1 B2
                  (att_sort at0 e ty c2 q' Ha B3)).
    destruct Hex as [x1 Hx1].
    cbv beta iota delta [M2.eqv] in Hbb. destruct Hbb as (e2 & A1 & A2 & A3).
    pose proof (M2.elE_fun v M I _ _ _ Hb A1) as E. subst e2.
    pose proof (A3 (t_att at0 (t_var v)) ty x0 x1
                  (att_sort at0 e ty e _ Ha (M2.oT_var v M e)) R1 Hx1) as K.
    exists g', q', x0, e, ty. split; [reflexivity|]. split; [reflexivity|].
    split; [exact Ha|]. exact (M1.RD_sat v M I g' ty _ x1 x0 Hx1 (R3.eqL_sym _ _ _ _ K)).
  Qed.

  Lemma args_inl : forall (xs : list AA) (d : list Ty),
    Forall2 elS' xs (map (@inl Ty En2) d) ->
    exists ys, xs = map inl ys /\ exists L,
      Forall2 (fun a x => ks1 (kb_syms (with_lits F L)) [] a = Some x) ys
        (map (@inl Ty En1) d).
  Proof.
    induction xs as [|x xs IH]; intros [|t0 d] H.
    - exists []. split; [reflexivity|]. exists []. constructor.
    - inversion H.
    - inversion H.
    - cbn [map] in H |- *.
      assert (Hx : elS' x (inl t0)) by (inversion H; assumption).
      assert (HX : Forall2 elS' xs (map inl d)) by (inversion H; assumption).
      clear H.
      destruct (IH d HX) as [ys [-> [L HA]]].
      destruct x as [y|p]; [|destruct Hx].
      destruct Hx as [L0 [_ Hs0]]. exists (y :: ys). split; [reflexivity|].
      exists (L0 ++ L). constructor.
      + unfold sort_of in Hs0. eapply R3.ks_up; [|exact Hs0].
        apply incl_appl, incl_refl.
      + clear IH HX. induction HA as [|y1 s1 ys1 ss1 Hy _ IH]; constructor; [|exact IH].
        eapply R3.ks_up; [|exact Hy]. apply incl_appr, incl_refl.
  Qed.

  Lemma Si_tot : forall f ss ty xs,
    symJ (h_sym f) (kb_syms th2) = Some (ss, inl ty) -> Forall2 elS' xs ss ->
    (exists a, Si f xs a) /\ (forall a, Si f xs a -> elT ty a).
  Proof.
    intros f ss ty xs Hf HX.
    rewrite LPA.lkX in Hf by (intros o0 ty0; discriminate).
    rewrite LPA.lk_symI in Hf.
    change (col_sig (inst_collage J)) with (ts_sig (sch_ts (inst_sch J))) in Hf.
    rewrite Hts in Hf.
    change (ts_sig (sch_ts (inst_sch I))) with (col_sig (inst_collage I)) in Hf.
    destruct (assoc_lookup Syd f (sig_syms (col_sig (inst_collage I)))) as [[d c]|] eqn:Ef;
      [|discriminate].
    injection Hf as <- <-.
    destruct (args_inl _ _ HX) as [ys [-> [L HA]]].
    assert (Hs : elL c (t_sym f ys)).
    { exists L. split; [apply M1.all_true|]. unfold sort_of.
      eapply ksort_sym_intro; [|exact HA].
      rewrite LPA.lkX by (intros o0 ty0; discriminate).
      rewrite LPA.lk_symI. rewrite Ef. reflexivity. }
    split.
    - exists (inl (t_sym f ys)), ys, (t_sym f ys).
      split; [reflexivity|]. split; [reflexivity|].
      exact (M1.eqL_refl I c _ Hs).
    - intros a (ys' & y & E & -> & Hy). apply map_inl_inj in E. subst ys'.
      cbn [elT]. eapply R3.eqL_sort; [eapply R3.eqL_sym; exact Hy | exact Hs].
  Qed.

  Lemma Ki_tot : forall s ty,
    symJ (h_sk s) (kb_syms th2) = Some ([], inl ty) ->
    (exists a, Ki s a) /\ (forall a, Ki s a -> elT ty a).
  Proof.
    intros s ty Hs.
    rewrite LPA.lkX in Hs by (intros o0 ty0; discriminate).
    rewrite LPA.ks_sk in Hs.
    change (col_sks (inst_collage J)) with (inst_sks J) in Hs.
    rewrite Hsk in Hs.
    change (inst_sks I) with (col_sks (inst_collage I)) in Hs.
    assert (Ht : elL ty (t_sk s)).
    { exists []. split; [constructor|]. unfold sort_of.
      assert (E : symI (h_sk s) (kb_syms (with_lits F [])) = Some ([], inl ty)).
      { rewrite LPA.lkX by (intros o0 ty0; discriminate).
        rewrite LPA.ks_sk.
        destruct (assoc_lookup Skd s (col_sks (inst_collage I))); [|discriminate].
        injection Hs as ->. reflexivity. }
      cbn [kb_sort]. rewrite E. reflexivity. }
    split.
    - exists (inl (t_sk s)), (t_sk s). split; [reflexivity|].
      exact (M1.eqL_refl I ty _ Ht).
    - intros a (y & -> & Hy). cbn [elT].
      eapply R3.eqL_sort; [eapply R3.eqL_sym; exact Hy | exact Ht].
  Qed.

  Lemma Oi_tot : forall o ty0 ty,
    symJ (h_obj o ty0) (kb_syms th2) = Some ([], inl ty) ->
    (exists a, Oi o ty0 a) /\ (forall a, Oi o ty0 a -> elT ty a).
  Proof.
    intros o ty0 ty Ho.
    destruct (LPA.lkO_out _ _ _ _ _ Ho) as [E _]. injection E as E. subst ty0.
    assert (Ht : elL ty (t_obj o ty)).
    { exists [(o, ty)]. split; [apply M1.all_true|].
      unfold sort_of. apply ksort_obj_intro. apply LPA.lkO_in. left. reflexivity. }
    split.
    - exists (inl (t_obj o ty)), (t_obj o ty). split; [reflexivity|].
      exact (M1.eqL_refl I ty _ Ht).
    - intros a (y & -> & Hy). cbn [elT].
      eapply R3.eqL_sort; [eapply R3.eqL_sym; exact Hy | exact Ht].
  Qed.
End Typ.
