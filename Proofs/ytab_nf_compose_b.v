(* Proof of Spec.ytab_nf_compose.ytab_nf_compose (part b), as
   ytab_nf_compose_b. Statement: Spec/ytab_nf_compose.v.
   Route: every row of y(e)'s tables is a path term (repr_rows_are_paths);
   path terms have their path's entity as sort; saturate_correct gives
   sat_presents for y(tm) and y(t); the generator substitution
   tt:= ks(tt) is a valid transform y(tm) -> y(t), so
   prov_eq_transform_cong carries the y(tm)-provable equality
   k.p(tt) = rep' to y(t); row-distinctness of y(t)'s tables then gives
   one row for both sides. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.base_transform
  Spec.base_transform_check Spec.pi_repr.
From CqlCoq Require Spec.pi_inst Spec.pi_fk_path_comp Spec.prov_eq_transform_cong
  Spec.ytab_nf_compose.
From CqlCoq Require Proofs.base_saturate_correct Proofs.pi_repr
  Proofs.prov_eq_transform_cong.

Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.

Section YB.

Variables V Ty En Sym Fk Att Obj : Type.
Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

Local Abbreviation TM := (term V Ty Sym Fk Att unit Empty_set Obj).
Local Abbreviation SCH := (schema V Ty En Sym Fk Att Obj).
Local Abbreviation COL := (collage V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation TAB := (sat_tables V Ty En Sym Fk Att unit Empty_set Obj).
Local Abbreviation ud := Spec.pi_inst.pi_unit_eq_dec.
Local Abbreviation ed := empty_set_eq_dec.
Local Abbreviation gen := (@t_gen V Ty Sym Fk Att unit Empty_set Obj tt).

(* ---------------------------------------------------------------- *)
(* Paths and shifts.                                                 *)
(* ---------------------------------------------------------------- *)

Lemma yb_shift1 (fk : Fk) (p : list Fk) :
  Spec.pi_inst.pi_shift V Ty Sym Fk Att Obj fk (fk_path p gen)
  = fk_path (fk :: p) gen.
Proof.
  induction p as [|k p IH] using rev_ind.
  - reflexivity.
  - rewrite Proofs.pi_repr.pr_fk_path_snoc. cbn [Spec.pi_inst.pi_shift].
    rewrite IH.
    change (fk :: p ++ [k]) with ((fk :: p) ++ [k]).
    rewrite Proofs.pi_repr.pr_fk_path_snoc. reflexivity.
Qed.

Lemma yb_shift (ks p : list Fk) :
  Spec.pi_fk_path_comp.pfc_shift ks (fk_path p gen) = fk_path (ks ++ p) gen.
Proof.
  induction ks as [|k ks IH].
  - reflexivity.
  - unfold Spec.pi_fk_path_comp.pfc_shift in *. cbn [fold_right app].
    rewrite IH. apply yb_shift1.
Qed.

Lemma yb_pend (S : SCH) (t : En) (ks : list Fk) :
  Spec.pi_fk_path_comp.pfc_path_end En_eq_dec Fk_eq_dec S t ks
  = fk_path_end En_eq_dec Fk_eq_dec S t ks.
Proof.
  revert t. induction ks as [|k ks IH]; intro t.
  - reflexivity.
  - cbn [Spec.pi_fk_path_comp.pfc_path_end fk_path_end].
    destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[s t']|]; [|reflexivity].
    destruct (En_eq_dec s t); [apply IH|reflexivity].
Qed.

Lemma yb_fpe_app (S : SCH) (p1 p2 : list Fk) (en : En) :
  fk_path_end En_eq_dec Fk_eq_dec S en (p1 ++ p2)
  = match fk_path_end En_eq_dec Fk_eq_dec S en p1 with
    | Some e => fk_path_end En_eq_dec Fk_eq_dec S e p2
    | None => None
    end.
Proof.
  revert en. induction p1 as [|k p1 IH]; intro en.
  - reflexivity.
  - cbn [app fk_path_end].
    destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[s t']|]; [|reflexivity].
    destruct (En_eq_dec s en); [apply IH|reflexivity].
Qed.

(* ---------------------------------------------------------------- *)
(* Sorts of path terms in repr_pres.                                 *)
(* ---------------------------------------------------------------- *)

Lemma yb_kl_al {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) :
  key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k0 v0] l IH]; [reflexivity|].
  cbn. destruct (dec k k0); [reflexivity|exact IH].
Qed.

Lemma yb_sl_fk (C : COL) (k : Fk) :
  sym_lookup Ty En Sym Fk Att unit Empty_set Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec (h_fk k) (kb_syms_of C)
  = option_map (fun v : En * En => ([inr (fst v)], inr (snd v)))
      (assoc_lookup Fk_eq_dec k (col_fks C)).
Proof.
  exact (Proofs.prov_eq_transform_cong.lk_syms_fk (Ty_eq_dec:=Ty_eq_dec)
           (Sym_eq_dec:=Sym_eq_dec) (Fk_eq_dec:=Fk_eq_dec)
           (Att_eq_dec:=Att_eq_dec) (Obj_eq_dec:=Obj_eq_dec) ud ed C k).
Qed.

Lemma yb_sl_gen (C : COL) (g : unit) :
  sym_lookup Ty En Sym Fk Att unit Empty_set Obj Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec ud ed Obj_eq_dec (h_gen g) (kb_syms_of C)
  = option_map (fun v : En => ([], inr v)) (assoc_lookup ud g (col_gens C)).
Proof.
  exact (Proofs.prov_eq_transform_cong.lk_syms_gen (Ty_eq_dec:=Ty_eq_dec)
           (Sym_eq_dec:=Sym_eq_dec) (Fk_eq_dec:=Fk_eq_dec)
           (Att_eq_dec:=Att_eq_dec) (Obj_eq_dec:=Obj_eq_dec) ud ed C g).
Qed.

Lemma yb_sort (S : SCH) (en : En) (p : list Fk) (e : En) :
  fk_path_end En_eq_dec Fk_eq_dec S en p = Some e ->
  sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
    Obj_eq_dec En_eq_dec
    (col_theory (inst_collage
       (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt en)))
    [] (fk_path p gen) = Some (inr e).
Proof.
  revert e. induction p as [|k p IH] using rev_ind; intros e He.
  - cbn in He. injection He as <-.
    unfold sort_of. cbn [fk_path fold_left col_theory col_to_kb kb_syms kb_sort].
    rewrite yb_sl_gen. reflexivity.
  - rewrite yb_fpe_app in He.
    destruct (fk_path_end En_eq_dec Fk_eq_dec S en p) as [e1|] eqn:E1;
      [|discriminate He].
    cbn [fk_path_end] in He.
    destruct (key_lookup Fk_eq_dec k (sch_fks S)) as [[s t']|] eqn:Ek;
      [|discriminate He].
    destruct (En_eq_dec s e1) as [Es|]; [|discriminate He].
    injection He as <-. subst s.
    specialize (IH e1 eq_refl).
    rewrite Proofs.pi_repr.pr_fk_path_snoc.
    unfold sort_of in *. cbn [col_theory col_to_kb kb_syms] in *.
    cbn [kb_sort]. rewrite yb_sl_fk, IH.
    cbn [inst_collage sch_collage col_fks repr_pres inst_sch].
    rewrite <- yb_kl_al, Ek. cbn [option_map fst snd srt_eqb].
    destruct (En_eq_dec e1 e1) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
Qed.

(* ---------------------------------------------------------------- *)
(* Tables.                                                           *)
(* ---------------------------------------------------------------- *)

Lemma yb_nf (T : TAB) (u : TM) :
  talg_nf Fk_eq_dec ud T u = sat_nf Fk_eq_dec ud T u.
Proof.
  (* the two fixpoints have the same body *)
  induction u; reflexivity.
Qed.

Lemma yb_kl_in {X : Type} (l : list (nat * X)) (x : nat) (v : X) :
  NoDup (map fst l) -> In (x, v) l -> key_lookup Nat.eq_dec x l = Some v.
Proof.
  induction l as [|[x0 v0] l IH]; intros Hnd Hin; [destruct Hin|].
  cbn [map fst] in Hnd. apply NoDup_cons_iff in Hnd. destruct Hnd as [Hn Hnd].
  cbn. destruct (Nat.eq_dec x x0) as [->|N].
  - destruct Hin as [Heq|Hin]; [injection Heq as ->; reflexivity|].
    exfalso. apply Hn. apply (in_map fst) in Hin. exact Hin.
  - destruct Hin as [Heq|Hin]; [injection Heq as -> _; exfalso; apply N; reflexivity|].
    apply IH; assumption.
Qed.

Lemma yb_kl_some {X : Type} (l : list (nat * X)) (x : nat) (v : X) :
  key_lookup Nat.eq_dec x l = Some v -> In (x, v) l.
Proof.
  induction l as [|[x0 v0] l IH]; intro H; [discriminate H|].
  cbn in H. destruct (Nat.eq_dec x x0) as [->|N].
  - injection H as ->. left. reflexivity.
  - right. apply IH. exact H.
Qed.

Lemma yb_repr_in (T : TAB) (x : nat) (r : TM) :
  sat_repr T x = Some r -> exists e, In (x, (e, r)) (sat_rows T).
Proof.
  unfold sat_repr. destruct (key_lookup Nat.eq_dec x (sat_rows T)) as [[e r0]|] eqn:E;
    intro H; [|discriminate H].
  injection H as ->. exists e. apply yb_kl_some. exact E.
Qed.

Variable d : decider V Ty En Sym Fk Att unit Empty_set Obj COL.
Variable fuel : nat.

Lemma yb_presents (S : SCH) (en : En) (T : TAB) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt en = rr_ok T ->
  (forall (Z : COL) (q : question_fn V Ty En Sym Fk Att unit Empty_set Obj),
     sat_en_collage (inst_sch (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt en))
       (inst_collage (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt en))
     = run_ok Z ->
     d fuel Z = built_ok q ->
     answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
       Obj_eq_dec En_eq_dec (col_theory Z) q) ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
    Obj_eq_dec En_eq_dec (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt en) T.
Proof.
  intros HT Hd.
  destruct (Proofs.pi_repr.pr_ok_sat En_eq_dec Fk_eq_dec ud d fuel S tt en T HT)
    as [_ Hs].
  pose proof Hs as Hs'.
  unfold saturate_inst, saturate in Hs'.
  destruct (sat_en_collage _ _) as [Z|w] eqn:EZ; [|discriminate Hs'].
  destruct (d fuel Z) as [q|why] eqn:Eq; [|discriminate Hs'].
  exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En Sym Fk Att
           unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           ud ed Obj_eq_dec En_eq_dec d fuel _ Z q T EZ Eq (Hd Z q eq_refl Eq) Hs).
Qed.

Lemma yb_path_row (S : SCH) (en : En) (T : TAB) (x : nat) (e : En) (r : TM) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt en = rr_ok T ->
  In (x, (e, r)) (sat_rows T) ->
  exists p, r = fk_path p gen /\ fk_path_end En_eq_dec Fk_eq_dec S en p = Some e.
Proof.
  intros HT Hin.
  exact (Proofs.pi_repr.repr_rows_are_paths_proof V Ty En Sym Fk Att unit
           Empty_set Obj En_eq_dec Fk_eq_dec ud d fuel S tt en T x e r HT Hin).
Qed.

(* ---------------------------------------------------------------- *)
(* The transform y(tm) -> y(t): tt:= ks(tt).                        *)
(* ---------------------------------------------------------------- *)

Definition yb_tf (S : SCH) (t tm : En) (ks : list Fk)
  : transform V Ty En Sym Fk Att unit Empty_set unit Empty_set Obj :=
  Build_transform (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt tm)
                  (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t)
                  [(tt, fk_path ks gen)] [].

Lemma yb_tf_apply (S : SCH) (t tm : En) (ks p : list Fk) :
  tf_apply ud ed (yb_tf S t tm ks) (fk_path p gen) = inl (fk_path (ks ++ p) gen).
Proof.
  induction p as [|k p IH] using rev_ind.
  - rewrite app_nil_r. reflexivity.
  - rewrite Proofs.pi_repr.pr_fk_path_snoc. cbn [tf_apply]. rewrite IH.
    rewrite app_assoc, Proofs.pi_repr.pr_fk_path_snoc. reflexivity.
Qed.

Lemma yb_tf_valid (S : SCH) (t tm : En) (ks : list Fk) :
  fk_path_end En_eq_dec Fk_eq_dec S t ks = Some tm ->
  Spec.prov_eq_transform_cong.ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec ud ed ud ed Obj_eq_dec En_eq_dec (yb_tf S t tm ks).
Proof.
  intro Hks. split; [|split].
  - intros g en [l1 [l2 [Hl _]]]. destruct g.
    cbn [yb_tf tf_src repr_pres inst_gens] in Hl.
    destruct l1 as [|a l1].
    + cbn in Hl. injection Hl as -> _.
      exists (fk_path ks gen). split; [reflexivity|].
      unfold Spec.prov_eq_transform_cong.ptc_dst_sort. cbn [yb_tf tf_dst].
      apply yb_sort. exact Hks.
    + destruct l1; cbn in Hl; discriminate Hl.
  - intros s. destruct s.
  - intros e He. cbn [yb_tf tf_src repr_pres inst_eqs] in He. destruct He.
Qed.

(* ---------------------------------------------------------------- *)
(* The theorem.                                                      *)
(* ---------------------------------------------------------------- *)

Lemma yb_main (S : SCH) (t tm tn : En) (YT YTm YTn : TAB)
    (ks : list Fk) (k : Fk) (xn xm : nat) (rep rep' : TM) :
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt t = rr_ok YT ->
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt tm = rr_ok YTm ->
  repr_tables En_eq_dec Fk_eq_dec ud d fuel S tt tn = rr_ok YTn ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
    Obj_eq_dec En_eq_dec (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt t) YT ->
  sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec ud ed
    Obj_eq_dec En_eq_dec (@repr_pres V Ty En Sym Fk Att unit Empty_set Obj S tt tm) YTm ->
  fk_path_end En_eq_dec Fk_eq_dec S t ks = Some tm ->
  fk_path_end En_eq_dec Fk_eq_dec S tm [k] = Some tn ->
  sat_repr YTn xn = Some rep ->
  talg_nf Fk_eq_dec ud YTm (Spec.pi_fk_path_comp.pfc_shift [k] rep) = Some xm ->
  sat_repr YTm xm = Some rep' ->
  talg_nf Fk_eq_dec ud YT (Spec.pi_fk_path_comp.pfc_shift ks rep')
  = talg_nf Fk_eq_dec ud YT (Spec.pi_fk_path_comp.pfc_shift (ks ++ [k]) rep).
Proof.
  intros HT HTm HTn SP SPm Hks Hk Hrep Hxm Hrep'.
  (* rep is a path p from tn *)
  destruct (yb_repr_in YTn xn rep Hrep) as [e0 Hin0].
  destruct (yb_path_row S tn YTn xn e0 rep HTn Hin0) as [p [-> Hp]].
  (* the one-step term k.p, a term of y(tm) of entity e0 *)
  assert (Hkp : fk_path_end En_eq_dec Fk_eq_dec S tm (k :: p) = Some e0).
  { change (k :: p) with ([k] ++ p). rewrite yb_fpe_app, Hk. exact Hp. }
  rewrite yb_shift in Hxm. cbn [app] in Hxm.
  destruct SPm as [NDm [_ [Tm [_ _]]]].
  destruct (Tm e0 (fk_path (k :: p) gen) (yb_sort S tm (k :: p) e0 Hkp))
    as [x [r [Hx [Hinr Hpr]]]].
  rewrite <- yb_nf, Hxm in Hx. injection Hx as <-.
  assert (Er : sat_repr YTm xm = Some r).
  { unfold sat_repr. rewrite (yb_kl_in _ _ _ NDm Hinr). reflexivity. }
  rewrite Er in Hrep'. injection Hrep' as ->.
  (* rep' is a path p' from tm, also to e0 *)
  destruct (yb_path_row S tm YTm xm e0 rep' HTm Hinr) as [p' [-> Hp']].
  (* carry the y(tm) equation to y(t) *)
  destruct (Proofs.prov_eq_transform_cong.prov_eq_transform_cong_proof V Ty En Sym
              Fk Att unit Empty_set unit Empty_set Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec ud ed ud ed Obj_eq_dec En_eq_dec
              (yb_tf S t tm ks) eq_refl (yb_tf_valid S t tm ks Hks)
              _ _ Hpr) as [u [u' [Hu [Hu' Huu]]]].
  rewrite yb_tf_apply in Hu, Hu'. injection Hu as <-. injection Hu' as <-.
  cbn [yb_tf tf_dst] in Huu.
  (* both sides in y(t) *)
  rewrite yb_shift, yb_shift, <- app_assoc. cbn [app].
  assert (HL : fk_path_end En_eq_dec Fk_eq_dec S t (ks ++ p') = Some e0).
  { rewrite yb_fpe_app, Hks. exact Hp'. }
  assert (HR : fk_path_end En_eq_dec Fk_eq_dec S t (ks ++ k :: p) = Some e0).
  { rewrite yb_fpe_app, Hks. exact Hkp. }
  destruct SP as [_ [_ [Tt [Dist _]]]].
  destruct (Tt e0 _ (yb_sort S t _ e0 HL)) as [x1 [r1 [Hx1 [Hin1 Hp1]]]].
  destruct (Tt e0 _ (yb_sort S t _ e0 HR)) as [x2 [r2 [Hx2 [Hin2 Hp2]]]].
  assert (E12 : x1 = x2).
  { apply (Dist x1 x2 e0 e0 r1 r2 Hin1 Hin2).
    unfold pres_provable in *.
    eapply pv_trans; [apply pv_symm; exact Hp1|].
    eapply pv_trans; [apply pv_symm; exact Huu|exact Hp2]. }
  rewrite <- yb_nf in Hx1, Hx2. rewrite Hx1, Hx2, E12. reflexivity.
Qed.

End YB.

Theorem ytab_nf_compose_b : Spec.ytab_nf_compose.ytab_nf_compose.
Proof.
  unfold Spec.ytab_nf_compose.ytab_nf_compose.
  intros V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Obj_eq_dec En_eq_dec d fuel S t tm tn YT YTm YTn ks k xn xm
    rep rep' HT HTm HTn Hdt Hdm Hks Hk Hrep Hxm Hrep'.
  rewrite yb_pend in Hks, Hk.
  apply (yb_main V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
           Att_eq_dec Obj_eq_dec En_eq_dec d fuel S t tm tn YT YTm YTn ks k xn xm
           rep rep' HT HTm HTn
           (yb_presents V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel S t YT HT Hdt)
           (yb_presents V Ty En Sym Fk Att Obj V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec d fuel S tm YTm HTm Hdm)
           Hks Hk Hrep Hxm Hrep').
Qed.

