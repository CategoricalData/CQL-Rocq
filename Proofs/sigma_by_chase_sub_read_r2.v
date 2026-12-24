(* Sub-step sbc2_read_r2 of Spec.sigma_by_chase.sigma_by_chase_iso
: every term of J of a T-entity
   reads back (beta) to an entity term of P whose theta image is
   provably equal to it.
   Route: induction on the term of J. An entity term of J is a chain of
   foreign keys over a generator. Generators: shape clause 5. A T key
   (sbcf_dst k): the induction and congruence. A link: the S-side
   claim of the argument. An S key (sbcf_src k) on the S side: the rule
   for k (sbc_fk_ed), which holds in J (sbc2_rules_hold), and
   congruence along the path of k. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.sigma_pointwise Spec.base_translate
  Spec.pi_universal Spec.pi_inst
  Proofs.dlt_h_ax_ent_core Proofs.base_decide_sound Proofs.lit_bridge
  Proofs.ent_conserv_lits Proofs.declare_monotone Proofs.base_schema_check
  Proofs.base_mapping_check Proofs.base_instance_check Proofs.sigma_tables
  Proofs.sigma_pres.
Set Warnings "-register-all,-notation-for-abbreviation".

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
(* Sorts in a collage's theory, empty context.                         *)
(* ------------------------------------------------------------------ *)

Section Sorts.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation SO Cl t := (Spec.base_decide_sound.sort_of V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory Cl) [] t).
  Local Abbreviation SLk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk
    Att Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec).
  Local Abbreviation HEq := (Spec.base_decide_cong.head_eqb Ty Sym Fk Att
    Gen Sk Obj Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec).

  Lemma rr_srt_eqb_true (s s' : Ty + En) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s' = true -> s = s'.
  Proof.
    destruct s as [a|a], s' as [b|b]; cbn; try discriminate.
    - destruct (Ty_eq_dec a b); [intros _; congruence|discriminate].
    - destruct (En_eq_dec a b); [intros _; congruence|discriminate].
  Qed.

  Lemma rr_srt_eqb_refl (s : Ty + En) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; cbn.
    - destruct (Ty_eq_dec a a); [reflexivity|congruence].
    - destruct (En_eq_dec a a); [reflexivity|congruence].
  Qed.

  Lemma rr_heq_refl (h : head Ty Sym Fk Att Gen Sk Obj) : HEq h h = true.
  Proof.
    destruct h as [f|k|a|g|s|o ty]; cbn;
      try (destruct (Sym_eq_dec f f); [reflexivity|congruence]);
      try (destruct (Fk_eq_dec k k); [reflexivity|congruence]);
      try (destruct (Att_eq_dec a a); [reflexivity|congruence]);
      try (destruct (Gen_eq_dec g g); [reflexivity|congruence]);
      try (destruct (Sk_eq_dec s s); [reflexivity|congruence]).
    destruct (Ty_eq_dec ty ty); [|congruence].
    destruct (Obj_eq_dec o o); [reflexivity|congruence].
  Qed.

  Lemma rr_look_some (h : head Ty Sym Fk Att Gen Sk Obj) e
      (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    In (h, e) l -> exists e', SLk h l = Some e' /\ In (h, e') l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [intros []|].
    destruct (HEq h h') eqn:E.
    - intros _. exists e'. split; [reflexivity|].
      left. rewrite (Proofs.dlt_h_ax_ent_core.head_eqb_true _ _ _ _ _ _ _ _ _ E).
      reflexivity.
    - intros [Hh|Hh].
      + injection Hh as <- <-. rewrite rr_heq_refl in E. discriminate.
      + destruct (IH Hh) as (e2 & He2 & Hin). exists e2. split; [exact He2|].
        right. exact Hin.
  Qed.

  Lemma rr_syms_fk_in (Cl : col) k ss r :
    In (h_fk k, (ss, r)) (kb_syms_of Cl) ->
    exists a b, In (k, (a, b)) (col_fks Cl) /\ ss = [inr a] /\ r = inr b.
  Proof.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries.
    rewrite !in_app_iff, !in_map_iff.
    intros [(p & Hp & _)|[(p & Hp & _)|[(p & Hp & Hin)|[(p & Hp & _)|[(p & Hp & _)|(p & Hp & _)]]]]];
      try discriminate Hp.
    destruct p as [k' [a b]]. cbn in Hp. injection Hp as -> <- <-.
    exists a, b. split; [exact Hin|split; reflexivity].
  Qed.

  Lemma rr_syms_gen_in (Cl : col) g ss r :
    In (h_gen g, (ss, r)) (kb_syms_of Cl) ->
    exists e, In (g, e) (col_gens Cl) /\ r = inr e.
  Proof.
    unfold kb_syms_of, kb_obj_entries, kb_sym_entries, kb_fk_entries,
      kb_att_entries, kb_gen_entries, kb_sk_entries.
    rewrite !in_app_iff, !in_map_iff.
    intros [(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & _)|[(p & Hp & Hin)|(p & Hp & _)]]]]];
      try discriminate Hp.
    destruct p as [g' e]. cbn in Hp. injection Hp as -> <- <-.
    exists e. split; [exact Hin|reflexivity].
  Qed.

  (* The sort of a foreign key term. *)
  Lemma rr_fk_sort_inv (Cl : col) k (u : tm) s :
    SO Cl (t_fk k u) = Some s ->
    exists a b, In (k, (a, b)) (col_fks Cl) /\ s = inr b /\ SO Cl u = Some (inr a).
  Proof.
    unfold Spec.base_decide_sound.sort_of. cbn [Spec.base_decide_cong.kb_sort].
    destruct (SLk (h_fk k) _) as [[ss r]|] eqn:E; [|discriminate].
    destruct ss as [|s0 [|]]; try discriminate.
    match goal with |- match ?X with _ => _ end = _ -> _ =>
      destruct X as [s'|] eqn:Eu end; [|discriminate].
    destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s0 s') eqn:Es;
      [|discriminate].
    intro H. injection H as <-.
    apply rr_srt_eqb_true in Es. subst s'.
    apply Proofs.dlt_h_ax_ent_core.look_in in E.
    destruct (rr_syms_fk_in Cl k [s0] r E) as (a & b & Hin & Hss & ->).
    injection Hss as ->.
    exists a, b. split; [exact Hin|split; [reflexivity|first [exact Eu|reflexivity]]].
  Qed.

  (* An entity term is a generator or a foreign key term. *)
  Lemma rr_ent_sort_inv (Cl : col) (t : tm) en :
    SO Cl t = Some (inr en) ->
    (exists g, t = t_gen g /\ In (g, en) (col_gens Cl)) \/
    (exists k u a, t = t_fk k u /\ In (k, (a, en)) (col_fks Cl) /\
       SO Cl u = Some (inr a)).
  Proof.
    intro H.
    destruct t as [y|f args|a u|k u|g|s|o ty].
    - cbn in H. discriminate.
    - exfalso. revert H. unfold Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_cong.kb_sort].
      destruct (SLk (h_sym f) _) as [[ss r]|] eqn:E; [|discriminate].
      apply Proofs.dlt_h_ax_ent_core.look_in in E.
      apply Proofs.dlt_h_ax_ent_core.syms_res in E. destruct E as [ty ->].
      match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end;
        discriminate.
    - exfalso. revert H. unfold Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_cong.kb_sort].
      destruct (SLk (h_att a) _) as [[ss r]|] eqn:E; [|discriminate].
      apply Proofs.dlt_h_ax_ent_core.look_in in E.
      apply Proofs.dlt_h_ax_ent_core.syms_res in E. destruct E as [ty ->].
      destruct ss as [|s0 [|]]; try discriminate.
      match goal with |- match ?X with _ => _ end = _ -> _ =>
        destruct X end; [|discriminate].
      match goal with |- (if ?b then _ else _) = _ -> _ => destruct b end;
        discriminate.
    - right. destruct (rr_fk_sort_inv Cl k u _ H) as (a & b & Hin & Hb & Hu).
      injection Hb as ->. exists k, u, a. split; [reflexivity|split; assumption].
    - left. exists g. split; [reflexivity|].
      revert H. unfold Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_cong.kb_sort].
      destruct (SLk (h_gen g) _) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. intro H. injection H as ->.
      apply Proofs.dlt_h_ax_ent_core.look_in in E.
      destruct (rr_syms_gen_in Cl g [] (inr en) E) as (e & Hin & He).
      injection He as ->. exact Hin.
    - exfalso. revert H. unfold Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_cong.kb_sort].
      destruct (SLk (h_sk s) _) as [[ss r]|] eqn:E; [|discriminate].
      apply Proofs.dlt_h_ax_ent_core.look_in in E.
      apply Proofs.dlt_h_ax_ent_core.syms_res in E. destruct E as [ty' ->].
      destruct ss; discriminate.
    - exfalso. revert H. unfold Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_cong.kb_sort].
      destruct (SLk (h_obj o ty) _) as [[ss r]|] eqn:E; [|discriminate].
      apply Proofs.dlt_h_ax_ent_core.look_in in E.
      apply Proofs.dlt_h_ax_ent_core.syms_res in E. destruct E as [ty' ->].
      destruct ss; discriminate.
  Qed.

  (* A declared foreign key, with no conflicting declaration, sorts. *)
  Lemma rr_fk_sort (Cl : col) k (u : tm) a b :
    keys_agree (col_fks Cl) ->
    In (k, (a, b)) (col_fks Cl) ->
    SO Cl u = Some (inr a) ->
    SO Cl (t_fk k u) = Some (inr b).
  Proof.
    intros HK Hin Hu.
    assert (Hk : In (h_fk k, ([@inr Ty En a], @inr Ty En b)) (kb_syms_of Cl)).
    { unfold kb_syms_of, kb_fk_entries. rewrite !in_app_iff. right; right; left.
      apply in_map_iff. exists (k, (a, b)). split; [reflexivity|exact Hin]. }
    destruct (rr_look_some _ _ _ Hk) as (e' & He' & Hin').
    destruct e' as [ss r].
    destruct (rr_syms_fk_in Cl k ss r Hin') as (a' & b' & Hin2 & -> & ->).
    pose proof (HK k (a, b) (a', b') Hin Hin2) as Heq. injection Heq as <- <-.
    unfold Spec.base_decide_sound.sort_of in *. cbn [Spec.base_decide_cong.kb_sort].
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl).
    rewrite He'.
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl) in Hu.
    rewrite Hu, rr_srt_eqb_refl. reflexivity.
  Qed.

End Sorts.

(* ------------------------------------------------------------------ *)
(* Provable equality in a presentation, empty context.                 *)
(* ------------------------------------------------------------------ *)

Section Prov.
  Context {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation SO X t := (Spec.base_decide_sound.sort_of V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage X)) [] t).
  Local Abbreviation PP X t u := (Spec.base_saturate_correct.pres_provable
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec X t u).

  Lemma rr_wsorted (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (u v : tm) s :
    PP X u v -> SO X u = Some s -> SO X v = Some s.
  Proof.
    intros H Hu.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof V Ty En Sym
      Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ [] u v H)
      as (_ & s' & H1 & H2).
    rewrite Hu in H1. injection H1 as <-. exact H2.
  Qed.

  Lemma rr_trans (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (u v w : tm) :
    PP X u v -> PP X v w -> PP X u w.
  Proof.
    intros H1 H2. eapply Spec.base_decide_sound.pv_trans; eassumption.
  Qed.

  Lemma rr_fk_cong (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) k (u v : tm) s :
    PP X u v -> SO X (t_fk k u) = Some s -> PP X (t_fk k u) (t_fk k v).
  Proof.
    intros H Hs.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof V Ty En Sym
      Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ [] u v H)
      as (_ & s' & H1 & H2).
    eapply Spec.base_decide_sound.pv_fk; [exact H|exact Hs|].
    rewrite <- Hs. unfold Spec.base_decide_sound.sort_of in *.
    cbn [Spec.base_decide_cong.kb_sort]. rewrite H1, H2. reflexivity.
  Qed.

  Lemma rr_path_inner (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (ks : list Fk) (w : tm) s :
    SO X (Spec.base_translate.apply_path ks w) = Some s ->
    exists s', SO X w = Some s'.
  Proof.
    revert w s. induction ks as [|k ks IH]; intros w s H.
    - exists s. exact H.
    - destruct (IH (t_fk k w) s H) as (s1 & Hs1).
      destruct (rr_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ k w s1 Hs1)
        as (a & _ & _ & _ & Hw).
      exists (inr a). exact Hw.
  Qed.

  Lemma rr_path_cong (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (ks : list Fk) (u v : tm) s :
    PP X u v -> SO X (Spec.base_translate.apply_path ks u) = Some s ->
    PP X (Spec.base_translate.apply_path ks u)
         (Spec.base_translate.apply_path ks v).
  Proof.
    revert u v s. induction ks as [|k ks IH]; intros u v s H Hs.
    - exact H.
    - cbn [Spec.base_translate.apply_path fold_left] in *.
      change (Spec.base_translate.apply_path (k :: ks) u) with
        (Spec.base_translate.apply_path ks (t_fk k u)) in Hs.
      change (PP X (Spec.base_translate.apply_path ks (t_fk k u))
                   (Spec.base_translate.apply_path ks (t_fk k v))).
      apply (IH _ _ s); [|exact Hs].
      destruct (rr_path_inner X ks (t_fk k u) s Hs) as (s1 & Hs1).
      exact (rr_fk_cong X k u v s1 H Hs1).
  Qed.

  (* Provable with accepted literals, from an entity term: provable. *)
  Lemma rr_lit_to_pres (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (u v : tm) en :
    SO X u = Some (inr en) ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage X))
      (Spec.sigma_pointwise.lit_ok java_tys obj_test (inst_sch X)) [] u v ->
    PP X u v.
  Proof.
    intros Hs Hl.
    destruct (proj1 (Proofs.lit_bridge.lit_bridge_pu_eq_proof V Ty En Sym Fk
      Att Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec X u v) Hl)
      as (js & _ & Hpe).
    unfold Spec.base_saturate_correct.pres_provable.
    refine (Proofs.ent_conserv_lits.ent_conserv_lits_th_with_proof
              V Ty En Sym Fk Att Gen Sk Obj Cls java_tys obj_test
              V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec X js [u; v] u v en _ Hpe).
    unfold Spec.pi_universal.pu_th_with.
    rewrite (Proofs.declare_monotone.declare_monotone_dec_collage_proof
               _ _ _ _ _ _ _ _ _ X).
    eapply Proofs.declare_monotone.declare_monotone_sort_proof; [apply incl_nil_l|].
    rewrite Proofs.declare_monotone.declare_monotone_nil_proof.
    exact Hs.
  Qed.

End Prov.

(* ------------------------------------------------------------------ *)
(* Lists: sbc_all, dedup_keys, assoc_lookup.                           *)
(* ------------------------------------------------------------------ *)

Lemma rr_all_in {A B E : Type} (f : A -> (B + E)%type) (l : list A) bs :
  sbc_all f l = inl bs -> forall a, In a l -> exists b, f a = inl b /\ In b bs.
Proof.
  revert bs. induction l as [|a0 l IH]; intros bs H a Ha; [destruct Ha|].
  cbn in H. destruct (f a0) as [b0|e0] eqn:Ef; [|discriminate].
  destruct (sbc_all f l) as [bs'|e1] eqn:El; [|discriminate].
  injection H as <-. destruct Ha as [<-|Ha].
  - exists b0. split; [exact Ef|left; reflexivity].
  - destruct (IH bs' eq_refl a Ha) as (b & Hb & Hin).
    exists b. split; [exact Hb|right; exact Hin].
Qed.

Lemma rr_all_out {A B E : Type} (f : A -> (B + E)%type) (l : list A) bs :
  sbc_all f l = inl bs -> forall b, In b bs -> exists a, In a l /\ f a = inl b.
Proof.
  revert bs. induction l as [|a0 l IH]; intros bs H b Hb.
  - cbn in H. injection H as <-. destruct Hb.
  - cbn in H. destruct (f a0) as [b0|e0] eqn:Ef; [|discriminate].
    destruct (sbc_all f l) as [bs'|e1] eqn:El; [|discriminate].
    injection H as <-. destruct Hb as [<-|Hb].
    + exists a0. split; [left; reflexivity|exact Ef].
    + destruct (IH bs' eq_refl b Hb) as (a & Ha & Hfa).
      exists a. split; [right; exact Ha|exact Hfa].
Qed.

Lemma rr_dedup_in {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  In (k, v) l -> exists v', In (k, v') (dedup_keys K_eq_dec l).
Proof.
  unfold dedup_keys.
  induction l as [|[k1 v1] l IH]; intros H; [destruct H|].
  cbn [dedup_by]. destruct H as [Hh|Ht].
  - injection Hh as -> ->. exists v. left. reflexivity.
  - destruct (IH Ht) as (v' & Hv').
    destruct (K_eq_dec k1 k) as [->|Hne].
    + exists v1. left. reflexivity.
    + exists v'. right. apply filter_In. split; [exact Hv'|].
      cbn. destruct (K_eq_dec k1 k); [contradiction|reflexivity].
Qed.

Lemma rr_dedup_sub {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) p :
  In p (dedup_keys K_eq_dec l) -> In p l.
Proof.
  unfold dedup_keys.
  induction l as [|p1 l IH]; cbn [dedup_by]; intros H; [destruct H|].
  destruct H as [<-|H]; [left; reflexivity|].
  right. apply filter_In in H. apply IH. exact (proj1 H).
Qed.

Lemma rr_lookup_has {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k :
  has_key l k -> exists v, assoc_lookup K_eq_dec k l = Some v.
Proof.
  intros [v0 H]. induction l as [|[k1 v1] l IH]; [destruct H|].
  cbn. destruct (K_eq_dec k k1) as [->|Hne]; [exists v1; reflexivity|].
  destruct H as [Hh|Ht]; [injection Hh as -> ->; contradiction|].
  exact (IH Ht).
Qed.

(* ------------------------------------------------------------------ *)
(* The one schema, the rules, theta and beta.                          *)
(* ------------------------------------------------------------------ *)

Section Chase.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.

  Local Abbreviation FkQ := (sbc_fk En1 Fk1 Fk2).
  Local Abbreviation AttQ := (Att1 + Att2)%type.
  Local Abbreviation EnQ := (En1 + En2)%type.

  Lemma rr_C_fks (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) f a b :
    sbc_schema En1_eq_dec M = inl C ->
    In (f, (a, b)) (sch_fks C) ->
    match f with
    | sbcf_src k => exists a1 b1, a = inl a1 /\ b = inl b1 /\
                      In (k, (a1, b1)) (sch_fks (map_src M))
    | sbcf_dst k => exists a2 b2, a = inr a2 /\ b = inr b2 /\
                      In (k, (a2, b2)) (sch_fks (map_dst M))
    | sbcf_link e => a = inl e /\ exists e2, b = inr e2 /\
                      map_en_img En1_eq_dec M e = Some e2
    end.
  Proof.
    unfold sbc_schema. intro HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_fks]. rewrite !in_app_iff, !in_map_iff.
    intros [(p & Hp & Hin)|[(p & Hp & Hin)|Hin]].
    - destruct p as [k [a1 b1]]. cbn in Hp. injection Hp as <- <- <-.
      exists a1, b1. split; [reflexivity|split; [reflexivity|exact Hin]].
    - destruct p as [k [a2 b2]]. cbn in Hp. injection Hp as <- <- <-.
      exists a2, b2. split; [reflexivity|split; [reflexivity|exact Hin]].
    - destruct (rr_all_out _ _ _ EL _ Hin) as (e & _ & He).
      unfold sbc_link_entry in He.
      destruct (map_en_img En1_eq_dec M e) as [e2|] eqn:Em; [|discriminate].
      injection He as <- <- <-.
      split; [reflexivity|]. exists e2. split; [reflexivity|exact Em].
  Qed.

  Lemma rr_C_link (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) e e2 :
    sbc_schema En1_eq_dec M = inl C ->
    In e (sch_ens (map_src M)) -> map_en_img En1_eq_dec M e = Some e2 ->
    In (sbcf_link e, (inl e, inr e2)) (sch_fks C).
  Proof.
    unfold sbc_schema. intros HC He Hm.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_fks]. rewrite !in_app_iff. right; right.
    destruct (rr_all_in _ _ _ EL e He) as (b & Hb & Hin).
    unfold sbc_link_entry in Hb. rewrite Hm in Hb. injection Hb as <-. exact Hin.
  Qed.

  Lemma rr_C_ens (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) e :
    sbc_schema En1_eq_dec M = inl C ->
    In (inl e) (sch_ens C) -> In e (sch_ens (map_src M)).
  Proof.
    unfold sbc_schema. intros HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_ens]. rewrite in_app_iff, !in_map_iff.
    intros [(e' & He & Hin)|(e' & He & _)]; [|discriminate].
    injection He as ->. exact Hin.
  Qed.

  (* The ed of a foreign key k: e0 -> e1 of S, in the rule on e0. *)
  Lemma rr_rules_in (x : V) (ens : list En1)
      (eds : list (ed V Ty EnQ Sym FkQ AttQ Obj)) ed0 s lr :
    In ed0 eds -> In s ens -> sbc_ed_en ed0 = Some s -> In lr (ed_ewh ed0) ->
    exists r0, In r0 (sbc_rules En1_eq_dec x ens eds) /\
      sbc_ed_en r0 = Some s /\ In lr (ed_ewh r0).
  Proof.
    intros Hed Hs Hen Hlr.
    assert (Hc : In lr (flat_map (@ed_ewh _ _ _ _ _ _ _)
      (filter (fun e => match sbc_ed_en e with
                        | Some s' => if En1_eq_dec s s' then true else false
                        | None => false
                        end) eds))).
    { apply in_flat_map. exists ed0. split; [|exact Hlr].
      apply filter_In. split; [exact Hed|].
      rewrite Hen. destruct (En1_eq_dec s s); [reflexivity|congruence]. }
    exists (Build_ed [(x, s_en (inl s))] [] []
      (flat_map (@ed_ewh _ _ _ _ _ _ _)
        (filter (fun e => match sbc_ed_en e with
                          | Some s' => if En1_eq_dec s s' then true else false
                          | None => false
                          end) eds)) false).
    split; [|split; [reflexivity|exact Hc]].
    unfold sbc_rules. apply in_flat_map. exists s.
    split; [apply nodup_In; exact Hs|].
    revert Hc.
    match goal with |- _ -> In _ (match ?c with [] => _ | _ :: _ => _ end) =>
      destruct c end.
    - intros [].
    - intros _. left. reflexivity.
  Qed.

  Lemma rr_rule (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (eds0 : list (ed V Ty EnQ Sym FkQ AttQ Obj)) k e0 e1 :
    sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0 ->
    keys_agree (sch_fks (map_src M)) ->
    In (k, (e0, e1)) (sch_fks (map_src M)) -> In e0 (sch_ens (map_src M)) ->
    exists st path, map_fk_img Fk1_eq_dec M k = Some (st, path) /\
      exists r0, In r0 (sbc_rules En1_eq_dec x (sch_ens (map_src M)) eds0) /\
        sbc_ed_en r0 = Some e0 /\
        In (t_fk (sbcf_link e1) (t_fk (sbcf_src k) (t_var x)),
            Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
              (t_fk (sbcf_link e0) (t_var x))) (ed_ewh r0).
  Proof.
    intros Heds HK Hin He0.
    destruct (rr_dedup_in Fk1_eq_dec _ _ _ Hin) as (v' & Hd).
    pose proof (HK k _ _ Hin (rr_dedup_sub Fk1_eq_dec _ _ Hd)) as Hv.
    subst v'.
    unfold sbc_eds in Heds.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M))))
      as [l1|err] eqn:E1; [|discriminate].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M))))
      as [l2|err] eqn:E2; [|discriminate].
    injection Heds as <-.
    destruct (rr_all_in _ _ _ E1 _ Hd) as (ed0 & Hed0 & Hin0).
    unfold sbc_fk_ed in Hed0. cbn [fst snd] in Hed0.
    destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Hfk;
      [|discriminate].
    injection Hed0 as <-.
    exists st, path. split; [reflexivity|].
    apply (rr_rules_in x _ _ (sbc_ed x e0
      (t_fk (sbcf_link e1) (t_fk (sbcf_src k) (t_var x)))
      (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
         (t_fk (sbcf_link e0) (t_var x))))).
    - apply in_or_app. left. exact Hin0.
    - exact He0.
    - reflexivity.
    - left. reflexivity.
  Qed.

  Lemma rr_subst_path (x : V) (ks : list FkQ)
      (t0 : sch_term V Ty Sym FkQ AttQ Obj)
      (w : term V Ty Sym FkQ AttQ G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift (Spec.base_translate.apply_path ks t0))
    = Spec.base_translate.apply_path ks
        (Spec.base_translate.term_subst1 V_eq_dec x w
           (Spec.base_translate.sch_term_lift t0)).
  Proof.
    revert t0. induction ks as [|k ks IH]; intro t0; [reflexivity|].
    change (Spec.base_translate.apply_path (k :: ks) t0) with
      (Spec.base_translate.apply_path ks (t_fk k t0)).
    rewrite IH. reflexivity.
  Qed.

  Lemma rr_subst_var (x : V) (w : term V Ty Sym FkQ AttQ G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
         (t_var (Fk := FkQ) (Att := AttQ) (Sym := Sym) (Ty := Ty)
                (Gen := Empty_set) (Sk := Empty_set) (Obj := Obj) x)) = w.
  Proof.
    cbn. destruct (V_eq_dec x x); [reflexivity|congruence].
  Qed.

  Lemma rr_th_fk (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (t : transform V Ty EnQ Sym FkQ AttQ Gen Sk G S Obj)
      (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) q k :
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q ->
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t (t_fk k p)
      = Some (t_fk (sbcf_dst k) q).
  Proof.
    unfold sbc2_theta, sbc_lift_dst. intro H.
    cbn [sbc_term_map sbc2_gsub]. rewrite H. reflexivity.
  Qed.

  Lemma rr_th_path (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (t : transform V Ty EnQ Sym FkQ AttQ Gen Sk G S Obj)
      (path : list Fk2) (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) q :
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q ->
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t
      (Spec.base_translate.apply_path path p)
      = Some (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) q).
  Proof.
    revert p q. induction path as [|k path IH]; intros p q H; [exact H|].
    change (Spec.base_translate.apply_path (k :: path) p) with
      (Spec.base_translate.apply_path path (t_fk k p)).
    cbn [map].
    change (Spec.base_translate.apply_path (sbcf_dst k :: map sbcf_dst path) q) with
      (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
         (t_fk (sbcf_dst k) q)).
    apply IH. apply rr_th_fk. exact H.
  Qed.

End Chase.

(* ------------------------------------------------------------------ *)
(* R2 for one stage, from the facts the stage gives.                   *)
(* ------------------------------------------------------------------ *)

Section Main.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable G_eq_dec    : forall x y : G,    {x = y} + {x <> y}.
  Variable S_eq_dec    : forall x y : S,    {x = y} + {x <> y}.
  Variable x : V.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable P : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj.
  Variable Q : inst_pres V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj.
  Variable C : schema V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj.
  Variable eds0 : list (ed V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) Obj).
  Variable igb : G -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable isb : S -> option (term V Ty Sym Fk2 Att2 Gen Sk Obj).
  Variable t : transform V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2)
                 Gen Sk G S Obj.

  Local Abbreviation EnQd := (sbc_sum_eq_dec En1_eq_dec En2_eq_dec).
  Local Abbreviation FkQd := (sbc_fk_eq_dec En1_eq_dec Fk1_eq_dec Fk2_eq_dec).
  Local Abbreviation AttQd := (sbc_sum_eq_dec Att1_eq_dec Att2_eq_dec).
  Local Abbreviation QS q := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
    (Spec.base_saturate_correct.col_theory (inst_collage Q)) [] q).
  Local Abbreviation PS p := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage P)) [] p).
  Local Abbreviation QPP u v := (Spec.base_saturate_correct.pres_provable
    V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
    Q u v).
  Local Abbreviation LQ u v := (sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q u v).
  Local Abbreviation be := (sbc2_back V_eq_dec Fk1_eq_dec Att1_eq_dec M igb isb).
  Local Abbreviation th := (sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t).

  Local Abbreviation QFKI := (rr_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation QENT := (rr_ent_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation QFKS := (rr_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation PFKS := (rr_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation QLIT := (rr_lit_to_pres java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QWS := (rr_wsorted V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QTR := (rr_trans V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QFC := (rr_fk_cong V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QPC := (rr_path_cong V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QPI := (rr_path_inner V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).

  Hypothesis HC : sbc_schema En1_eq_dec M = inl C.
  Hypothesis HQC : inst_sch Q = C.
  Hypothesis HKQ : keys_agree (sch_fks (inst_sch Q)).
  Hypothesis HKS : keys_agree (sch_fks (map_src M)).
  Hypothesis HSend : forall k en1 en2, In (k, (en1, en2)) (sch_fks (map_src M)) ->
    In en2 (sch_ens (map_src M)) /\ In en1 (sch_ens (map_src M)).
  Hypothesis HKT : keys_agree (sch_fks (map_dst M)).
  Hypothesis HPT : inst_sch P = map_dst M.
  Hypothesis Hmapen : forall e, In e (sch_ens (map_src M)) -> has_key (map_ens M) e.
  Hypothesis Heds : sbc_eds (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
    V_eq_dec Fk1_eq_dec Att1_eq_dec x M = inl eds0.
  Hypothesis HQgens : forall g en, In (g, en) (inst_gens Q) ->
    In en (sch_ens (inst_sch Q)).
  Hypothesis Hgens : forall g' (ep : En1 + En2), In (g', ep) (inst_gens Q) ->
     exists p e2, igb g' = Some p /\ sbc2_en_back En1_eq_dec M ep = Some e2 /\
       Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P e2 p /\
       exists p', th p = Some p' /\
         LQ (match ep with
             | inl e => t_fk (sbcf_link e) (t_gen g')
             | inr _ => t_gen g'
             end) p'.
  Hypothesis Hrules : sbc2_rules_hold java_tys obj_test V_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec G_eq_dec S_eq_dec Obj_eq_dec x M eds0 Q.

  Lemma rr_Qfk p : In p (col_fks (inst_collage Q)) -> In p (sch_fks C).
  Proof. intro H. rewrite <- HQC. exact H. Qed.

  Lemma rr_QfkC p : In p (sch_fks C) -> In p (col_fks (inst_collage Q)).
  Proof. intro H. rewrite <- HQC in H. exact H. Qed.

  Lemma rr_QK : keys_agree (col_fks (inst_collage Q)).
  Proof. exact HKQ. Qed.

  Lemma rr_Qgen g en : In (g, en) (col_gens (inst_collage Q)) -> In (g, en) (inst_gens Q).
  Proof. intro H. exact H. Qed.

  Lemma rr_Pfk p : In p (sch_fks (map_dst M)) -> In p (col_fks (inst_collage P)).
  Proof. intro H. change (In p (sch_fks (inst_sch P))). rewrite HPT. exact H. Qed.

  Lemma rr_PK : keys_agree (col_fks (inst_collage P)).
  Proof. change (keys_agree (sch_fks (inst_sch P))). rewrite HPT. exact HKT. Qed.

  Lemma rr_link_sort e1 e2 (u : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    In e1 (sch_ens (map_src M)) -> map_en_img En1_eq_dec M e1 = Some e2 ->
    QS u = Some (inr (inl e1)) ->
    QS (t_fk (sbcf_link e1) u) = Some (inr (inr e2)).
  Proof.
    intros He Hm Hu.
    exact (QFKS _ u _ _ rr_QK (rr_QfkC _ (rr_C_link En1_eq_dec M C e1 e2 HC He Hm)) Hu).
  Qed.

  (* Along a path of T's foreign keys read in J, the read back sorts. *)
  Lemma rr_reflect_path (path : list Fk2) :
    forall (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj)
           (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) a s,
    QS w = Some (inr (inr a)) -> PS p = Some (inr a) ->
    QS (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) w)
      = Some s ->
    exists b, s = inr (inr b) /\
      PS (Spec.base_translate.apply_path path p) = Some (inr b).
  Proof.
    induction path as [|k path IH]; intros w p a s Hw Hp Hs.
    - cbn [map Spec.base_translate.apply_path fold_left] in Hs.
      exists a. rewrite Hw in Hs. injection Hs as <-.
      split; [reflexivity|exact Hp].
    - change (QS (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
                (t_fk (sbcf_dst k) w)) = Some s) in Hs.
      destruct (QPI _ _ _ Hs) as (s1 & Hs1).
      destruct (QFKI _ _ _ Hs1) as (a' & b' & Hin & Hb' & Hw').
      rewrite Hw in Hw'. injection Hw' as <-.
      pose proof (rr_C_fks En1_eq_dec M C _ _ _ HC (rr_Qfk _ Hin)) as Hc.
      cbv beta iota in Hc.
      destruct Hc as (a2 & b2 & Ha2 & Hb2 & Hk).
      injection Ha2 as <-. subst b' s1.
      change (exists b, s = inr (inr b) /\
        PS (Spec.base_translate.apply_path path (t_fk k p)) = Some (inr b)).
      apply (IH (t_fk (sbcf_dst k) w) (t_fk k p) b2 s Hs1); [|exact Hs].
      exact (PFKS k p a b2 rr_PK (rr_Pfk _ Hk) Hp).
  Qed.

  Lemma rr_subst_fk1 k (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
         (t_fk (Gen := Empty_set) (Sk := Empty_set) k (t_var x))) = t_fk k w.
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma rr_subst_fk2 k1 k2
      (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
         (t_fk (Gen := Empty_set) (Sk := Empty_set) k1 (t_fk k2 (t_var x))))
      = t_fk k1 (t_fk k2 w).
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma rr_claim (q : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    (forall e, QS q = Some (inr (inr e)) ->
       exists p q', be q = Some p /\ PS p = Some (inr e) /\ th p = Some q' /\
         QPP q q') /\
    (forall e1, QS q = Some (inr (inl e1)) ->
       exists e2 p q', map_en_img En1_eq_dec M e1 = Some e2 /\ be q = Some p /\
         PS p = Some (inr e2) /\ th p = Some q' /\
         QPP (t_fk (sbcf_link e1) q) q').
  Proof.
    induction q as [y|f args|a u IHu|k u IHu|g|s0|o ty].
    1-3,6-7:
      split; intros ? Hs; exfalso;
      destruct (QENT _ _ Hs) as [(g0 & Hg & _)|(k0 & u0 & a0 & Hk & _)];
      discriminate.
    - (* a foreign key *)
      destruct IHu as [IHA IHB].
      split.
      + intros e Hs.
        destruct (QFKI _ _ _ Hs) as (a & b & Hin & Hb & Hu).
        pose proof (rr_C_fks En1_eq_dec M C _ _ _ HC (rr_Qfk _ Hin)) as Hc.
        destruct k as [k1|k2|e1']; cbv beta iota in Hc.
        * destruct Hc as (a1 & b1 & _ & -> & _). discriminate Hb.
        * destruct Hc as (a2 & b2 & -> & -> & Hk).
          injection Hb as <-.
          destruct (IHA a2 Hu) as (p & q' & Hbe & HPp & Hth & Hpp).
          exists (t_fk k2 p), (t_fk (sbcf_dst k2) q').
          split; [cbn [sbc2_back]; rewrite Hbe; reflexivity|].
          split; [exact (PFKS k2 p a2 e rr_PK (rr_Pfk _ Hk) HPp)|].
          split; [exact (rr_th_fk Gen_eq_dec Sk_eq_dec I t p q' k2 Hth)|].
          exact (QFC (sbcf_dst k2) u q' _ Hpp Hs).
        * destruct Hc as (-> & e2' & -> & Hm).
          injection Hb as ->.
          destruct (IHB e1' Hu) as (e2 & p & q' & Hm' & Hbe & HPp & Hth & Hpp).
          rewrite Hm in Hm'. injection Hm' as <-.
          exists p, q'.
          split; [cbn [sbc2_back]; exact Hbe|].
          split; [exact HPp|]. split; [exact Hth|]. exact Hpp.
      + intros e1 Hs.
        destruct (QFKI _ _ _ Hs) as (a & b & Hin & Hb & Hu).
        pose proof (rr_C_fks En1_eq_dec M C _ _ _ HC (rr_Qfk _ Hin)) as Hc.
        destruct k as [k1|k2|e1']; cbv beta iota in Hc.
        * destruct Hc as (a1 & b1 & -> & -> & Hk).
          injection Hb as <-.
          destruct (IHB a1 Hu) as (e2a & p & q' & Hma & Hbe & HPp & Hth & Hpp).
          destruct (HSend _ _ _ Hk) as (Hb1S & Ha1S).
          destruct (rr_rule V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0
                      k1 a1 e1 Heds HKS Hk Ha1S)
            as (st & path & Hfk & r0 & Hr0 & Hen & Hlr).
          destruct (rr_lookup_has En1_eq_dec (map_ens M) e1 (Hmapen e1 Hb1S))
            as (e2b & Hmb).
          change (map_en_img En1_eq_dec M e1 = Some e2b) in Hmb.
          assert (Hl : LQ (t_fk (sbcf_link e1) (t_fk (sbcf_src k1) u))
                          (Spec.base_translate.apply_path
                             (map (@sbcf_dst En1 Fk1 Fk2) path)
                             (t_fk (sbcf_link a1) u))).
          { pose proof (Hrules r0 a1 _ _ u Hr0 Hen Hlr Hu) as H.
            rewrite (rr_subst_path V_eq_dec x (map (@sbcf_dst En1 Fk1 Fk2) path)
                       (t_fk (sbcf_link a1) (t_var x)) u) in H.
            rewrite rr_subst_fk1, rr_subst_fk2 in H. exact H. }
          assert (Hsw : QS (t_fk (sbcf_link e1) (t_fk (sbcf_src k1) u))
                        = Some (inr (inr e2b)))
            by exact (rr_link_sort e1 e2b _ Hb1S Hmb Hs).
          pose proof (QLIT _ _ (inr e2b) Hsw Hl) as Hpp1.
          pose proof (QWS _ _ _ Hpp1 Hsw) as Hsr.
          pose proof (QPC (map (@sbcf_dst En1 Fk1 Fk2) path) _ _ _ Hpp Hsr) as Hpp2.
          pose proof (rr_link_sort a1 e2a u Ha1S Hma Hu) as Hsl.
          destruct (rr_reflect_path path _ p e2a _ Hsl HPp Hsr) as (b & Hbb & HPb).
          injection Hbb as <-.
          exists e2b, (Spec.base_translate.apply_path path p),
            (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) q').
          split; [exact Hmb|].
          split; [cbn [sbc2_back]; rewrite Hbe, Hfk; reflexivity|].
          split; [exact HPb|].
          split; [exact (rr_th_path Gen_eq_dec Sk_eq_dec I t path p q' Hth)|].
          exact (QTR _ _ _ Hpp1 Hpp2).
        * destruct Hc as (a2 & b2 & _ & -> & _). discriminate Hb.
        * destruct Hc as (_ & e2' & -> & _). discriminate Hb.
    - (* a generator *)
      split.
      + intros e Hs.
        destruct (QENT _ _ Hs) as [(g0 & Hg & Hin)|(k0 & u0 & a0 & Hk & _)];
          [|discriminate].
        injection Hg as <-.
        destruct (Hgens g (inr e) (rr_Qgen _ _ Hin))
          as (p & e2 & Hig & Hen & HPp & p' & Hth & Hl).
        cbn [sbc2_en_back] in Hen. injection Hen as <-.
        exists p, p'.
        split; [exact Hig|]. split; [exact HPp|]. split; [exact Hth|].
        exact (QLIT _ _ (inr e) Hs Hl).
      + intros e1 Hs.
        destruct (QENT _ _ Hs) as [(g0 & Hg & Hin)|(k0 & u0 & a0 & Hk & _)];
          [|discriminate].
        injection Hg as <-.
        pose proof (rr_Qgen _ _ Hin) as Hin'.
        destruct (Hgens g (inl e1) Hin')
          as (p & e2 & Hig & Hen & HPp & p' & Hth & Hl).
        cbn [sbc2_en_back] in Hen.
        assert (He1 : In e1 (sch_ens (map_src M))).
        { apply (rr_C_ens En1_eq_dec M C e1 HC). rewrite <- HQC.
          exact (HQgens _ _ Hin'). }
        pose proof (rr_link_sort e1 e2 _ He1 Hen Hs) as Hsl.
        exists e2, p, p'.
        split; [exact Hen|]. split; [exact Hig|]. split; [exact HPp|].
        split; [exact Hth|].
        exact (QLIT _ _ (inr e2) Hsl Hl).
  Qed.

End Main.

(* ------------------------------------------------------------------ *)
(* The sub-step.                                                       *)
(* ------------------------------------------------------------------ *)

Theorem sbc2_read_r2_proof : Proofs.sigma_by_chase_iface2.sbc2_read_r2.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t.
  cbv zeta. intro Hok.
  destruct Hok as [Hpre Hrules].
  destruct Hpre as (Hhyps & HC & Heds & Hshape & Hsat & _).
  destruct Hhyps as (_ & _ & _ & _ & _ & _ & _ & HchkS & HchkT & _ & HchkM & Htab).
  destruct Hshape as (HQC & _ & _ & _ & Hgens & _ & _).
  destruct Hsat as (HchkQ & HichkQ & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkQ) as (_ & HKQ & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkS) as (_ & HKS & _ & _ & HSend & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkT) as (_ & HKT & _).
  destruct (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HichkQ) as (_ & _ & HQgens & _).
  destruct (proj1 (Proofs.base_mapping_check.map_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkM)
    as (_ & _ & _ & _ & _ & _ & Hmapen & _).
  assert (HPT : inst_sch (sgt_out_pres out) = map_dst M).
  { destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _].
    exact (proj1 (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp)). }
  unfold sbc2_r2. intros e q Hq.
  destruct (proj1 (rr_claim java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec x M I
    (sgt_out_pres out) (chi_pres J) C eds0 igb isb t
    HC HQC HKQ HKS HSend HKT HPT Hmapen Heds HQgens Hgens Hrules q) e Hq)
    as (p & q' & H1 & H2 & H3 & H4).
  exists p, q'. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. exact H4.
Qed.

Print Assumptions sbc2_read_r2_proof.
