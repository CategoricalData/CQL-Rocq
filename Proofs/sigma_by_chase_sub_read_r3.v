(* Proof of sbc2_read_r3 (Proofs/sigma_by_chase_iface2.v), a sub-step of
   Spec.sigma_by_chase.sigma_by_chase_iso (piece sigma-by-chase).
   Claim: for entity terms p, p' of P of one entity, with theta images q, q'
   in J: J proves q = q' iff P proves p = p'.
   Route. (=>) read J's derivations back along beta (sbc2_back), entity
   sorts only, the way Proofs.sigma_pw_trans_prov reads I's derivations
   along the translation; theta then beta is P-provably the identity.
   (<=) push P's derivations forward along theta; P's instance equations
   come from I's through the rules holding in J (the link squares). *)

From Stdlib Require Import List Permutation Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_schema_check
  Spec.base_instance Spec.base_collage Spec.base_decide_free Spec.base_decide_cong
  Spec.base_decide_sound Spec.base_saturate Spec.base_saturate_correct
  Spec.base_diverge_guard Spec.base_mapping_eqs Spec.sigma_pres Spec.sigma_tables
  Spec.sigma_pointwise Spec.base_talg Spec.rel_sigma_eds Spec.rel_chase
  Spec.base_transform Spec.sigma_by_chase Proofs.sigma_by_chase_iface
  Proofs.sigma_by_chase_iface2.
From CqlCoq Require Import Proofs.base_term_type Proofs.map_trans_respects_tables
  Proofs.map_trans_respects_core Proofs.sigma_pres Proofs.base_decide_sound
  Proofs.sigma_pw_trans_sort Proofs.sigma_pw_trans_prov.
From CqlCoq Require Proofs.sigma_by_chase_sub_read_r1 Spec.lit_bridge Proofs.lit_bridge Spec.ent_conserv_lits
  Proofs.ent_conserv_lits Spec.pi_inst Spec.base_instance_check
  Proofs.base_instance_check Proofs.base_mapping_check Spec.map_respects_lits
  Spec.pi_universal Proofs.dlt_h_ax_ent_core Proofs.declare_monotone
  Proofs.base_schema_check Proofs.sigma_tables
  Proofs.eval_comp_law_coeval_s_tr_prov_skel
  Proofs.sigma_by_chase_sub_read_r1 Proofs.sigma_by_chase_sub_read_r2.
Set Warnings "-register-all,-notation-for-abbreviation".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ---------------- conservativity: literals at entity sort ---------------- *)

Section Cons.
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

  Lemma r3_cons (IP : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (lok : Obj * Ty -> Prop) (t u : term V Ty Sym Fk Att Gen Sk Obj) (en : En) :
    sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_theory (inst_collage IP)) [] t = Some (inr en) ->
    lit_provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_theory (inst_collage IP)) lok [] t u ->
    provable Vd Tyd Symd Fkd Attd Gend Skd Objd End
      (col_theory (inst_collage IP)) [] t u.
  Proof.
    intros Hs [L [_ HP]].
    apply (Proofs.ent_conserv_lits.ent_conserv_lits_dec_collage_proof
             V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
             IP L [] t u en).
    - pose proof (Proofs.lit_bridge.lit_bridge_dec_collage_sort_proof
                 V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
                 IP L [] t) as E.
      unfold col_theory in *. rewrite E.
      unfold sort_of in *. revert Hs. apply ksort_mono.
      intros h e H. cbn [with_lits kb_syms]. rewrite lk_app, H. reflexivity.
    - pose proof (proj2 (Proofs.lit_bridge.lit_bridge_dec_collage_provable_proof
                 V Ty En Sym Fk Att Gen Sk Obj Vd Tyd Symd Fkd Attd Gend Skd Objd End
                 IP L [] t u) HP) as E.
      unfold col_theory in *. exact E.
  Qed.
End Cons.

(* ------------------------------------------------------------------ *)
(* Paths of foreign keys.                                              *)
(* ------------------------------------------------------------------ *)

Lemma r3_ap_snoc {V Ty Sym Fk Att Gen Sk Obj : Type} (ks : list Fk) k
    (u : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_translate.apply_path (ks ++ [k]) u
  = t_fk k (Spec.base_translate.apply_path ks u).
Proof.
  unfold Spec.base_translate.apply_path. rewrite fold_left_app. reflexivity.
Qed.

Lemma r3_ap_csl {V Ty Sym Fk Att Gen Sk Obj : Type} (ks : list Fk)
    (T : sch_term V Ty Sym Fk Att Obj) :
  col_sch_lift (Gen := Gen) (Sk := Sk) (Spec.base_translate.apply_path ks T)
  = Spec.base_translate.apply_path ks (col_sch_lift T).
Proof.
  revert T. induction ks as [|k ks IH]; intro T; [reflexivity|].
  exact (IH (t_fk k T)).
Qed.

Lemma r3_ap_map {V Ty Sym FkA AttA FkB AttB Gen Sk Obj : Type}
    (f : FkA -> FkB) (g : AttA -> AttB) (ks : list FkA)
    (T : term V Ty Sym FkA AttA Gen Sk Obj) :
  sbc_term_map f g (Spec.base_translate.apply_path ks T)
  = Spec.base_translate.apply_path (map f ks) (sbc_term_map f g T).
Proof.
  revert T. induction ks as [|k ks IH]; intro T; [reflexivity|].
  exact (IH (t_fk k T)).
Qed.

Lemma r3_ap_tsub {V Ty Sym Fk Att Gen Sk Obj : Type} (ks : list Fk)
    (sg : V -> term V Ty Sym Fk Att Gen Sk Obj) (T : term V Ty Sym Fk Att Gen Sk Obj) :
  tm_subst sg (Spec.base_translate.apply_path ks T)
  = Spec.base_translate.apply_path ks (tm_subst sg T).
Proof.
  revert T. induction ks as [|k ks IH]; intro T; [reflexivity|].
  exact (IH (t_fk k T)).
Qed.

Lemma r3_F2_in_r {A B : Type} (R : A -> B -> Prop) l1 l2 b :
  Forall2 R l1 l2 -> In b l2 -> exists a, In a l1 /\ R a b.
Proof.
  intros H; induction H as [|x y l1' l2' Hxy _ IH]; intros Hin; [destruct Hin|].
  destruct Hin as [<-|Hin].
  - exists x. split; [left; reflexivity | exact Hxy].
  - destruct (IH Hin) as [a [Ha Hr]]. exists a. split; [right; exact Ha | exact Hr].
Qed.

Lemma r3_maps_in {K X : Type} (l : list (K * X)) k v : maps_to l k v -> In (k, v) l.
Proof.
  intros (l1 & l2 & -> & _). apply in_or_app. right. left. reflexivity.
Qed.

Lemma r3_maps_nil {K X : Type} (k : K) (v : X) : maps_to [] k v -> False.
Proof.
  intros (l1 & l2 & H & _). destruct l1; discriminate.
Qed.


(* ------------------------------------------------------------------ *)
(* Sorts in a collage's theory, empty context.                         *)
(* ------------------------------------------------------------------ *)

Lemma r3_ap_app {V Ty Sym Fk Att Gen Sk Obj : Type} (a b : list Fk)
    (u : term V Ty Sym Fk Att Gen Sk Obj) :
  Spec.base_translate.apply_path (a ++ b) u =
  Spec.base_translate.apply_path b (Spec.base_translate.apply_path a u).
Proof. unfold Spec.base_translate.apply_path. apply fold_left_app. Qed.

Lemma r3_rev_cases {A : Type} (l : list A) : l = [] \/ exists l' a, l = l' ++ [a].
Proof.
  induction l as [|a l' _] using rev_ind; [left; reflexivity|].
  right. exists l', a. reflexivity.
Qed.

Lemma r3_map_path_inv {V Ty Sym FkA AttA FkB AttB Gen Sk Obj : Type}
    (f : FkA -> FkB) (g : AttA -> AttB) (v : V) :
  forall (T : term V Ty Sym FkA AttA Gen Sk Obj) ks,
  sbc_term_map f g T = Spec.base_translate.apply_path ks (t_var v) ->
  exists ks0, T = Spec.base_translate.apply_path ks0 (t_var v) /\ ks = map f ks0.
Proof.
  induction T as [y|fs args|a u IH|k u IH|g0|s0|o ty]; intros ks H;
    destruct (r3_rev_cases ks) as [->|(ks' & k' & ->)];
    try rewrite r3_ap_snoc in H;
    cbn [sbc_term_map Spec.base_translate.apply_path fold_left] in H;
    try discriminate.
  - injection H as ->. exists []. split; reflexivity.
  - injection H as <- H. destruct (IH ks' H) as (ks0 & -> & ->).
    exists (ks0 ++ [k]). rewrite r3_ap_snoc, map_app. split; reflexivity.
Qed.

Lemma r3_tsub_path {V Ty Sym Fk Att Gen Sk Obj : Type} (ks : list Fk)
    (sg : V -> term V Ty Sym Fk Att Gen Sk Obj) (v : V) :
  tm_subst sg (Spec.base_translate.apply_path ks (t_var v))
  = Spec.base_translate.apply_path ks (sg v).
Proof. rewrite r3_ap_tsub. reflexivity. Qed.

Lemma r3_csl_path {V Ty Sym Fk Att Gen Sk Obj : Type} (ks : list Fk) (v : V) :
  col_sch_lift (Gen := Gen) (Sk := Sk)
    (Spec.base_translate.apply_path ks
       (t_var (Ty := Ty) (Sym := Sym) (Att := Att) (Obj := Obj)
              (Gen := Empty_set) (Sk := Empty_set) v))
  = Spec.base_translate.apply_path ks (t_var v).
Proof. rewrite r3_ap_csl. reflexivity. Qed.

Lemma r3_map_path {V Ty Sym FkA AttA FkB AttB Gen Sk Obj : Type}
    (f : FkA -> FkB) (g : AttA -> AttB) (ks : list FkA) (v : V) :
  sbc_term_map f g
    (Spec.base_translate.apply_path ks
       (t_var (Ty := Ty) (Sym := Sym) (Att := AttA) (Obj := Obj)
              (Gen := Gen) (Sk := Sk) v))
  = Spec.base_translate.apply_path (map f ks) (t_var v).
Proof. rewrite r3_ap_map. reflexivity. Qed.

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

  Lemma r3_srt_eqb_true (s s' : Ty + En) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s' = true -> s = s'.
  Proof.
    destruct s as [a|a], s' as [b|b]; cbn; try discriminate.
    - destruct (Ty_eq_dec a b); [intros _; congruence|discriminate].
    - destruct (En_eq_dec a b); [intros _; congruence|discriminate].
  Qed.

  Lemma r3_srt_eqb_refl (s : Ty + En) :
    Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s s = true.
  Proof.
    destruct s as [a|a]; cbn.
    - destruct (Ty_eq_dec a a); [reflexivity|congruence].
    - destruct (En_eq_dec a a); [reflexivity|congruence].
  Qed.

  Lemma r3_heq_refl (h : head Ty Sym Fk Att Gen Sk Obj) : HEq h h = true.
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

  Lemma r3_look_some (h : head Ty Sym Fk Att Gen Sk Obj) e
      (l : list (head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))) :
    In (h, e) l -> exists e', SLk h l = Some e' /\ In (h, e') l.
  Proof.
    induction l as [|[h' e'] l IH]; cbn; [intros []|].
    destruct (HEq h h') eqn:E.
    - intros _. exists e'. split; [reflexivity|].
      left. rewrite (Proofs.dlt_h_ax_ent_core.head_eqb_true _ _ _ _ _ _ _ _ _ E).
      reflexivity.
    - intros [Hh|Hh].
      + injection Hh as <- <-. rewrite r3_heq_refl in E. discriminate.
      + destruct (IH Hh) as (e2 & He2 & Hin). exists e2. split; [exact He2|].
        right. exact Hin.
  Qed.

  Lemma r3_syms_fk_in (Cl : col) k ss r :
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

  Lemma r3_syms_gen_in (Cl : col) g ss r :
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
  Lemma r3_fk_sort_inv (Cl : col) k (u : tm) s :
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
    apply r3_srt_eqb_true in Es. subst s'.
    apply Proofs.dlt_h_ax_ent_core.look_in in E.
    destruct (r3_syms_fk_in Cl k [s0] r E) as (a & b & Hin & Hss & ->).
    injection Hss as ->.
    exists a, b. split; [exact Hin|split; [reflexivity|first [exact Eu|reflexivity]]].
  Qed.

  (* An entity term is a generator or a foreign key term. *)
  Lemma r3_ent_sort_inv (Cl : col) (t : tm) en :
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
    - right. destruct (r3_fk_sort_inv Cl k u _ H) as (a & b & Hin & Hb & Hu).
      injection Hb as ->. exists k, u, a. split; [reflexivity|split; assumption].
    - left. exists g. split; [reflexivity|].
      revert H. unfold Spec.base_decide_sound.sort_of.
      cbn [Spec.base_decide_cong.kb_sort].
      destruct (SLk (h_gen g) _) as [[ss r]|] eqn:E; [|discriminate].
      destruct ss; [|discriminate]. intro H. injection H as ->.
      apply Proofs.dlt_h_ax_ent_core.look_in in E.
      destruct (r3_syms_gen_in Cl g [] (inr en) E) as (e & Hin & He).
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
  Lemma r3_fk_sort (Cl : col) k (u : tm) a b :
    keys_agree (col_fks Cl) ->
    In (k, (a, b)) (col_fks Cl) ->
    SO Cl u = Some (inr a) ->
    SO Cl (t_fk k u) = Some (inr b).
  Proof.
    intros HK Hin Hu.
    assert (Hk : In (h_fk k, ([@inr Ty En a], @inr Ty En b)) (kb_syms_of Cl)).
    { unfold kb_syms_of, kb_fk_entries. rewrite !in_app_iff. right; right; left.
      apply in_map_iff. exists (k, (a, b)). split; [reflexivity|exact Hin]. }
    destruct (r3_look_some _ _ _ Hk) as (e' & He' & Hin').
    destruct e' as [ss r].
    destruct (r3_syms_fk_in Cl k ss r Hin') as (a' & b' & Hin2 & -> & ->).
    pose proof (HK k (a, b) (a', b') Hin Hin2) as Heq. injection Heq as <- <-.
    unfold Spec.base_decide_sound.sort_of in *. cbn [Spec.base_decide_cong.kb_sort].
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl).
    rewrite He'.
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl) in Hu.
    rewrite Hu, r3_srt_eqb_refl. reflexivity.
  Qed.

(* ------------------------------------------------------------------ *)
(* Sorts in a context, closed entity terms, the equations of a         *)
(* presentation's collage.                                             *)
(* ------------------------------------------------------------------ *)


  Local Abbreviation SOc Cl c t := (Spec.base_decide_sound.sort_of V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec (Spec.base_saturate_correct.col_theory Cl) c t).
  Local Abbreviation CL := (Spec.base_decide_cong.ctx_lookup V Ty En V_eq_dec).
  Local Abbreviation PPc X c t u := (Spec.base_decide_sound.provable V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage X)) c t u).

  Lemma r3_fk_sort_inv_c (Cl : col) c k (u : tm) s :
    SOc Cl c (t_fk k u) = Some s ->
    exists a b, In (k, (a, b)) (col_fks Cl) /\ s = inr b /\ SOc Cl c u = Some (inr a).
  Proof.
    unfold Spec.base_decide_sound.sort_of. cbn [Spec.base_decide_cong.kb_sort].
    destruct (SLk (h_fk k) _) as [[ss r]|] eqn:E; [|discriminate].
    destruct ss as [|s0 [|]]; try discriminate.
    match goal with |- match ?X with _ => _ end = _ -> _ =>
      destruct X as [s'|] eqn:Eu end; [|discriminate].
    destruct (Spec.base_decide_cong.srt_eqb Ty_eq_dec En_eq_dec s0 s') eqn:Es;
      [|discriminate].
    intro H. injection H as <-.
    apply r3_srt_eqb_true in Es. subst s'.
    apply Proofs.dlt_h_ax_ent_core.look_in in E.
    destruct (r3_syms_fk_in Cl k [s0] r E) as (a & b & Hin & Hss & ->).
    injection Hss as ->.
    exists a, b. split; [exact Hin|split; [reflexivity|first [exact Eu|reflexivity]]].
  Qed.

  Lemma r3_ent_inv_c (Cl : col) c (t : tm) en :
    SOc Cl c t = Some (inr en) ->
    (exists y, t = t_var y /\ CL y c = Some (inr en)) \/
    (exists g, t = t_gen g) \/
    (exists k u a, t = t_fk k u /\ In (k, (a, en)) (col_fks Cl) /\
       SOc Cl c u = Some (inr a)).
  Proof.
    intro H.
    destruct t as [y|f args|a u|k u|g|s|o ty].
    - left. exists y. split; [reflexivity|exact H].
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
    - right; right. destruct (r3_fk_sort_inv_c Cl c k u _ H) as (a & b & Hin & Hb & Hu).
      injection Hb as ->. exists k, u, a. split; [reflexivity|split; assumption].
    - right; left. exists g. reflexivity.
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

  Lemma r3_fk_sort_c (Cl : col) c k (u : tm) a b :
    keys_agree (col_fks Cl) ->
    In (k, (a, b)) (col_fks Cl) ->
    SOc Cl c u = Some (inr a) ->
    SOc Cl c (t_fk k u) = Some (inr b).
  Proof.
    intros HK Hin Hu.
    assert (Hk : In (h_fk k, ([@inr Ty En a], @inr Ty En b)) (kb_syms_of Cl)).
    { unfold kb_syms_of, kb_fk_entries. rewrite !in_app_iff. right; right; left.
      apply in_map_iff. exists (k, (a, b)). split; [reflexivity|exact Hin]. }
    destruct (r3_look_some _ _ _ Hk) as (e' & He' & Hin').
    destruct e' as [ss r].
    destruct (r3_syms_fk_in Cl k ss r Hin') as (a' & b' & Hin2 & -> & ->).
    pose proof (HK k (a, b) (a', b') Hin Hin2) as Heq. injection Heq as <- <-.
    unfold Spec.base_decide_sound.sort_of in *. cbn [Spec.base_decide_cong.kb_sort].
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl).
    rewrite He'.
    change (Spec.base_decide_free.kb_syms (Spec.base_saturate_correct.col_theory Cl))
      with (kb_syms_of Cl) in Hu.
    rewrite Hu, r3_srt_eqb_refl. reflexivity.
  Qed.

  (* A closed entity term has no variable to substitute. *)
  Lemma r3_closed (Cl : col) (sg : V -> tm) (t : tm) :
    forall en, SOc Cl [] t = Some (inr en) -> tm_subst sg t = t.
  Proof.
    induction t as [y|f args|a u IH|k u IH|g|s|o ty]; intros en H;
      destruct (r3_ent_inv_c Cl [] _ en H)
        as [(y' & Ey & Hy)|[(g' & Eg)|(k' & u' & a' & Ek & Hin & Hu)]];
      try discriminate;
      try (cbn in Hy; discriminate);
      try reflexivity;
      (injection Ek as <- <-; cbn [tm_subst]; rewrite (IH a' Hu); reflexivity).
  Qed.

  Lemma r3_ts_not_inr (Cl : col) (c0 : list (V * Ty))
      (l0 : ts_term V Ty Sym Obj) en :
    SOc Cl (ts_ctx_to_col c0) (col_ts_lift l0) = Some (inr en) -> False.
  Proof.
    intro H.
    destruct (r3_ent_inv_c Cl _ _ en H)
      as [(y & Ey & Hy)|[(g & Eg)|(k & u & a & Ek & _)]].
    - clear H. unfold ts_ctx_to_col in Hy.
      induction c0 as [|[z ty] c0 IH]; cbn [map Spec.base_decide_cong.ctx_lookup fst snd] in Hy;
        [discriminate|].
      destruct (V_eq_dec y z); [discriminate|exact (IH Hy)].
    - destruct l0; cbn [col_ts_lift] in Eg;
        try match goal with a : Empty_set |- _ => destruct a end; discriminate.
    - destruct l0; cbn [col_ts_lift] in Ek;
        try match goal with a : Empty_set |- _ => destruct a end; discriminate.
  Qed.

  (* The equations of a presentation's collage. *)
  Lemma r3_eqs_cases (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) c l r :
    In (c, l, r) (kb_eqs (Spec.base_saturate_correct.col_theory (inst_collage X))) ->
    (exists se, In se (sch_eqs (inst_sch X)) /\
       c = [(sch_eq_var se, inr (sch_eq_en se))] /\
       l = col_sch_lift (sch_eq_lhs se) /\ r = col_sch_lift (sch_eq_rhs se)) \/
    (exists te, c = ts_ctx_to_col (ts_eq_ctx te) /\
       l = col_ts_lift (ts_eq_lhs te) /\ r = col_ts_lift (ts_eq_rhs te)) \/
    (exists ie, In ie (inst_eqs X) /\ c = [] /\ l = ieq_lhs ie /\ r = ieq_rhs ie).
  Proof.
    intro Hin.
    change (In (c, l, r) (map col_eq_to_kb
      ((map sch_eq_to_col (sch_eqs (inst_sch X))
        ++ map ts_eq_to_col (ts_eqs (sch_ts (inst_sch X))))
       ++ map inst_eq_to_col (inst_eqs X)))) in Hin.
    apply in_map_iff in Hin as [q [Hq Hin]].
    apply in_app_iff in Hin as [Hin|Hin]; [apply in_app_iff in Hin as [Hin|Hin]|].
    - apply in_map_iff in Hin as [se [<- Hse]].
      unfold col_eq_to_kb, sch_eq_to_col in Hq. cbn in Hq. injection Hq as <- <- <-.
      left. exists se. repeat split; [exact Hse].
    - apply in_map_iff in Hin as [te [<- _]].
      unfold col_eq_to_kb, ts_eq_to_col in Hq. cbn in Hq. injection Hq as <- <- <-.
      right; left. exists te. repeat split.
    - apply in_map_iff in Hin as [ie [<- Hie]].
      unfold col_eq_to_kb, inst_eq_to_col in Hq. cbn in Hq. injection Hq as <- <- <-.
      right; right. exists ie. repeat split; [exact Hie].
  Qed.

  Lemma r3_eq_sch_in (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) se :
    In se (sch_eqs (inst_sch X)) ->
    In ([(sch_eq_var se, inr (sch_eq_en se))], col_sch_lift (sch_eq_lhs se),
        col_sch_lift (sch_eq_rhs se))
      (kb_eqs (Spec.base_saturate_correct.col_theory (inst_collage X))).
  Proof.
    intro H.
    change (In ([(sch_eq_var se, inr (sch_eq_en se))], col_sch_lift (sch_eq_lhs se),
        col_sch_lift (sch_eq_rhs se)) (map col_eq_to_kb
      ((map sch_eq_to_col (sch_eqs (inst_sch X))
        ++ map ts_eq_to_col (ts_eqs (sch_ts (inst_sch X))))
       ++ map inst_eq_to_col (inst_eqs X)))).
    apply in_map_iff. exists (sch_eq_to_col se). split; [reflexivity|].
    apply in_app_iff. left. apply in_app_iff. left. apply in_map. exact H.
  Qed.

  Lemma r3_decl1 (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (v : V) en :
    In en (sch_ens (inst_sch X)) ->
    Spec.base_decide_sound.ctx_declared
      (Spec.base_saturate_correct.col_theory (inst_collage X)) [(v, inr en)].
  Proof.
    intros H y s [Hy|[]]. injection Hy as <- <-.
    change (In (@inr Ty En en) (kb_tys_of (inst_collage X))).
    unfold kb_tys_of. apply in_app_iff. right. apply in_map. exact H.
  Qed.

  Lemma r3_refl (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (t : tm) s :
    SOc (inst_collage X) [] t = Some s -> PPc X [] t t.
  Proof.
    intro H. apply Spec.base_decide_sound.pv_refl with (s := s); [|exact H].
    intros y s' [].
  Qed.

  (* Substituting into a one-variable equation. *)
  Lemma r3_subst1 (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (v : V) en
      (l r : tm) (sg : V -> tm) :
    PPc X [(v, inr en)] l r ->
    SOc (inst_collage X) [] (sg v) = Some (inr en) ->
    PPc X [] (tm_subst sg l) (tm_subst sg r).
  Proof.
    intros H Hs. apply Spec.base_decide_sound.pv_subst with (theta := [(v, inr en)]);
      [exact H| intros y s' []|].
    intros y s' Hy. unfold Spec.base_decide_sound.sort_of in Hy.
    cbn [Spec.base_decide_cong.kb_sort Spec.base_decide_cong.ctx_lookup] in Hy.
    destruct (V_eq_dec y v) as [->|]; [|discriminate].
    injection Hy as <-. exact Hs.
  Qed.


  Lemma r3_fk_same (Cl : col) c c' k (u u' : tm) :
    SOc Cl c u = SOc Cl c' u' -> SOc Cl c (t_fk k u) = SOc Cl c' (t_fk k u').
  Proof.
    intro H. unfold Spec.base_decide_sound.sort_of in *.
    cbn [Spec.base_decide_cong.kb_sort]. rewrite H. reflexivity.
  Qed.

  Lemma r3_ap_same (Cl : col) c c' ks (u u' : tm) :
    SOc Cl c u = SOc Cl c' u' ->
    SOc Cl c (Spec.base_translate.apply_path ks u)
    = SOc Cl c' (Spec.base_translate.apply_path ks u').
  Proof.
    revert u u'. induction ks as [|k ks IH]; intros u u' H; [exact H|].
    exact (IH _ _ (r3_fk_same Cl c c' k u u' H)).
  Qed.

  (* An entity term of a schema, in one entity variable, is a path. *)
  Lemma r3_sch_path (Cl : col) (v : V) en
      (l : sch_term V Ty Sym Fk Att Obj) b :
    SOc Cl [(v, inr en)] (col_sch_lift l) = Some (inr b) ->
    exists ks, l = Spec.base_translate.apply_path ks (t_var v).
  Proof.
    revert b. induction l as [y|f args|a u IH|k u IH|g|s|o ty]; intros b H;
      try (match goal with g : Empty_set |- _ => destruct g end);
      destruct (r3_ent_inv_c Cl _ _ b H)
        as [(y' & Ey & Hy)|[(g' & Eg)|(k' & u' & a' & Ek & Hin & Hu)]];
      cbn [col_sch_lift] in *; try discriminate.
    - injection Ey as <-. cbn [Spec.base_decide_cong.ctx_lookup] in Hy.
      destruct (V_eq_dec y v) as [->|]; [|discriminate].
      exists []. reflexivity.
    - injection Ek as <- <-. destruct (IH a' Hu) as (ks & ->).
      exists (ks ++ [k]). rewrite r3_ap_snoc. reflexivity.
  Qed.

  Lemma r3_sym_inl (Cl : col) f args s :
    SOc Cl [] (t_sym f args) = Some s -> exists ty, s = inl ty.
  Proof.
    destruct s as [ty|en]; intro H; [exists ty; reflexivity|].
    destruct (r3_ent_sort_inv Cl _ en H)
      as [(g & Eg & _)|(k & u & a & Ek & _)]; discriminate.
  Qed.

  Lemma r3_att_inl (Cl : col) a u s :
    SOc Cl [] (t_att a u) = Some s -> exists ty, s = inl ty.
  Proof.
    destruct s as [ty|en]; intro H; [exists ty; reflexivity|].
    destruct (r3_ent_sort_inv Cl _ en H)
      as [(g & Eg & _)|(k & u' & a' & Ek & _)]; discriminate.
  Qed.

  Lemma r3_var1 (Cl : col) (v : V) en :
    SOc Cl [(v, inr en)] (t_var v) = Some (inr en).
  Proof.
    unfold Spec.base_decide_sound.sort_of.
    cbn [Spec.base_decide_cong.kb_sort Spec.base_decide_cong.ctx_lookup].
    destruct (V_eq_dec v v); [reflexivity|congruence].
  Qed.

  Lemma r3_morph1 (Cl : col) (v : V) en (sg : V -> tm) :
    Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Cl) [] [(v, inr en)] sg ->
    SOc Cl [] (sg v) = Some (inr en).
  Proof. intro H. exact (H v (inr en) (r3_var1 Cl v en)). Qed.

  Lemma r3_morph0 (Cl : col) (sg : V -> tm) :
    Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Cl) [] [] sg.
  Proof.
    intros y s H. unfold Spec.base_decide_sound.sort_of in H.
    cbn [Spec.base_decide_cong.kb_sort Spec.base_decide_cong.ctx_lookup] in H.
    discriminate.
  Qed.

  Lemma r3_symm (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) c (u v : tm) :
    PPc X c u v -> PPc X c v u.
  Proof. intro H. apply Spec.base_decide_sound.pv_symm. exact H. Qed.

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

  Lemma r3_wsorted (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (u v : tm) s :
    PP X u v -> SO X u = Some s -> SO X v = Some s.
  Proof.
    intros H Hu.
    destruct (Proofs.base_decide_sound.provable_well_sorted_proof V Ty En Sym
      Fk Att Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ [] u v H)
      as (_ & s' & H1 & H2).
    rewrite Hu in H1. injection H1 as <-. exact H2.
  Qed.

  Lemma r3_trans (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (u v w : tm) :
    PP X u v -> PP X v w -> PP X u w.
  Proof.
    intros H1 H2. eapply Spec.base_decide_sound.pv_trans; eassumption.
  Qed.

  Lemma r3_fk_cong (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj) k (u v : tm) s :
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

  Lemma r3_path_inner (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
      (ks : list Fk) (w : tm) s :
    SO X (Spec.base_translate.apply_path ks w) = Some s ->
    exists s', SO X w = Some s'.
  Proof.
    revert w s. induction ks as [|k ks IH]; intros w s H.
    - exists s. exact H.
    - destruct (IH (t_fk k w) s H) as (s1 & Hs1).
      destruct (r3_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
        Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec _ k w s1 Hs1)
        as (a & _ & _ & _ & Hw).
      exists (inr a). exact Hw.
  Qed.

  Lemma r3_path_cong (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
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
      destruct (r3_path_inner X ks (t_fk k u) s Hs) as (s1 & Hs1).
      exact (r3_fk_cong X k u v s1 H Hs1).
  Qed.

  (* Provable with accepted literals, from an entity term: provable. *)
  Lemma r3_lit_to_pres (X : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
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

Lemma r3_all_in {A B E : Type} (f : A -> (B + E)%type) (l : list A) bs :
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

Lemma r3_all_out {A B E : Type} (f : A -> (B + E)%type) (l : list A) bs :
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

Lemma r3_dedup_in {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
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

Lemma r3_dedup_sub {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) p :
  In p (dedup_keys K_eq_dec l) -> In p l.
Proof.
  unfold dedup_keys.
  induction l as [|p1 l IH]; cbn [dedup_by]; intros H; [destruct H|].
  destruct H as [<-|H]; [left; reflexivity|].
  right. apply filter_In in H. apply IH. exact (proj1 H).
Qed.

Lemma r3_lookup_has {K X : Type} (K_eq_dec : forall x y : K, {x = y} + {x <> y})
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

  Lemma r3_C_fks (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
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
    - destruct (r3_all_out _ _ _ EL _ Hin) as (e & _ & He).
      unfold sbc_link_entry in He.
      destruct (map_en_img En1_eq_dec M e) as [e2|] eqn:Em; [|discriminate].
      injection He as <- <- <-.
      split; [reflexivity|]. exists e2. split; [reflexivity|exact Em].
  Qed.

  Lemma r3_C_link (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) e e2 :
    sbc_schema En1_eq_dec M = inl C ->
    In e (sch_ens (map_src M)) -> map_en_img En1_eq_dec M e = Some e2 ->
    In (sbcf_link e, (inl e, inr e2)) (sch_fks C).
  Proof.
    unfold sbc_schema. intros HC He Hm.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_fks]. rewrite !in_app_iff. right; right.
    destruct (r3_all_in _ _ _ EL e He) as (b & Hb & Hin).
    unfold sbc_link_entry in Hb. rewrite Hm in Hb. injection Hb as <-. exact Hin.
  Qed.

  Lemma r3_C_ens (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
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
  Lemma r3_rules_in (x : V) (ens : list En1)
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

  Lemma r3_rule (x : V) (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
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
    destruct (r3_dedup_in Fk1_eq_dec _ _ _ Hin) as (v' & Hd).
    pose proof (HK k _ _ Hin (r3_dedup_sub Fk1_eq_dec _ _ Hd)) as Hv.
    subst v'.
    unfold sbc_eds in Heds.
    destruct (sbc_all (sbc_fk_ed Fk1_eq_dec x M)
                (dedup_keys Fk1_eq_dec (sch_fks (map_src M))))
      as [l1|err] eqn:E1; [|discriminate].
    destruct (sbc_all (sbc_att_ed V_eq_dec Att1_eq_dec x M)
                (dedup_keys Att1_eq_dec (sch_atts (map_src M))))
      as [l2|err] eqn:E2; [|discriminate].
    injection Heds as <-.
    destruct (r3_all_in _ _ _ E1 _ Hd) as (ed0 & Hed0 & Hin0).
    unfold sbc_fk_ed in Hed0. cbn [fst snd] in Hed0.
    destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Hfk;
      [|discriminate].
    injection Hed0 as <-.
    exists st, path. split; [reflexivity|].
    apply (r3_rules_in x _ _ (sbc_ed x e0
      (t_fk (sbcf_link e1) (t_fk (sbcf_src k) (t_var x)))
      (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path)
         (t_fk (sbcf_link e0) (t_var x))))).
    - apply in_or_app. left. exact Hin0.
    - exact He0.
    - reflexivity.
    - left. reflexivity.
  Qed.

  Lemma r3_subst_path (x : V) (ks : list FkQ)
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

  Lemma r3_subst_var (x : V) (w : term V Ty Sym FkQ AttQ G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
         (t_var (Fk := FkQ) (Att := AttQ) (Sym := Sym) (Ty := Ty)
                (Gen := Empty_set) (Sk := Empty_set) (Obj := Obj) x)) = w.
  Proof.
    cbn. destruct (V_eq_dec x x); [reflexivity|congruence].
  Qed.

  Lemma r3_th_fk (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (t : transform V Ty EnQ Sym FkQ AttQ Gen Sk G S Obj)
      (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) q k :
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q ->
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t (t_fk k p)
      = Some (t_fk (sbcf_dst k) q).
  Proof.
    unfold sbc2_theta, sbc_lift_dst. intro H.
    cbn [sbc_term_map sbc2_gsub]. rewrite H. reflexivity.
  Qed.

  Lemma r3_th_path (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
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
    apply IH. apply r3_th_fk. exact H.
  Qed.

  Lemma r3_C_eqs (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) se :
    sbc_schema En1_eq_dec M = inl C ->
    In se (sch_eqs C) ->
    (exists q, In q (sch_eqs (map_src M)) /\
       se = Build_sch_eq (sch_eq_var q) (@inl En1 En2 (sch_eq_en q))
              (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (sch_eq_lhs q))
              (sbc_lift_src (Fk2 := Fk2) (Att2 := Att2) (sch_eq_rhs q))) \/
    (exists q, In q (sch_eqs (map_dst M)) /\
       se = Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
              (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_lhs q))
              (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_rhs q))).
  Proof.
    unfold sbc_schema. intro HC.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_eqs]. rewrite in_app_iff, !in_map_iff.
    intros [(q & Hq & Hin)|(q & Hq & Hin)].
    - left. exists q. split; [exact Hin|symmetry; exact Hq].
    - right. exists q. split; [exact Hin|symmetry; exact Hq].
  Qed.

  Lemma r3_C_eq_dst (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) q :
    sbc_schema En1_eq_dec M = inl C -> In q (sch_eqs (map_dst M)) ->
    In (Build_sch_eq (sch_eq_var q) (@inr En1 En2 (sch_eq_en q))
          (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_lhs q))
          (sbc_lift_dst (En1 := En1) (Fk1 := Fk1) (Att1 := Att1) (sch_eq_rhs q)))
       (sch_eqs C).
  Proof.
    unfold sbc_schema. intros HC Hq.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_eqs]. apply in_app_iff. right.
    apply in_map_iff. exists q. split; [reflexivity|exact Hq].
  Qed.

  Lemma r3_C_ens_inr (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) e :
    sbc_schema En1_eq_dec M = inl C -> In e (sch_ens (map_dst M)) ->
    In (@inr En1 En2 e) (sch_ens C).
  Proof.
    unfold sbc_schema. intros HC He.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_ens]. apply in_app_iff. right.
    apply in_map. exact He.
  Qed.

  Lemma r3_C_dst (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) k a b :
    sbc_schema En1_eq_dec M = inl C -> In (k, (a, b)) (sch_fks (map_dst M)) ->
    In (@sbcf_dst En1 Fk1 Fk2 k, (@inr En1 En2 a, @inr En1 En2 b)) (sch_fks C).
  Proof.
    unfold sbc_schema. intros HC Hk.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_fks]. rewrite !in_app_iff. right; left.
    apply in_map_iff. exists (k, (a, b)). split; [reflexivity|exact Hk].
  Qed.

  Lemma r3_C_src (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (C : schema V Ty EnQ Sym FkQ AttQ Obj) k a b :
    sbc_schema En1_eq_dec M = inl C -> In (k, (a, b)) (sch_fks (map_src M)) ->
    In (@sbcf_src En1 Fk1 Fk2 k, (@inl En1 En2 a, @inl En1 En2 b)) (sch_fks C).
  Proof.
    unfold sbc_schema. intros HC Hk.
    destruct (sbc_all (sbc_link_entry En1_eq_dec M) (sch_ens (map_src M)))
      as [links|err] eqn:EL; [|discriminate].
    injection HC as <-. cbn [sch_fks]. rewrite !in_app_iff. left.
    apply in_map_iff. exists (k, (a, b)). split; [reflexivity|exact Hk].
  Qed.

  Lemma r3_th_fk_inv (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
      (t : transform V Ty EnQ Sym FkQ AttQ Gen Sk G S Obj)
      (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) q k :
    sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t (t_fk k p) = Some q ->
    exists q0, sbc2_theta (En2 := En2) Gen_eq_dec Sk_eq_dec I t p = Some q0 /\
      q = t_fk (sbcf_dst k) q0.
  Proof.
    unfold sbc2_theta, sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
    destruct (sbc2_gsub _ _ (sbc_term_map _ _ p)) as [q0|]; cbn [option_map];
      intro H; [|discriminate].
    injection H as <-. exists q0. split; reflexivity.
  Qed.

  Lemma r3_ths_fk (t : transform V Ty EnQ Sym FkQ AttQ Gen Sk G S Obj)
      (p : term V Ty Sym Fk1 Att1 Gen Sk Obj) q k :
    sbc2_theta_src (En2 := En2) (Fk2 := Fk2) (Att2 := Att2) Gen_eq_dec Sk_eq_dec t p = Some q ->
    sbc2_theta_src (En2 := En2) (Fk2 := Fk2) (Att2 := Att2) Gen_eq_dec Sk_eq_dec t (t_fk k p)
      = Some (t_fk (sbcf_src k) q).
  Proof.
    unfold sbc2_theta_src, sbc_lift_src. intro H.
    cbn [sbc_term_map sbc2_gsub]. rewrite H. reflexivity.
  Qed.

End Chase.

(* ------------------------------------------------------------------ *)
(* R2 for one stage, from the facts the stage gives.                   *)
(* ------------------------------------------------------------------ *)

Section Assoc.
  Context {K X : Type} (Kd : forall x y : K, {x = y} + {x <> y}).

  Lemma r3_assoc_app (k : K) (l1 l2 : list (K * X)) :
    assoc_lookup Kd k (l1 ++ l2) =
    match assoc_lookup Kd k l1 with Some v => Some v | None => assoc_lookup Kd k l2 end.
  Proof.
    induction l1 as [|[k' v] l1 IH]; cbn; [reflexivity|].
    destruct (Kd k k'); [reflexivity|exact IH].
  Qed.

  Lemma r3_assoc_in (k : K) (l : list (K * X)) v :
    assoc_lookup Kd k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [discriminate|].
    destruct (Kd k k') as [->|n]; intro H.
    - injection H as ->. left. reflexivity.
    - right. exact (IH H).
  Qed.

  Lemma r3_assoc_none (k : K) (l : list (K * X)) :
    (forall v, ~ In (k, v) l) -> assoc_lookup Kd k l = None.
  Proof.
    intro H. destruct (assoc_lookup Kd k l) as [v|] eqn:E; [|reflexivity].
    exfalso. exact (H v (r3_assoc_in k l v E)).
  Qed.

  Lemma r3_sbc_lookup_in (k : K) (l : list (K * X)) v :
    sbc_lookup Kd k l = Some v -> In (k, v) l.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [discriminate|].
    destruct (Kd k k') as [->|n]; intro H.
    - injection H as ->. left. reflexivity.
    - right. exact (IH H).
  Qed.

  Lemma r3_in_sbc_lookup (k : K) (l : list (K * X)) v :
    In (k, v) l -> exists v', sbc_lookup Kd k l = Some v'.
  Proof.
    induction l as [|[k' v'] l IH]; cbn; [intros []|].
    intros [H|H].
    - injection H as -> ->. destruct (Kd k k) as [_|n]; [eexists; reflexivity|].
      exfalso; apply n; reflexivity.
    - destruct (Kd k k') as [_|n]; [eexists; reflexivity|exact (IH H)].
  Qed.

  Lemma r3_assoc_map_none {K2 X2 : Type} (f : K2 -> K) (G : X2 -> X) (k : K)
      (l : list (K2 * X2)) :
    (forall a, f a <> k) ->
    assoc_lookup Kd k (map (fun p => (f (fst p), G (snd p))) l) = None.
  Proof.
    intro H. induction l as [|[a v] l IH]; cbn; [reflexivity|].
    destruct (Kd k (f a)) as [E|n]; [exfalso; exact (H a (eq_sym E))|exact IH].
  Qed.

  Lemma r3_assoc_map_some {K2 X2 : Type} (K2d : forall x y : K2, {x = y} + {x <> y})
      (f : K2 -> K) (G : X2 -> X) (finj : forall a b, f a = f b -> a = b) (k : K2)
      (l : list (K2 * X2)) :
    assoc_lookup Kd (f k) (map (fun p => (f (fst p), G (snd p))) l)
    = option_map G (assoc_lookup K2d k l).
  Proof.
    induction l as [|[a v] l IH]; cbn; [reflexivity|].
    destruct (Kd (f k) (f a)) as [E|n]; destruct (K2d k a) as [E2|n2]; cbn.
    - reflexivity.
    - exfalso. exact (n2 (finj _ _ E)).
    - exfalso. apply n. rewrite E2. reflexivity.
    - exact IH.
  Qed.
End Assoc.

(* gens of P back to gens of I *)
Lemma r3_gen_back_unused {Gen E1 E2 : Type} (Gd : forall x y : Gen, {x = y} + {x <> y})
    (f : E1 -> option E2) (L1 : list (Gen * E1)) (L2 : list (Gen * E2)) :
  Forall2 (fun p p' => fst p' = fst p /\ f (snd p) = Some (snd p')) L1 L2 ->
  forall g e', assoc_lookup Gd g L2 = Some e' ->
  exists e, sbc_lookup Gd g L1 = Some e /\ f e = Some e'.
Proof.
  intro HF.
  induction HF as [|[g1 e1] [g2 e2] L1' L2' [Hf Hm] _ IH]; intros g e' H;
    cbn in H; [discriminate|].
  cbn in Hf, Hm. subst g2. cbn.
  destruct (Gd g g1) as [->|n].
  - injection H as <-. exists e1. split; [reflexivity | exact Hm].
  - exact (IH g e' H).
Qed.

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

  Local Abbreviation QFKI := (r3_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation QENT := (r3_ent_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation QFKS := (r3_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation PFKS := (r3_fk_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation QLIT := (r3_lit_to_pres java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QWS := (r3_wsorted V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QTR := (r3_trans V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QFC := (r3_fk_cong V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QPC := (r3_path_cong V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q).
  Local Abbreviation QPI := (r3_path_inner V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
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

  Lemma r3_Qfk p : In p (col_fks (inst_collage Q)) -> In p (sch_fks C).
  Proof. intro H. rewrite <- HQC. exact H. Qed.

  Lemma r3_QfkC p : In p (sch_fks C) -> In p (col_fks (inst_collage Q)).
  Proof. intro H. rewrite <- HQC in H. exact H. Qed.

  Lemma r3_QK : keys_agree (col_fks (inst_collage Q)).
  Proof. exact HKQ. Qed.

  Lemma r3_Qgen g en : In (g, en) (col_gens (inst_collage Q)) -> In (g, en) (inst_gens Q).
  Proof. intro H. exact H. Qed.

  Lemma r3_Pfk p : In p (sch_fks (map_dst M)) -> In p (col_fks (inst_collage P)).
  Proof. intro H. change (In p (sch_fks (inst_sch P))). rewrite HPT. exact H. Qed.

  Lemma r3_PK : keys_agree (col_fks (inst_collage P)).
  Proof. change (keys_agree (sch_fks (inst_sch P))). rewrite HPT. exact HKT. Qed.

  Lemma r3_link_sort e1 e2 (u : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    In e1 (sch_ens (map_src M)) -> map_en_img En1_eq_dec M e1 = Some e2 ->
    QS u = Some (inr (inl e1)) ->
    QS (t_fk (sbcf_link e1) u) = Some (inr (inr e2)).
  Proof.
    intros He Hm Hu.
    exact (QFKS _ u _ _ r3_QK (r3_QfkC _ (r3_C_link En1_eq_dec M C e1 e2 HC He Hm)) Hu).
  Qed.

  (* Along a path of T's foreign keys read in J, the read back sorts. *)
  Lemma r3_reflect_path (path : list Fk2) :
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
      pose proof (r3_C_fks En1_eq_dec M C _ _ _ HC (r3_Qfk _ Hin)) as Hc.
      cbv beta iota in Hc.
      destruct Hc as (a2 & b2 & Ha2 & Hb2 & Hk).
      injection Ha2 as <-. subst b' s1.
      change (exists b, s = inr (inr b) /\
        PS (Spec.base_translate.apply_path path (t_fk k p)) = Some (inr b)).
      apply (IH (t_fk (sbcf_dst k) w) (t_fk k p) b2 s Hs1); [|exact Hs].
      exact (PFKS k p a b2 r3_PK (r3_Pfk _ Hk) Hp).
  Qed.

  Lemma r3_subst_fk1 k (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
         (t_fk (Gen := Empty_set) (Sk := Empty_set) k (t_var x))) = t_fk k w.
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma r3_subst_fk2 k1 k2
      (w : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
    Spec.base_translate.term_subst1 V_eq_dec x w
      (Spec.base_translate.sch_term_lift
         (t_fk (Gen := Empty_set) (Sk := Empty_set) k1 (t_fk k2 (t_var x))))
      = t_fk k1 (t_fk k2 w).
  Proof. cbn. destruct (V_eq_dec x x); [reflexivity|congruence]. Qed.

  Lemma r3_claim (q : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) :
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
        pose proof (r3_C_fks En1_eq_dec M C _ _ _ HC (r3_Qfk _ Hin)) as Hc.
        destruct k as [k1|k2|e1']; cbv beta iota in Hc.
        * destruct Hc as (a1 & b1 & _ & -> & _). discriminate Hb.
        * destruct Hc as (a2 & b2 & -> & -> & Hk).
          injection Hb as <-.
          destruct (IHA a2 Hu) as (p & q' & Hbe & HPp & Hth & Hpp).
          exists (t_fk k2 p), (t_fk (sbcf_dst k2) q').
          split; [cbn [sbc2_back]; rewrite Hbe; reflexivity|].
          split; [exact (PFKS k2 p a2 e r3_PK (r3_Pfk _ Hk) HPp)|].
          split; [exact (r3_th_fk Gen_eq_dec Sk_eq_dec I t p q' k2 Hth)|].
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
        pose proof (r3_C_fks En1_eq_dec M C _ _ _ HC (r3_Qfk _ Hin)) as Hc.
        destruct k as [k1|k2|e1']; cbv beta iota in Hc.
        * destruct Hc as (a1 & b1 & -> & -> & Hk).
          injection Hb as <-.
          destruct (IHB a1 Hu) as (e2a & p & q' & Hma & Hbe & HPp & Hth & Hpp).
          destruct (HSend _ _ _ Hk) as (Hb1S & Ha1S).
          destruct (r3_rule V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0
                      k1 a1 e1 Heds HKS Hk Ha1S)
            as (st & path & Hfk & r0 & Hr0 & Hen & Hlr).
          destruct (r3_lookup_has En1_eq_dec (map_ens M) e1 (Hmapen e1 Hb1S))
            as (e2b & Hmb).
          change (map_en_img En1_eq_dec M e1 = Some e2b) in Hmb.
          assert (Hl : LQ (t_fk (sbcf_link e1) (t_fk (sbcf_src k1) u))
                          (Spec.base_translate.apply_path
                             (map (@sbcf_dst En1 Fk1 Fk2) path)
                             (t_fk (sbcf_link a1) u))).
          { pose proof (Hrules r0 a1 _ _ u Hr0 Hen Hlr Hu) as H.
            rewrite (r3_subst_path V_eq_dec x (map (@sbcf_dst En1 Fk1 Fk2) path)
                       (t_fk (sbcf_link a1) (t_var x)) u) in H.
            rewrite r3_subst_fk1, r3_subst_fk2 in H. exact H. }
          assert (Hsw : QS (t_fk (sbcf_link e1) (t_fk (sbcf_src k1) u))
                        = Some (inr (inr e2b)))
            by exact (r3_link_sort e1 e2b _ Hb1S Hmb Hs).
          pose proof (QLIT _ _ (inr e2b) Hsw Hl) as Hpp1.
          pose proof (QWS _ _ _ Hpp1 Hsw) as Hsr.
          pose proof (QPC (map (@sbcf_dst En1 Fk1 Fk2) path) _ _ _ Hpp Hsr) as Hpp2.
          pose proof (r3_link_sort a1 e2a u Ha1S Hma Hu) as Hsl.
          destruct (r3_reflect_path path _ p e2a _ Hsl HPp Hsr) as (b & Hbb & HPb).
          injection Hbb as <-.
          exists e2b, (Spec.base_translate.apply_path path p),
            (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) q').
          split; [exact Hmb|].
          split; [cbn [sbc2_back]; rewrite Hbe, Hfk; reflexivity|].
          split; [exact HPb|].
          split; [exact (r3_th_path Gen_eq_dec Sk_eq_dec I t path p q' Hth)|].
          exact (QTR _ _ _ Hpp1 Hpp2).
        * destruct Hc as (a2 & b2 & _ & -> & _). discriminate Hb.
        * destruct Hc as (_ & e2' & -> & _). discriminate Hb.
    - (* a generator *)
      split.
      + intros e Hs.
        destruct (QENT _ _ Hs) as [(g0 & Hg & Hin)|(k0 & u0 & a0 & Hk & _)];
          [|discriminate].
        injection Hg as <-.
        destruct (Hgens g (inr e) (r3_Qgen _ _ Hin))
          as (p & e2 & Hig & Hen & HPp & p' & Hth & Hl).
        cbn [sbc2_en_back] in Hen. injection Hen as <-.
        exists p, p'.
        split; [exact Hig|]. split; [exact HPp|]. split; [exact Hth|].
        exact (QLIT _ _ (inr e) Hs Hl).
      + intros e1 Hs.
        destruct (QENT _ _ Hs) as [(g0 & Hg & Hin)|(k0 & u0 & a0 & Hk & _)];
          [|discriminate].
        injection Hg as <-.
        pose proof (r3_Qgen _ _ Hin) as Hin'.
        destruct (Hgens g (inl e1) Hin')
          as (p & e2 & Hig & Hen & HPp & p' & Hth & Hl).
        cbn [sbc2_en_back] in Hen.
        assert (He1 : In e1 (sch_ens (map_src M))).
        { apply (r3_C_ens En1_eq_dec M C e1 HC). rewrite <- HQC.
          exact (HQgens _ _ Hin'). }
        pose proof (r3_link_sort e1 e2 _ He1 Hen Hs) as Hsl.
        exists e2, p, p'.
        split; [exact Hen|]. split; [exact Hig|]. split; [exact HPp|].
        split; [exact Hth|].
        exact (QLIT _ _ (inr e2) Hsl Hl).
  Qed.

  (* ---- second part: the inputs read off I, M and the shape ---- *)
  Local Abbreviation QSc c q := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
    (Spec.base_saturate_correct.col_theory (inst_collage Q)) c q).
  Local Abbreviation PSc c p := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage P)) c p).
  Local Abbreviation ISc c u := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage I)) c u).
  Local Abbreviation PP u v := (Spec.base_saturate_correct.pres_provable
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En2_eq_dec P u v).
  Local Abbreviation PPc c u v := (Spec.base_decide_sound.provable V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En2_eq_dec
    (Spec.base_saturate_correct.col_theory (inst_collage P)) c u v).
  Local Abbreviation QPPc c u v := (Spec.base_decide_sound.provable V_eq_dec
    Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
    (Spec.base_saturate_correct.col_theory (inst_collage Q)) c u v).
  Local Abbreviation tr := (Spec.base_translate.map_trans_term (Gen := Gen) (Sk := Sk) V_eq_dec
    Fk1_eq_dec Att1_eq_dec M).
  Local Abbreviation ths := (sbc2_theta_src (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
    Gen_eq_dec Sk_eq_dec t).
  Local Abbreviation LP u v := (sbc2_litp java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P u v).

  Local Abbreviation PLIT := (r3_lit_to_pres java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P).
  Local Abbreviation PWS := (r3_wsorted V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P).
  Local Abbreviation PTR := (r3_trans V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P).
  Local Abbreviation PFC := (r3_fk_cong V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P).
  Local Abbreviation PPC := (r3_path_cong V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P).
  Local Abbreviation PFKI := (r3_fk_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation PENT := (r3_ent_sort_inv V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation QFKIc := (r3_fk_sort_inv_c V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation QFKSc := (r3_fk_sort_c V_eq_dec Ty_eq_dec Sym_eq_dec FkQd
    AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q)).
  Local Abbreviation PFKIc := (r3_fk_sort_inv_c V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation PFKSc := (r3_fk_sort_c V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P)).
  Local Abbreviation IFKSc := (r3_fk_sort_c V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (inst_collage I)).

  Hypothesis Hsch : inst_sch I = map_src M.
  Hypothesis HKIg : keys_agree (inst_gens I).
  Hypothesis HIgen : forall g e, In (g, e) (inst_gens I) -> In e (sch_ens (inst_sch I)).

  Lemma r3_IK : keys_agree (col_fks (inst_collage I)).
  Proof. change (keys_agree (sch_fks (inst_sch I))). rewrite Hsch. exact HKS. Qed.

  Lemma r3_Ifk p : In p (sch_fks (map_src M)) -> In p (col_fks (inst_collage I)).
  Proof. intro H. change (In p (sch_fks (inst_sch I))). rewrite Hsch. exact H. Qed.

  Lemma r3_src_sort (v : V) a (ks : list Fk1) : forall s,
    QSc [(v, inr (inl a))]
      (Spec.base_translate.apply_path (map (@sbcf_src En1 Fk1 Fk2) ks) (t_var v))
      = Some s ->
    exists b, s = inr (inl b) /\
      ISc [(v, inr a)] (Spec.base_translate.apply_path ks (t_var v)) = Some (inr b).
  Proof.
    induction ks as [|k ks IH] using rev_ind; intros s H.
    - cbn [map] in H. change (QSc [(v, inr (inl a))] (t_var v) = Some s) in H.
      rewrite r3_var1 in H. injection H as <-.
      exists a. split; [reflexivity|]. apply r3_var1.
    - rewrite map_app in H. cbn [map] in H. rewrite r3_ap_snoc in H. rewrite r3_ap_snoc.
      destruct (QFKIc _ _ _ _ H) as (a' & b' & Hin & -> & Hu).
      destruct (IH _ Hu) as (b0 & Hb0 & Hi).
      pose proof (r3_C_fks En1_eq_dec M C _ _ _ HC (r3_Qfk _ Hin)) as Hc.
      cbv beta iota in Hc.
      destruct Hc as (a1 & b1 & Ha1 & -> & Hk).
      injection Hb0 as ->. injection Ha1 as <-.
      exists b1. split; [reflexivity|].
      exact (IFKSc _ k _ b0 b1 r3_IK (r3_Ifk _ Hk) Hi).
  Qed.

  Lemma r3_dst_sort_fw (v : V) a (ks : list Fk2) : forall b,
    PSc [(v, inr a)] (Spec.base_translate.apply_path ks (t_var v)) = Some (inr b) ->
    QSc [(v, inr (inr a))]
      (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) ks) (t_var v))
      = Some (inr (inr b)).
  Proof.
    induction ks as [|k ks IH] using rev_ind; intros b H.
    - change (PSc [(v, inr a)] (t_var v) = Some (inr b)) in H.
      rewrite r3_var1 in H. injection H as <-. apply r3_var1.
    - rewrite r3_ap_snoc in H. rewrite map_app. cbn [map]. rewrite r3_ap_snoc.
      destruct (PFKIc _ _ _ _ H) as (a' & b' & Hin & Hb & Hu).
      injection Hb as <-.
      pose proof (IH _ Hu) as Hq.
      assert (Hk : In (k, (a', b)) (sch_fks (map_dst M))).
      { rewrite <- HPT. exact Hin. }
      exact (QFKSc _ _ _ _ _ r3_QK (r3_QfkC _ (r3_C_dst En1_eq_dec M C k a' b HC Hk)) Hq).
  Qed.

  Lemma r3_dst_sort_bw (v : V) a (ks : list Fk2) : forall s,
    QSc [(v, inr (inr a))]
      (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) ks) (t_var v))
      = Some s ->
    exists b, s = inr (inr b) /\
      PSc [(v, inr a)] (Spec.base_translate.apply_path ks (t_var v)) = Some (inr b).
  Proof.
    induction ks as [|k ks IH] using rev_ind; intros s H.
    - cbn [map] in H. change (QSc [(v, inr (inr a))] (t_var v) = Some s) in H.
      rewrite r3_var1 in H. injection H as <-.
      exists a. split; [reflexivity|]. apply r3_var1.
    - rewrite map_app in H. cbn [map] in H. rewrite r3_ap_snoc in H. rewrite r3_ap_snoc.
      destruct (QFKIc _ _ _ _ H) as (a' & b' & Hin & -> & Hu).
      destruct (IH _ Hu) as (b0 & Hb0 & Hi).
      pose proof (r3_C_fks En1_eq_dec M C _ _ _ HC (r3_Qfk _ Hin)) as Hc.
      cbv beta iota in Hc.
      destruct Hc as (a2 & b2 & Ha2 & -> & Hk).
      injection Hb0 as ->. injection Ha2 as <-.
      exists b2. split; [reflexivity|].
      exact (PFKSc _ k _ b0 b2 r3_PK (r3_Pfk _ Hk) Hi).
  Qed.

  Lemma r3_be_dst (ks : list Fk2) : forall q0 p0,
    be q0 = Some p0 ->
    be (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) ks) q0)
      = Some (Spec.base_translate.apply_path ks p0).
  Proof.
    induction ks as [|k ks IH]; intros q0 p0 H; [exact H|].
    cbn [map]. change (be (Spec.base_translate.apply_path
        (map (@sbcf_dst En1 Fk1 Fk2) ks) (t_fk (sbcf_dst k) q0))
      = Some (Spec.base_translate.apply_path ks (t_fk k p0))).
    apply IH. cbn [sbc2_back]. rewrite H. reflexivity.
  Qed.

  Lemma r3_be_src (v : V) q0 p0 (ks : list Fk1) : forall r,
    be q0 = Some p0 ->
    be (Spec.base_translate.apply_path (map (@sbcf_src En1 Fk1 Fk2) ks) q0) = Some r ->
    exists path,
      tr (Spec.base_translate.apply_path ks (t_var v))
        = Spec.base_translate.tr_ok (Spec.base_translate.apply_path path (t_var v)) /\
      r = Spec.base_translate.apply_path path p0.
  Proof.
    induction ks as [|k ks IH] using rev_ind; intros r H0 H.
    - cbn [map] in H. change (be q0 = Some r) in H. rewrite H0 in H.
      injection H as <-. exists []. split; reflexivity.
    - rewrite map_app in H. cbn [map] in H. rewrite r3_ap_snoc in H. rewrite r3_ap_snoc.
      cbn [sbc2_back] in H.
      destruct (be (Spec.base_translate.apply_path (map (@sbcf_src En1 Fk1 Fk2) ks) q0))
        as [r0|] eqn:Hr0; [|discriminate].
      destruct (map_fk_img Fk1_eq_dec M k) as [[st pk]|] eqn:Hfk; [|discriminate].
      injection H as <-.
      destruct (IH r0 H0 eq_refl) as (path & Htr & ->).
      exists (path ++ pk). split.
      + cbn [Spec.base_translate.map_trans_term]. rewrite Htr, Hfk.
        rewrite r3_ap_app. reflexivity.
      + rewrite r3_ap_app. reflexivity.
  Qed.

  (* ---- (=>): an equation of J between read terms holds in P ---- *)
  Hypothesis Hsh2 : forall g e, In (g, e) (inst_gens I) ->
    exists u, tf_gen_img Gen_eq_dec t g = Some u /\ QS u = Some (inr (inl e)) /\
      exists p, be u = Some p /\ LP p (t_gen g).
  Hypothesis Hsh7 : forall q, In q (inst_eqs Q) ->
    exists l r, be (ieq_lhs q) = Some l /\ be (ieq_rhs q) = Some r /\ LP l r.
  Hypothesis HR1 : forall e p, PS p = Some (inr e) ->
    exists q, th p = Some q /\ QS q = Some (inr (inr e)).
  Hypothesis HSC : forall (se : sch_eq V Ty En1 Sym Fk1 Att1 Obj) e en2 w w',
    In se (sch_eqs (map_src M)) ->
    ISc [(sch_eq_var se, inr (sch_eq_en se))] (col_sch_lift (sch_eq_lhs se))
      = Some (inr e) ->
    ISc [(sch_eq_var se, inr (sch_eq_en se))] (col_sch_lift (sch_eq_rhs se))
      = Some (inr e) ->
    map_en_img En1_eq_dec M (sch_eq_en se) = Some en2 ->
    tr (col_sch_lift (sch_eq_lhs se)) = Spec.base_translate.tr_ok w ->
    tr (col_sch_lift (sch_eq_rhs se)) = Spec.base_translate.tr_ok w' ->
    PPc [(sch_eq_var se, inr en2)] w w'.
  Hypothesis HTeqen : forall se, In se (sch_eqs (map_dst M)) ->
    In (sch_eq_en se) (sch_ens (map_dst M)).

  Definition r3_PsiF (s : (Ty + (En1 + En2))%type)
      (a b : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) : Prop :=
    match s with
    | inl _ => True
    | inr _ => exists pa pb, be a = Some pa /\ be b = Some pb /\ PP pa pb
    end.

  Lemma r3_be_ent q s : QS q = Some (inr s) ->
    exists p e2, be q = Some p /\ PS p = Some (inr e2).
  Proof.
    intro H. destruct (r3_claim q) as [HA HB]. destruct s as [e1|e].
    - destruct (HB e1 H) as (e2 & p & q' & _ & Hb & Hp & _). exists p, e2. auto.
    - destruct (HA e H) as (p & q' & Hb & Hp & _). exists p, e. auto.
  Qed.

  Lemma r3_F_refl (t0 : term V Ty Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj) s :
    QS t0 = Some s -> r3_PsiF s t0 t0.
  Proof.
    intro H. destruct s as [ty|s]; [exact Logic.I|].
    destruct (r3_be_ent _ _ H) as (p & e2 & Hb & Hp).
    exists p, p. split; [exact Hb|]. split; [exact Hb|].
    exact (r3_refl V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En2_eq_dec P p _ Hp).
  Qed.

  Lemma r3_F_symm s a b : r3_PsiF s a b -> r3_PsiF s b a.
  Proof.
    destruct s as [ty|s]; [intros; exact Logic.I|].
    intros (pa & pb & Ha & Hb & H). exists pb, pa. split; [exact Hb|]. split; [exact Ha|].
    exact (r3_symm V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En2_eq_dec P [] pa pb H).
  Qed.

  Lemma r3_F_trans s a b c : r3_PsiF s a b -> r3_PsiF s b c -> r3_PsiF s a c.
  Proof.
    destruct s as [ty|s]; [intros; exact Logic.I|].
    intros (pa & pb & Ha & Hb & H) (pb' & pc & Hb' & Hc & H').
    rewrite Hb in Hb'. injection Hb' as <-.
    exists pa, pc. split; [exact Ha|]. split; [exact Hc|]. exact (PTR _ _ _ H H').
  Qed.

  Lemma r3_F_fk k u u' s s0 :
    QS (t_fk k u) = Some s -> QS (t_fk k u') = Some s -> QS u = Some s0 ->
    r3_PsiF s0 u u' -> r3_PsiF s (t_fk k u) (t_fk k u').
  Proof.
    intros H1 H2 H3 HP. destruct s as [ty|s]; [exact Logic.I|].
    destruct (QFKI _ _ _ H1) as (a & b & Hin & Hb & Hu).
    rewrite Hu in H3. injection H3 as <-.
    destruct HP as (pa & pb & Hpa & Hpb & Hpp).
    unfold r3_PsiF.
    pose proof (r3_C_fks En1_eq_dec M C _ _ _ HC (r3_Qfk _ Hin)) as Hc.
    destruct k as [k1|k2|e1]; cbv beta iota in Hc.
    - destruct Hc as (a1 & b1 & -> & -> & Hk). injection Hb as ->.
      destruct (r3_claim (t_fk (sbcf_src k1) u)) as [_ HB].
      destruct (HB b1 H1) as (e2 & P1 & q1 & _ & Hb1 & HP1 & _).
      cbn [sbc2_back]. cbn [sbc2_back] in Hb1. rewrite Hpa in Hb1. rewrite Hpa, Hpb.
      destruct (map_fk_img Fk1_eq_dec M k1) as [[st path]|]; [|discriminate].
      injection Hb1 as <-.
      exists (Spec.base_translate.apply_path path pa),
        (Spec.base_translate.apply_path path pb).
      split; [reflexivity|]. split; [reflexivity|].
      exact (PPC path pa pb _ Hpp HP1).
    - destruct Hc as (a2 & b2 & -> & -> & Hk). injection Hb as ->.
      destruct (r3_claim u) as [HA _].
      destruct (HA a2 Hu) as (p & q1 & Hbp & HPp & _).
      rewrite Hpa in Hbp. injection Hbp as <-.
      cbn [sbc2_back]. rewrite Hpa, Hpb.
      exists (t_fk k2 pa), (t_fk k2 pb).
      split; [reflexivity|]. split; [reflexivity|].
      exact (PFC k2 pa pb _ Hpp (PFKS k2 pa a2 b2 r3_PK (r3_Pfk _ Hk) HPp)).
    - cbn [sbc2_back]. exists pa, pb. auto.
  Qed.

  Lemma r3_F_sym f ts us s :
    QS (t_sym f ts) = Some s -> QS (t_sym f us) = Some s ->
    r3_PsiF s (t_sym f ts) (t_sym f us).
  Proof.
    intros H _.
    destruct (r3_sym_inl V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec
                Obj_eq_dec EnQd (inst_collage Q) f ts s H) as (ty & ->).
    exact Logic.I.
  Qed.

  Lemma r3_F_att a u u' s :
    QS (t_att a u) = Some s -> QS (t_att a u') = Some s ->
    r3_PsiF s (t_att a u) (t_att a u').
  Proof.
    intros H _.
    destruct (r3_att_inl V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec
                Obj_eq_dec EnQd (inst_collage Q) a u s H) as (ty & ->).
    exact Logic.I.
  Qed.

  Lemma r3_F_ax c l r s sg :
    In (c, l, r) (kb_eqs (Spec.base_saturate_correct.col_theory (inst_collage Q))) ->
    QSc c l = Some s -> QSc c r = Some s ->
    Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
      (Spec.base_saturate_correct.col_theory (inst_collage Q)) [] c sg ->
    r3_PsiF s (tm_subst sg l) (tm_subst sg r).
  Proof.
    intros Hin Hl Hr Hm. destruct s as [ty|s]; [exact Logic.I|]. unfold r3_PsiF.
    destruct (r3_eqs_cases Q c l r Hin)
      as [(se & Hse & -> & -> & ->)|[(te & -> & -> & ->)|(ie & Hie & -> & -> & ->)]].
    - rewrite HQC in Hse.
      destruct (r3_C_eqs En1_eq_dec M C se HC Hse) as [(q & Hq & ->)|(q & Hq & ->)];
        destruct q as [v en lhs rhs];
        cbn [sch_eq_var sch_eq_en sch_eq_lhs sch_eq_rhs] in *.
      + destruct (r3_sch_path V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) v (inl en) _ _ Hl) as (ks & Eks).
        destruct (r3_sch_path V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) v (inl en) _ _ Hr) as (ks' & Eks').
        unfold sbc_lift_src in *.
        destruct (r3_map_path_inv _ _ v _ _ Eks) as (ks0 & -> & ->).
        destruct (r3_map_path_inv _ _ v _ _ Eks') as (ks1 & -> & ->).
        rewrite !r3_map_path, !r3_csl_path in *.
        rewrite !r3_tsub_path.
        destruct (r3_src_sort v en ks0 _ Hl) as (b & Eb & Hil). injection Eb as ->.
        destruct (r3_src_sort v en ks1 _ Hr) as (b' & Eb' & Hir). injection Eb' as <-.
        pose proof (r3_morph1 V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) v (inl en) sg Hm) as Hsv.
        destruct (r3_claim (sg v)) as [_ HBv].
        destruct (HBv en Hsv) as (e2 & p0 & q0 & Hm2 & Hbe0 & HPp0 & _).
        assert (Hsl : QS (Spec.base_translate.apply_path
                            (map (@sbcf_src En1 Fk1 Fk2) ks0) (sg v))
                      = Some (inr (inl b))).
        { rewrite <- Hl. apply r3_ap_same. rewrite Hsv. symmetry. apply r3_var1. }
        assert (Hsr : QS (Spec.base_translate.apply_path
                            (map (@sbcf_src En1 Fk1 Fk2) ks1) (sg v))
                      = Some (inr (inl b))).
        { rewrite <- Hr. apply r3_ap_same. rewrite Hsv. symmetry. apply r3_var1. }
        destruct (proj2 (r3_claim _) b Hsl) as (_ & r1 & _ & _ & Hbr1 & _).
        destruct (proj2 (r3_claim _) b Hsr) as (_ & r2 & _ & _ & Hbr2 & _).
        destruct (r3_be_src v (sg v) p0 ks0 r1 Hbe0 Hbr1) as (path & Htr & ->).
        destruct (r3_be_src v (sg v) p0 ks1 r2 Hbe0 Hbr2) as (path' & Htr' & ->).
        pose proof (HSC (Build_sch_eq v en
                           (Spec.base_translate.apply_path ks0 (t_var v))
                           (Spec.base_translate.apply_path ks1 (t_var v)))
                        b e2 (Spec.base_translate.apply_path path (t_var v))
                        (Spec.base_translate.apply_path path' (t_var v)) Hq) as H.
        cbn [sch_eq_var sch_eq_en sch_eq_lhs sch_eq_rhs] in H.
        rewrite !r3_csl_path in H.
        specialize (H Hil Hir Hm2 Htr Htr').
        pose proof (r3_subst1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P v e2 _ _ (fun _ => p0) H HPp0) as H'.
        rewrite !r3_tsub_path in H'.
        exists (Spec.base_translate.apply_path path p0),
          (Spec.base_translate.apply_path path' p0).
        split; [exact Hbr1|]. split; [exact Hbr2|]. exact H'.
      + destruct (r3_sch_path V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) v (inr en) _ _ Hl) as (ks & Eks).
        destruct (r3_sch_path V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) v (inr en) _ _ Hr) as (ks' & Eks').
        unfold sbc_lift_dst in *.
        destruct (r3_map_path_inv _ _ v _ _ Eks) as (ks0 & -> & ->).
        destruct (r3_map_path_inv _ _ v _ _ Eks') as (ks1 & -> & ->).
        rewrite !r3_map_path, !r3_csl_path in *.
        rewrite !r3_tsub_path.
        destruct (r3_dst_sort_bw v en ks0 _ Hl) as (b & Eb & Hpl). injection Eb as ->.
        destruct (r3_dst_sort_bw v en ks1 _ Hr) as (b' & Eb' & Hpr). injection Eb' as <-.
        pose proof (r3_morph1 V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) v (inr en) sg Hm) as Hsv.
        destruct (proj1 (r3_claim (sg v)) en Hsv) as (p0 & q0 & Hbe0 & HPp0 & _).
        rewrite (r3_be_dst ks0 _ _ Hbe0), (r3_be_dst ks1 _ _ Hbe0).
        assert (Hax : PPc [(v, inr en)] (Spec.base_translate.apply_path ks0 (t_var v))
                        (Spec.base_translate.apply_path ks1 (t_var v))).
        { assert (HqP : In (Build_sch_eq v en
                              (Spec.base_translate.apply_path ks0 (t_var v))
                              (Spec.base_translate.apply_path ks1 (t_var v)))
                           (sch_eqs (inst_sch P))) by (rewrite HPT; exact Hq).
          pose proof (r3_eq_sch_in P _ HqP) as Hin'.
          cbn [sch_eq_var sch_eq_en sch_eq_lhs sch_eq_rhs] in Hin'.
          rewrite !r3_csl_path in Hin'.
          eapply Spec.base_decide_sound.pv_ax; [exact Hin'| |exact Hpl|exact Hpr].
          apply r3_decl1. rewrite HPT. exact (HTeqen _ Hq). }
        pose proof (r3_subst1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P v en _ _ (fun _ => p0) Hax HPp0) as H'.
        rewrite !r3_tsub_path in H'.
        eexists _, _. split; [reflexivity|]. split; [reflexivity|]. exact H'.
    - exfalso. exact (r3_ts_not_inr V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) _ _ _ Hl).
    - rewrite (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) sg _ _ Hl),
              (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) sg _ _ Hr).
      destruct (Hsh7 ie Hie) as (l' & r' & Hbl & Hbr & Hlp).
      destruct (r3_be_ent _ _ Hl) as (p & e2 & Hb & Hp).
      rewrite Hbl in Hb. injection Hb as <-.
      exists l', r'. split; [exact Hbl|]. split; [exact Hbr|].
      exact (PLIT l' r' e2 Hp Hlp).
  Qed.

  (* A term of P of an entity, sent by theta and read back, is itself. *)
  Lemma r3_BT (p : term V Ty Sym Fk2 Att2 Gen Sk Obj) : forall e q,
    PS p = Some (inr e) -> th p = Some q -> exists p', be q = Some p' /\ PP p' p.
  Proof.
    induction p as [y|f args|a u IHu|k u IHu|g|s0|o ty]; intros e q Hs Hth.
    1-3,6-7:
      exfalso; destruct (PENT _ _ Hs) as [(g0 & Hg & _)|(k0 & u0 & a0 & Hk & _)];
      discriminate.
    - destruct (r3_th_fk_inv Gen_eq_dec Sk_eq_dec I t u q k Hth) as (q0 & Hq0 & ->).
      destruct (PFKI _ _ _ Hs) as (a & b & Hin & Hb & Hu).
      destruct (IHu a q0 Hu Hq0) as (p1 & Hbp & Hpp).
      exists (t_fk k p1). split; [cbn [sbc2_back]; rewrite Hbp; reflexivity|].
      assert (Hs1 : PS p1 = Some (inr a))
        by exact (PWS _ _ _ (r3_symm V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P [] _ _ Hpp) Hu).
      assert (Hfk : PS (t_fk k p1) = Some (inr e)).
      { rewrite <- Hs. apply r3_fk_same. rewrite Hs1, Hu. reflexivity. }
      exact (PFC k p1 u _ Hpp Hfk).
    - unfold sbc2_theta, sbc_lift_dst in Hth. cbn [sbc_term_map sbc2_gsub] in Hth.
      unfold sbc2_ch_gimg in Hth.
      destruct (sbc_lookup Gen_eq_dec g (inst_gens I)) as [e1|] eqn:Hl; [|discriminate].
      destruct (tf_gen_img Gen_eq_dec t g) as [u|] eqn:Hu; [|discriminate].
      injection Hth as <-.
      destruct (Hsh2 g e1 (r3_sbc_lookup_in Gen_eq_dec g _ e1 Hl))
        as (u' & Hu' & Hsu & p0 & Hb0 & Hlp).
      rewrite Hu in Hu'. injection Hu' as <-.
      destruct (proj2 (r3_claim u) e1 Hsu) as (e2 & p & q' & _ & Hbp & HPp & _).
      rewrite Hb0 in Hbp. injection Hbp as <-.
      exists p0. split; [cbn [sbc2_back]; exact Hb0|].
      exact (PLIT p0 (t_gen g) e2 HPp Hlp).
  Qed.

  Lemma r3_fw e p p' q q' :
    PS p = Some (inr e) -> PS p' = Some (inr e) -> th p = Some q -> th p' = Some q' ->
    QPP q q' -> PP p p'.
  Proof.
    intros Hp Hp' Hq Hq' Hqq.
    destruct (HR1 e p Hp) as (q0 & Hq0 & Hs0). rewrite Hq in Hq0. injection Hq0 as <-.
    pose proof (Proofs.eval_comp_law_coeval_s_tr_prov_skel.cv_tr_prov_skel
      V Ty (En1 + En2) Sym (sbc_fk En1 Fk1 Fk2) (Att1 + Att2) G S Obj V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd
      (Spec.base_saturate_correct.col_theory (inst_collage Q)) r3_PsiF
      r3_F_refl r3_F_symm r3_F_trans r3_F_fk r3_F_sym r3_F_att r3_F_ax
      [] q q' Hqq (inr (inr e)) (fun y => t_var y) Hs0
      (r3_morph0 V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) (fun y => t_var y))) as K.
    pose proof (QWS _ _ _ Hqq Hs0) as Hs1.
    rewrite (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) (fun y => t_var y) q _ Hs0),
            (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd (inst_collage Q) (fun y => t_var y) q' _ Hs1) in K.
    destruct K as (pa & pb & Ha & Hb & Hab).
    destruct (r3_BT p e q Hp Hq) as (p1 & H1 & Hp1). rewrite Ha in H1. injection H1 as <-.
    destruct (r3_BT p' e q' Hp' Hq') as (p2 & H2 & Hp2). rewrite Hb in H2. injection H2 as <-.
    exact (PTR _ _ _ (r3_symm V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec P [] _ _ Hp1) (PTR _ _ _ Hab Hp2)).
  Qed.

  (* ---- (<=): an equation of P holds in J between the theta images ---- *)
  Local Abbreviation ICS u s := (Spec.base_instance_check.ic_has_sort java_tys obj_test
    I u s).

  Hypothesis HIeqs : forall e, In e (inst_eqs I) ->
    exists s, ICS (ieq_lhs e) s /\ ICS (ieq_rhs e) s.
  Hypothesis HattT : forall a i, map_att_img Att1_eq_dec M a = Some i ->
    (forall y, ai_term i <> t_var y) /\ (forall k u, ai_term i <> t_fk k u).
  Hypothesis Hsh4 : forall q, In q (inst_eqs I) ->
    exists l r, ths (ieq_lhs q) = Some l /\ ths (ieq_rhs q) = Some r /\ LQ l r.
  Hypothesis HeqsP : Forall2
    (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
         (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
       tr (ieq_lhs q) = Spec.base_translate.tr_ok (ieq_lhs q') /\
       tr (ieq_rhs q) = Spec.base_translate.tr_ok (ieq_rhs q'))
    (inst_eqs I) (inst_eqs P).

  (* A term of I of a type translates to no entity term. *)
  Lemma r3_notent (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) ty w :
    ICS u (s_ty ty) -> tr u = Spec.base_translate.tr_ok w ->
    (forall g, w <> t_gen g) /\ (forall k u', w <> t_fk k u').
  Proof.
    destruct u as [y|f args|b u|k u|g|s0|o ty']; intros Hs Htr.
    - exfalso. unfold Spec.base_instance_check.ic_has_sort in Hs.
      inversion Hs; subst. eapply r3_maps_nil; eassumption.
    - cbn [Spec.base_translate.map_trans_term] in Htr.
      match type of Htr with
      | match ?X with _ => _ end = _ => destruct X
      end; [|discriminate].
      injection Htr as <-. split; intros; discriminate.
    - cbn [Spec.base_translate.map_trans_term] in Htr.
      destruct (tr u) as [r|err]; [|discriminate].
      destruct (map_att_img Att1_eq_dec M b) as [i|] eqn:Hi; [|discriminate].
      injection Htr as <-.
      destruct (HattT b i Hi) as (Hv & Hf).
      destruct (ai_term i) as [y|f' args'|a' u'|k' u'|g'|s'|o' ty''];
        cbn [Spec.base_translate.sch_term_lift Spec.base_translate.term_subst1].
      + exfalso. exact (Hv y eq_refl).
      + split; intros; discriminate.
      + split; intros; discriminate.
      + exfalso. exact (Hf k' u' eq_refl).
      + destruct g'.
      + destruct s'.
      + split; intros; discriminate.
    - exfalso. unfold Spec.base_instance_check.ic_has_sort in Hs. inversion Hs.
    - exfalso. unfold Spec.base_instance_check.ic_has_sort in Hs. inversion Hs.
    - cbn [Spec.base_translate.map_trans_term] in Htr. injection Htr as <-.
      split; intros; discriminate.
    - cbn [Spec.base_translate.map_trans_term] in Htr. injection Htr as <-.
      split; intros; discriminate.
  Qed.

  Lemma r3_hs_fk_inv k (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) a :
    ICS (t_fk k u) (s_en a) ->
    exists en1, In (k, (en1, a)) (sch_fks (inst_sch I)) /\ ICS u (s_en en1).
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort in *.
    inversion H; subst.
    match goal with
    | Hk : maps_to _ _ (_, _), Ha : has_sort _ _ _ _ _ (s_en _) |- _ =>
        eexists; split; [exact (r3_maps_in _ _ _ Hk)|exact Ha]
    end.
  Qed.

  Lemma r3_hs_gen_inv g a :
    ICS (t_gen (Sym := Sym) (Fk := Fk1) (Att := Att1) (Sk := Sk) (Obj := Obj)
           (V := V) (Ty := Ty) g) (s_en a) ->
    In (g, a) (inst_gens I).
  Proof.
    intro H. unfold Spec.base_instance_check.ic_has_sort in *.
    inversion H; subst.
    match goal with
    | Hg : maps_to _ _ _ |- _ => exact (r3_maps_in _ _ _ Hg)
    end.
  Qed.

  (* A term of I of an entity a: its chase image L, linked, is J-equal to
     theta of its translation. *)
  Lemma r3_key (u : term V Ty Sym Fk1 Att1 Gen Sk Obj) : forall a w,
    ICS u (s_en a) -> tr u = Spec.base_translate.tr_ok w ->
    exists L q1 e2, ths u = Some L /\ QS L = Some (inr (inl a)) /\
      QS (t_fk (sbcf_link a) L) = Some (inr (inr e2)) /\ th w = Some q1 /\
      QPP (t_fk (sbcf_link a) L) q1.
  Proof.
    induction u as [y|f args|b u IHu|k u IHu|g|s0|o ty]; intros a w Hs Htr;
      unfold Spec.base_instance_check.ic_has_sort in Hs.
    1-3,6-7: exfalso; inversion Hs; subst; eapply r3_maps_nil; eassumption.
    - destruct (r3_hs_fk_inv k u a Hs) as (en1 & Hk & Harg).
      cbn [Spec.base_translate.map_trans_term] in Htr.
      destruct (tr u) as [r|err] eqn:Hr; [|discriminate].
      destruct (map_fk_img Fk1_eq_dec M k) as [[st path]|] eqn:Hfk; [|discriminate].
      injection Htr as <-.
      assert (Hk' : In (k, (en1, a)) (sch_fks (map_src M))).
      { rewrite <- Hsch. exact Hk. }
      destruct (IHu en1 r Harg eq_refl) as (L0 & q1a & e2a & HL0 & HsL0 & _ & Hth & HQ1).
      destruct (HSend _ _ _ Hk') as (HaS & Hen1S).
      destruct (r3_rule V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec x M eds0
                  k en1 a Heds HKS Hk' Hen1S)
        as (st' & path' & Hfk' & r0 & Hr0 & Hen & Hlr).
      rewrite Hfk in Hfk'. injection Hfk' as <- <-.
      destruct (r3_lookup_has En1_eq_dec (map_ens M) a (Hmapen a HaS)) as (e2b & Hmb).
      change (map_en_img En1_eq_dec M a = Some e2b) in Hmb.
      assert (HsL : QS (t_fk (sbcf_src k) L0) = Some (inr (inl a))).
      { exact (QFKS _ L0 _ _ r3_QK
                 (r3_QfkC _ (r3_C_src En1_eq_dec M C k en1 a HC Hk')) HsL0). }
      assert (Hl : LQ (t_fk (sbcf_link a) (t_fk (sbcf_src k) L0))
                      (Spec.base_translate.apply_path
                         (map (@sbcf_dst En1 Fk1 Fk2) path)
                         (t_fk (sbcf_link en1) L0))).
      { pose proof (Hrules r0 en1 _ _ L0 Hr0 Hen Hlr HsL0) as H.
        rewrite (r3_subst_path V_eq_dec x (map (@sbcf_dst En1 Fk1 Fk2) path)
                   (t_fk (sbcf_link en1) (t_var x)) L0) in H.
        rewrite r3_subst_fk1, r3_subst_fk2 in H. exact H. }
      assert (Hsw : QS (t_fk (sbcf_link a) (t_fk (sbcf_src k) L0))
                    = Some (inr (inr e2b)))
        by exact (r3_link_sort a e2b _ HaS Hmb HsL).
      pose proof (QLIT _ _ (inr e2b) Hsw Hl) as Hpp1.
      pose proof (QWS _ _ _ Hpp1 Hsw) as Hsr.
      pose proof (QPC (map (@sbcf_dst En1 Fk1 Fk2) path) _ _ _ HQ1 Hsr) as Hpp2.
      exists (t_fk (sbcf_src k) L0),
        (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) path) q1a), e2b.
      split; [exact (r3_ths_fk Gen_eq_dec Sk_eq_dec t u L0 k HL0)|].
      split; [exact HsL|]. split; [exact Hsw|].
      split; [exact (r3_th_path Gen_eq_dec Sk_eq_dec I t path r q1a Hth)|].
      exact (QTR _ _ _ Hpp1 Hpp2).
    - pose proof (r3_hs_gen_inv g a Hs) as Hin.
      cbn [Spec.base_translate.map_trans_term] in Htr. injection Htr as <-.
      destruct (Hsh2 g a Hin) as (u0 & Hu0 & Hsu0 & _).
      assert (HaS : In a (sch_ens (map_src M))).
      { rewrite <- Hsch. exact (HIgen g a Hin). }
      destruct (r3_lookup_has En1_eq_dec (map_ens M) a (Hmapen a HaS)) as (e2 & Hm2).
      change (map_en_img En1_eq_dec M a = Some e2) in Hm2.
      pose proof (r3_link_sort a e2 u0 HaS Hm2 Hsu0) as Hsl.
      exists u0, (t_fk (sbcf_link a) u0), e2.
      split.
      { unfold sbc2_theta_src, sbc_lift_src. cbn [sbc_term_map sbc2_gsub]. exact Hu0. }
      split; [exact Hsu0|]. split; [exact Hsl|].
      split.
      { unfold sbc2_theta, sbc_lift_dst. cbn [sbc_term_map sbc2_gsub].
        unfold sbc2_ch_gimg.
        destruct (r3_in_sbc_lookup Gen_eq_dec g _ a Hin) as (a' & Ha').
        rewrite Ha', Hu0.
        rewrite (HKIg g a' a (r3_sbc_lookup_in Gen_eq_dec g _ a' Ha') Hin).
        reflexivity. }
      exact (r3_refl V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q _ _ Hsl).
  Qed.

  Definition r3_PsiB (s : (Ty + En2)%type) (a b : term V Ty Sym Fk2 Att2 Gen Sk Obj)
      : Prop :=
    match s with
    | inl _ => True
    | inr _ => exists qa qb, th a = Some qa /\ th b = Some qb /\ QPP qa qb
    end.

  Lemma r3_B_refl (t0 : term V Ty Sym Fk2 Att2 Gen Sk Obj) s :
    PS t0 = Some s -> r3_PsiB s t0 t0.
  Proof.
    intro H. destruct s as [ty|e]; [exact Logic.I|].
    destruct (HR1 e t0 H) as (q & Hq & Hs).
    exists q, q. split; [exact Hq|]. split; [exact Hq|].
    exact (r3_refl V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q q _ Hs).
  Qed.

  Lemma r3_B_symm s a b : r3_PsiB s a b -> r3_PsiB s b a.
  Proof.
    destruct s as [ty|s]; [intros; exact Logic.I|].
    intros (qa & qb & Ha & Hb & H). exists qb, qa. split; [exact Hb|]. split; [exact Ha|].
    exact (r3_symm V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q [] qa qb H).
  Qed.

  Lemma r3_B_trans s a b c : r3_PsiB s a b -> r3_PsiB s b c -> r3_PsiB s a c.
  Proof.
    destruct s as [ty|s]; [intros; exact Logic.I|].
    intros (qa & qb & Ha & Hb & H) (qb' & qc & Hb' & Hc & H').
    rewrite Hb in Hb'. injection Hb' as <-.
    exists qa, qc. split; [exact Ha|]. split; [exact Hc|]. exact (QTR _ _ _ H H').
  Qed.

  Lemma r3_B_fk k u u' s s0 :
    PS (t_fk k u) = Some s -> PS (t_fk k u') = Some s -> PS u = Some s0 ->
    r3_PsiB s0 u u' -> r3_PsiB s (t_fk k u) (t_fk k u').
  Proof.
    intros H1 H2 H3 HP. destruct s as [ty|s]; [exact Logic.I|].
    destruct (PFKI _ _ _ H1) as (a & b & Hin & Hb & Hu).
    injection Hb as ->.
    rewrite Hu in H3. injection H3 as <-.
    destruct HP as (qa & qb & Ha & Hb & Hqq).
    destruct (HR1 a u Hu) as (q & Hq & Hsq). rewrite Ha in Hq. injection Hq as <-.
    assert (Hk : In (k, (a, b)) (sch_fks (map_dst M))) by (rewrite <- HPT; exact Hin).
    unfold r3_PsiB.
    exists (t_fk (sbcf_dst k) qa), (t_fk (sbcf_dst k) qb).
    split; [exact (r3_th_fk Gen_eq_dec Sk_eq_dec I t u qa k Ha)|].
    split; [exact (r3_th_fk Gen_eq_dec Sk_eq_dec I t u' qb k Hb)|].
    exact (QFC (sbcf_dst k) qa qb _ Hqq
             (QFKS _ qa _ _ r3_QK (r3_QfkC _ (r3_C_dst En1_eq_dec M C k a b HC Hk)) Hsq)).
  Qed.

  Lemma r3_B_sym f ts us s :
    PS (t_sym f ts) = Some s -> PS (t_sym f us) = Some s ->
    r3_PsiB s (t_sym f ts) (t_sym f us).
  Proof.
    intros H _.
    destruct (r3_sym_inl V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) f ts s H) as (ty & ->). exact Logic.I.
  Qed.

  Lemma r3_B_att a u u' s :
    PS (t_att a u) = Some s -> PS (t_att a u') = Some s ->
    r3_PsiB s (t_att a u) (t_att a u').
  Proof.
    intros H _.
    destruct (r3_att_inl V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) a u s H) as (ty & ->). exact Logic.I.
  Qed.

  Lemma r3_B_ax c l r s sg :
    In (c, l, r) (kb_eqs (Spec.base_saturate_correct.col_theory (inst_collage P))) ->
    PSc c l = Some s -> PSc c r = Some s ->
    Spec.base_decide_sound.ctx_morphism V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage P)) [] c sg ->
    r3_PsiB s (tm_subst sg l) (tm_subst sg r).
  Proof.
    intros Hin Hl Hr Hm. destruct s as [ty|s]; [exact Logic.I|]. unfold r3_PsiB.
    destruct (r3_eqs_cases P c l r Hin)
      as [(se & Hse & -> & -> & ->)|[(te & -> & -> & ->)|(ie & Hie & -> & -> & ->)]].
    - rewrite HPT in Hse. destruct se as [v en lhs rhs].
      cbn [sch_eq_var sch_eq_en sch_eq_lhs sch_eq_rhs] in *.
      destruct (r3_sch_path V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) v en _ _ Hl) as (ks0 & ->).
      destruct (r3_sch_path V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) v en _ _ Hr) as (ks1 & ->).
      rewrite !r3_csl_path in Hl, Hr. rewrite !r3_csl_path, !r3_tsub_path.
      pose proof (r3_morph1 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) v en sg Hm) as Hsv.
      destruct (HR1 en (sg v) Hsv) as (q0 & Hq0 & Hsq0).
      exists (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) ks0) q0),
        (Spec.base_translate.apply_path (map (@sbcf_dst En1 Fk1 Fk2) ks1) q0).
      split; [exact (r3_th_path Gen_eq_dec Sk_eq_dec I t ks0 _ q0 Hq0)|].
      split; [exact (r3_th_path Gen_eq_dec Sk_eq_dec I t ks1 _ q0 Hq0)|].
      assert (Hax : QPPc [(v, inr (inr en))]
                      (Spec.base_translate.apply_path
                         (map (@sbcf_dst En1 Fk1 Fk2) ks0) (t_var v))
                      (Spec.base_translate.apply_path
                         (map (@sbcf_dst En1 Fk1 Fk2) ks1) (t_var v))).
      { pose proof (r3_C_eq_dst En1_eq_dec M C _ HC Hse) as HqC.
        rewrite <- HQC in HqC.
        pose proof (r3_eq_sch_in Q _ HqC) as Hin'.
        cbn [sch_eq_var sch_eq_en sch_eq_lhs sch_eq_rhs] in Hin'.
        unfold sbc_lift_dst in Hin'. rewrite !r3_map_path, !r3_csl_path in Hin'.
        eapply Spec.base_decide_sound.pv_ax;
          [exact Hin'| |exact (r3_dst_sort_fw v en ks0 s Hl)
                       |exact (r3_dst_sort_fw v en ks1 s Hr)].
        apply r3_decl1. rewrite HQC.
        apply (r3_C_ens_inr En1_eq_dec M C en HC).
        exact (HTeqen _ Hse). }
      pose proof (r3_subst1 V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q v (inr en) _ _ (fun _ => q0) Hax Hsq0) as H'.
      rewrite !r3_tsub_path in H'. exact H'.
    - exfalso. exact (r3_ts_not_inr V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) _ _ _ Hl).
    - rewrite (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) sg _ _ Hl),
              (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) sg _ _ Hr).
      destruct (r3_F2_in_r _ _ _ _ HeqsP Hie) as (ie0 & Hie0 & Htrl & Htrr).
      destruct (HIeqs ie0 Hie0) as (s0 & Hsl & Hsr).
      destruct s0 as [ty|a].
      + exfalso.
        destruct (r3_notent _ ty _ Hsl Htrl) as (Hng & Hnf).
        destruct (PENT _ _ Hl) as [(g0 & Hg & _)|(k0 & u0 & a0 & Hk & _)].
        * exact (Hng g0 Hg).
        * exact (Hnf k0 u0 Hk).
      + destruct (r3_key _ a _ Hsl Htrl) as (L1 & q1 & e1 & HL1 & HsL1 & Hsk1 & Hq1 & HQ1).
        destruct (r3_key _ a _ Hsr Htrr) as (L2 & q2 & e2 & HL2 & HsL2 & Hsk2 & Hq2 & HQ2).
        destruct (Hsh4 ie0 Hie0) as (l0 & r0 & Hl0 & Hr0 & Hlq).
        rewrite HL1 in Hl0. injection Hl0 as <-.
        rewrite HL2 in Hr0. injection Hr0 as <-.
        pose proof (QLIT _ _ (inl a) HsL1 Hlq) as H12.
        pose proof (QFC (sbcf_link a) L1 L2 _ H12 Hsk1) as H12'.
        exists q1, q2. split; [exact Hq1|]. split; [exact Hq2|].
        exact (QTR _ _ _ (r3_symm V_eq_dec Ty_eq_dec Sym_eq_dec FkQd AttQd G_eq_dec S_eq_dec Obj_eq_dec EnQd Q [] _ _ HQ1) (QTR _ _ _ H12' HQ2)).
  Qed.

  Lemma r3_bw e p p' q q' :
    PS p = Some (inr e) -> PS p' = Some (inr e) -> th p = Some q -> th p' = Some q' ->
    PP p p' -> QPP q q'.
  Proof.
    intros Hp Hp' Hq Hq' Hpp.
    pose proof (Proofs.eval_comp_law_coeval_s_tr_prov_skel.cv_tr_prov_skel
      V Ty En2 Sym Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
      (Spec.base_saturate_correct.col_theory (inst_collage P)) r3_PsiB
      r3_B_refl r3_B_symm r3_B_trans r3_B_fk r3_B_sym r3_B_att r3_B_ax
      [] p p' Hpp (inr e) (fun y => t_var y) Hp
      (r3_morph0 V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) (fun y => t_var y))) as K.
    rewrite (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) (fun y => t_var y) p _ Hp),
            (r3_closed V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec (inst_collage P) (fun y => t_var y) p' _ Hp') in K.
    destruct K as (qa & qb & Ha & Hb & Hab).
    rewrite Hq in Ha. injection Ha as <-. rewrite Hq' in Hb. injection Hb as <-.
    exact Hab.
  Qed.

  Lemma r3_main e p p' q q' :
    PS p = Some (inr e) -> PS p' = Some (inr e) -> th p = Some q -> th p' = Some q' ->
    (QPP q q' <-> PP p p').
  Proof.
    intros Hp Hp' Hq Hq'. split.
    - exact (r3_fw e p p' q q' Hp Hp' Hq Hq').
    - exact (r3_bw e p p' q q' Hp Hp' Hq Hq').
  Qed.

End Main.

Theorem sbc2_read_r3_proof : Proofs.sigma_by_chase_iface2.sbc2_read_r3.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t.
  cbv zeta. intro Hok.
  pose proof (Proofs.sigma_by_chase_sub_read_r1.sbc2_read_r1_proof V Ty Sym En1
    Fk1 Att1 En2 Fk2 Att2 Gen Sk G S Obj Cls java_tys obj_test
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
    x o o_s d_in d_co d_po d_s fuel rfuel n fuel_s M I out C eds0 igb isb J t Hok)
    as HR1.
  destruct Hok as [Hpre Hrules].
  destruct Hpre as (Hhyps & HC & Heds & Hshape & Hsat & _).
  destruct Hhyps as (_ & _ & _ & _ & Hre & Hsch & _ & HchkS & HchkT & HchkI & HchkM & Htab).
  destruct Hshape as (HQC & Hsh2 & _ & Hsh4 & Hgens & _ & Hsh7 & _).
  destruct Hsat as (HchkQ & HichkQ & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkQ) as (_ & HKQ & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkS) as (_ & HKS & _ & _ & HSend & _).
  destruct (proj1 (Proofs.base_schema_check.sch_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkT) as (_ & HKT & _ & _ & _ & HTeqs).
  destruct (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HichkQ) as (_ & _ & HQgens & _).
  destruct (proj1 (Proofs.base_instance_check.inst_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkI)
    as (HKIg & _ & HIgen & _ & HIeqs).
  pose proof (proj1 (Proofs.base_mapping_check.map_check_correct_proof
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) HchkM) as Hwf.
  destruct Hwf as (_ & _ & _ & _ & _ & Hatt & Hmapen & _).
  destruct (proj1 (Proofs.sigma_tables.sigma_tables_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Htab)
      as [Hsp _].
  destruct (proj1 (Proofs.sigma_pres.sigma_pres_ok_iff_proof
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hsp) as (HPT & _ & Hgf & HeqsP).
  assert (HattT : forall a i, map_att_img Att1_eq_dec M a = Some i ->
    (forall y, ai_term i <> t_var y) /\ (forall k u, ai_term i <> t_fk k u)).
  { intros a i Ha.
    destruct (Hatt a i (r3_assoc_in Att1_eq_dec _ _ _ Ha)) as (en & ty & _ & _ & Hs).
    unfold Spec.base_mapping_check.att_img_has_sort in Hs.
    split; [intros y Hy | intros k u Hy]; rewrite Hy in Hs; inversion Hs;
      eapply r3_maps_nil; eassumption. }
  assert (HTeqen : forall se, In se (sch_eqs (map_dst M)) ->
    In (sch_eq_en se) (sch_ens (map_dst M))).
  { intros se Hse. exact (proj1 (HTeqs se Hse)). }
  assert (Hre' : Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec
      (fun c l0 r0 => lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
         Att2_eq_dec Spec.base_mapping_eqs.empty_set_eq_dec
         Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
         (sch_theory (map_dst M)) (lit_ok java_tys obj_test (map_dst M))
         c l0 r0) M).
  { intros se Hse. destruct (Hre se Hse) as (en2 & l2 & r2 & H1 & H2 & H3 & H4).
    exists en2, l2, r2. split; [exact H1|]. split; [exact H2|].
    split; [exact H3|].
    destruct (Proofs.lit_bridge.lit_bridge_col_eq_proof V Ty En2 Sym Fk2 Att2
                Empty_set Empty_set Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec
                Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                Spec.base_mapping_eqs.empty_set_eq_dec
                Spec.base_mapping_eqs.empty_set_eq_dec Obj_eq_dec En2_eq_dec
                _ _ _ _ H4) as (L & HF & HP).
    exists L. split; [|exact HP].
    eapply Forall_impl; [|exact HF].
    intros p Hp. cbv beta in Hp.
    apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof V Ty En2 Sym
                    Fk2 Att2 Obj Cls java_tys obj_test Ty_eq_dec
                    (map_dst M) p)).
    exact Hp. }
  pose proof (Proofs.sigma_pw_trans_prov.sch_case_proof
    (Vd := V_eq_dec) (Tyd := Ty_eq_dec) (Symd := Sym_eq_dec)
    (En1d := En1_eq_dec) (Fk1d := Fk1_eq_dec) (Att1d := Att1_eq_dec)
    (En2d := En2_eq_dec) (Fk2d := Fk2_eq_dec) (Att2d := Att2_eq_dec)
    (Gend := Gen_eq_dec) (Skd := Sk_eq_dec) (Objd := Obj_eq_dec)
    java_tys obj_test M I (sgt_out_pres out) Hsch HPT Hre') as HSC.
  unfold sbc2_r3. intros e p p' q q' Hp Hp' Hq Hq'.
  exact (r3_main java_tys obj_test V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec G_eq_dec S_eq_dec x M I (sgt_out_pres out) (chi_pres J) C eds0
    igb isb t HC HQC HKQ HKS HSend HKT HPT Hmapen Heds HQgens Hgens Hrules Hsch
    HKIg HIgen Hsh2 Hsh7 HR1 HSC HTeqen HIeqs HattT Hsh4 HeqsP
    e p p' q q' Hp Hp' Hq Hq').
Qed.

Print Assumptions sbc2_read_r3_proof.
