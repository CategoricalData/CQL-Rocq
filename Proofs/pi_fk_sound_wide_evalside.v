(* Piece pi-fk-sound-wide: the eval side
   pfsw_obs_eval_side of Proofs/pi_fk_sound_wide_obs.v.

   By induction on the side u (sorted s_ty ty in the context (x: t)),
   es_inv u: u evaluates (pfs_eval) at (t, j) to a term a, its reference
   value r at alpha exists (pfsw_ref), a = r in the wide reading, and a
   has the sort ty in I's collage with some accepted values declared.
   - a variable has an entity sort, a foreign key too: no case;
   - an external value: itself on both sides (lit_provable_refl);
   - an attribute att of a path p = ks(x): pfc_reach gives the row
     (en, j') of the path, pfs_row_entries the value of att there, and
     pflw_agree_path (with pflw_fixed_step_proof) the wide equality with
     alpha's image of the null nf(ks(gen)).att, which is the reference
     value by esl_link / esl_tx_att (pi_fk_sound_wide_evalside_link.v);
   - a typeside symbol: the arguments one by one (mirror fixpoints of the
     inner go of each function), then lit_provable_cong_sym.
   No Admitted, no Axiom, no Parameter. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_talg Spec.base_saturate Spec.base_schema Spec.base_collage
  Spec.pi_repr Spec.pi_inst Spec.pi_fk_path_comp Spec.base_decide Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.base_schema_check Spec.base_mapping
  Spec.base_instance Spec.base_transform Spec.delta_inst Spec.pi_universal Spec.pi_fk_sound
  Spec.sigma_pointwise Spec.lit_bridge Spec.base_sig Spec.base_typeside
  Spec.pi_plan_fixed_given_faithful Spec.base_decide_free.
From CqlCoq Require Proofs.pi_fk_sound_wide_obs Proofs.pi_fk_sound_wide_evalside_link
  Proofs.pi_fk_sound_path Proofs.pi_fk_path_comp_reduce Proofs.pi_fk_path_comp_want
  Proofs.pi_fk_sound_wide_obsD Proofs.pi_fk_sound Proofs.pi_inst Proofs.pi_fk_path_comp_short
  Proofs.pi_parts_by_prep Proofs.declare_monotone Proofs.pi_declared_accepted
  Proofs.lit_bridge Proofs.base_inst_model_sound_lookup Proofs.pi_nodup_unique_match
  Proofs.pi_fk_path_comp_wide_long Proofs.pi_fk_path_comp_wide_shift
  Proofs.pi_fk_path_comp_wide_kept Proofs.pi_fk_path_comp Proofs.base_term.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Generic list facts.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma es_kl_first_in {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (v : X) (l : list (K * X)) :
  Spec.base_saturate.key_lookup dec k l = Some v ->
  In (k, v) (Spec.base_saturate.first_keys dec l).
Proof.
  induction l as [|[k0 v0] l IH]; cbn; [discriminate|].
  destruct (dec k k0) as [<-|Hne].
  - intro E. injection E as <-. left. reflexivity.
  - intro E. right. apply filter_In. split; [exact (IH E)|]. cbn.
    destruct (dec k k0) as [C|_]; [contradiction|reflexivity].
Qed.

Lemma es_kl_forall2 {K A B : Type} (d : forall x y : K, {x = y} + {x <> y})
    (R : K * A -> K * B -> Prop) xs ys k v :
  Forall2 R xs ys -> (forall p c, R p c -> fst c = fst p) ->
  Spec.base_saturate.key_lookup d k xs = Some v ->
  exists w, Spec.base_saturate.key_lookup d k ys = Some w /\ R (k, v) (k, w).
Proof.
  intros H Hf. induction H as [|[k0 v0] [k1 w1] xs ys Hr _ IH]; cbn; [discriminate|].
  pose proof (Hf _ _ Hr) as E. cbn in E. subst k1.
  destruct (d k k0) as [<-|_].
  - intros E. injection E as <-. exists w1. split; [reflexivity|exact Hr].
  - exact IH.
Qed.

Lemma es_kl_from {K E X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (edec : forall x y : E, {x = y} + {x <> y})
    (k : K) (t : E) (t1 : X) (L : list (K * (E * X))) :
  Spec.base_saturate.key_lookup dec k L = Some (t, t1) ->
  Spec.base_saturate.key_lookup dec k
    (map (fun p => (fst p, snd (snd p)))
       (filter (fun p => if edec (fst (snd p)) t then true else false) L))
  = Some t1.
Proof.
  induction L as [|[k0 [s d]] L IH]; intro H; [discriminate H|].
  cbn [Spec.base_saturate.key_lookup] in H. cbn [filter fst snd].
  destruct (dec k k0) as [<-|Hne].
  - injection H as -> ->. destruct (edec t t) as [_|C]; [|contradiction].
    cbn [map fst snd Spec.base_saturate.key_lookup].
    destruct (dec k k) as [_|C]; [reflexivity|contradiction].
  - destruct (edec s t).
    + cbn [map fst snd Spec.base_saturate.key_lookup].
      destruct (dec k k0) as [C|_]; [contradiction|]. exact (IH H).
    + exact (IH H).
Qed.

Lemma es_f2_inl {A B C : Type} (R : A -> B + C -> Prop) (l1 : list A) (l2 : list B) :
  Forall2 (fun a d => R a (inl d)) l1 l2 -> Forall2 R l1 (map inl l2).
Proof. induction 1; cbn; constructor; assumption. Qed.

Section ES.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable fk_var : V.
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.

Local Abbreviation PART := (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation ELEM := (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
Local Abbreviation PI := (@Spec.pi_inst.pi_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
    java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP).
Local Abbreviation LKP t := (Spec.base_saturate.key_lookup En2_eq_dec t
    (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))).
Local Abbreviation TS := (Spec.base_mapping.map_dst M).
Local Abbreviation DIR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI).
Local Abbreviation DYR := (Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec
    Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
    Spec.base_talg.empty_set_eq_dec Obj_eq_dec En2_eq_dec dY).
Local Abbreviation IMG a g := (Spec.base_transform.tf_sk_img
    (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) (Spec.pi_inst.pe_tf a) g).
Local Abbreviation WIDE w v := (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.base_collage.inst_collage IP))
    (Spec.sigma_pointwise.lit_ok java_tys obj_test (Spec.base_instance.inst_sch IP))
    [] w v).
Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation FULL f :=(f V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
    obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o).
Local Abbreviation SETTING := (Spec.pi_universal.pu_setting_pi java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o).
Local Abbreviation TMT := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
Local Abbreviation TT := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
Local Abbreviation TTM := (Spec.base_talg.talg_term V Ty Sym Empty_set Att2 Obj).
Local Abbreviation TB := (term V Ty Sym Fk1 Att1 (Spec.delta_inst.delta_row En1)
    (Spec.base_talg.talg_gen Empty_set Att2) Obj).
Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation TAB := (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Local Abbreviation gen := (@t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt).
Local Abbreviation IC := (Spec.base_collage.inst_collage IP).
Local Abbreviation SOD D := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare IC D))).
Local Abbreviation LOK := (Spec.sigma_pointwise.lit_ok java_tys obj_test
    (Spec.base_instance.inst_sch IP)).
Local Abbreviation DS := (Spec.base_schema_check.sch_decls java_tys TS).
Local Abbreviation DE := (Spec.delta_inst.delta_embed V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit
    Empty_set Obj).
Local Abbreviation TX T u := (Spec.base_talg.trans_x Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec T u).
Local Abbreviation PEVX x r u := (Spec.pi_fk_sound.pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec o x r u).

(* ------------------------------------------------------------------ *)
(* Mirror fixpoints of the inner go of each function at t_sym.         *)
(* ------------------------------------------------------------------ *)

Definition es_pgo (x : V) (r : En2 * nat) :=
  fix go (us : list TMT)
    : Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 Empty_set Empty_set Obj (list tmI) :=
  match us with
  | [] => Spec.pi_universal.pu_ok []
  | a :: as' =>
      match PEVX x r a with
      | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
      | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row _) =>
          Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_value a)
      | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm a') =>
          match go as' with
          | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
          | Spec.pi_universal.pu_ok as'' => Spec.pi_universal.pu_ok (a' :: as'')
          end
      end
  end.

Lemma es_pev_sym x r f us :
  PEVX x r (t_sym f us)
  = match es_pgo x r us with
    | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
    | Spec.pi_universal.pu_ok args' =>
        Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (t_sym f args'))
    end.
Proof. reflexivity. Qed.

Definition es_tgo (T : TAB) :=
  fix go (ts : list TT)
    : Spec.base_talg.ta_run V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (list TTM) :=
  match ts with
  | [] => Spec.base_talg.ta_ok []
  | u :: us =>
      match TX T u with
      | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
      | Spec.base_talg.ta_ok u' =>
          match go us with
          | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
          | Spec.base_talg.ta_ok us' => Spec.base_talg.ta_ok (u' :: us')
          end
      end
  end.

Lemma es_tx_sym (T : TAB) f (ts : list TT) :
  TX T (t_sym f ts)
  = match es_tgo T ts with
    | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
    | Spec.base_talg.ta_ok args' => Spec.base_talg.ta_ok (t_sym f args')
    end.
Proof. reflexivity. Qed.

Definition es_dgo :=
  fix go (ts : list TTM)
    : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj (list TB) :=
  match ts with
  | [] => Spec.delta_inst.dl_ok []
  | u :: us =>
      Spec.delta_inst.dl_bind (DE u) (fun u' =>
        Spec.delta_inst.dl_bind (go us) (fun us' => Spec.delta_inst.dl_ok (u' :: us')))
  end.

Lemma es_de_sym f (ts : list TTM) :
  DE (t_sym f ts)
  = Spec.delta_inst.dl_bind (es_dgo ts) (fun args' => Spec.delta_inst.dl_ok (t_sym f args')).
Proof. reflexivity. Qed.

Definition es_fgo (alpha : ELEM) :=
  fix go (xs : list TB)
    : list tmI + Spec.base_transform.tf_missing (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Empty_set Att2) :=
  match xs with
  | [] => inl []
  | b :: xs' =>
      match Spec.base_transform.tf_apply RD YD (Spec.pi_inst.pe_tf alpha) b with
      | inr e => inr e
      | inl y =>
          match go xs' with
          | inl ys => inl (y :: ys)
          | inr e => inr e
          end
      end
  end.

Lemma es_tf_sym (alpha : ELEM) f (bs : list TB) :
  Spec.base_transform.tf_apply RD YD (Spec.pi_inst.pe_tf alpha) (t_sym f bs)
  = match es_fgo alpha bs with
    | inl ys => inl (t_sym f ys)
    | inr e => inr e
    end.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Sorts in I's collage with values declared.                          *)
(* ------------------------------------------------------------------ *)

Lemma es_sod_mono D1 D2 c (t : tmI) s :
  incl D1 D2 -> SOD D1 c t = Some s -> SOD D2 c t = Some s.
Proof.
  intros Hi H.
  exact (Proofs.declare_monotone.declare_monotone_sort_proof _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec IC D1 D2 c t s Hi H).
Qed.

Lemma es_kbI D : Spec.base_decide_free.kb_syms
    (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare IC D))
  = Spec.base_collage.kb_syms_of (Spec.pi_inst.pi_declare IC D).
Proof. reflexivity. Qed.

Lemma es_sod_obj D c ty : In (c, ty) D -> SOD D [] (t_obj c ty) = Some (inl ty).
Proof.
  intro Hin. unfold Spec.base_decide_sound.sort_of. rewrite es_kbI.
  apply (Proofs.base_inst_model_sound_lookup.ks_obj_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
  apply (Proofs.base_inst_model_sound_lookup.obj_lk_in _ _ _ _ _ _ _ _ _ Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  unfold Proofs.base_inst_model_sound_lookup.col_objs. apply in_flat_map.
  exists (Spec.base_collage.Build_col_eq [] (t_obj c ty) (t_obj c ty)). split.
  - cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_eqs]. apply in_or_app. right.
    apply in_map_iff. exists (c, ty). auto.
  - cbn. auto.
Qed.

Lemma es_sod_sym D f tys ty (ws : list tmI) :
  Spec.base_saturate.key_lookup Sym_eq_dec f
    (Spec.base_sig.sig_syms (Spec.base_collage.col_sig IC)) = Some (tys, ty) ->
  Forall2 (fun w s0 => SOD D [] w = Some s0) ws (map inl tys) ->
  SOD D [] (t_sym f ws) = Some (inl ty).
Proof.
  intros Hk Hf. unfold Spec.base_decide_sound.sort_of. rewrite es_kbI.
  apply (Proofs.base_inst_model_sound_lookup.ks_sym_iff _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
  exists (map inl tys). split.
  - rewrite (Proofs.base_inst_model_sound_lookup.sym_lk _ _ _ _ _ _ _ _ _ Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
    cbn [Spec.pi_inst.pi_declare Spec.base_collage.col_sig]. rewrite Hk. reflexivity.
  - eapply Forall2_impl; [|exact Hf]. intros w s0 Hw. exact Hw.
Qed.

Lemma es_lit_sort D (a : tmI) s :
  Forall LOK D -> SOD D [] a = Some s ->
  Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
    (Spec.base_saturate_correct.col_theory IC) LOK [] a s.
Proof.
  intros HD Hs. exists D. split; [exact HD|].
  pose proof (Proofs.lit_bridge.lit_bridge_declare_sort_proof _ _ _ _ _ _ _ _ _
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    En1_eq_dec IC D [] a) as E.
  exact (eq_trans (eq_sym E) Hs).
Qed.

Lemma es_ctx_nil : Spec.base_decide_sound.ctx_declared
    (Spec.base_saturate_correct.col_theory IC) [].
Proof. intros v s H. destruct H. Qed.

(* ------------------------------------------------------------------ *)
(* The induction, at a fixed row alpha of the part P of t.             *)
(* ------------------------------------------------------------------ *)

Section Row.
Variable t : En2.
Variable j : nat.
Variable P : PART.
Variable alpha : ELEM.
Variable x : V.
Hypothesis Hpi : PI = Spec.pi_inst.pi_ok o.
Hypothesis HdI : DIR.
Hypothesis HdY : DYR.
Hypothesis Hsch : Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M.
Hypothesis Hts : Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
                 = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M).
Hypothesis HS : NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)).
Hypothesis HT : NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)).
Hypothesis Hfix : Proofs.pi_fk_path_comp_wide_long.pflw_fixed_step V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  M IP o.
Hypothesis HP : LKP t = Some P.
Hypothesis Ha : nth_error (Spec.pi_inst.pp_elems P) j = Some alpha.

Local Abbreviation HSX u s := (Spec.base_term_type.has_sort obj_test DS [] [(x, t)] u s).
Local Abbreviation PEV u := (PEVX x (t, j) u).
Local Abbreviation REF u r := (Proofs.pi_fk_sound_wide_obs.pfsw_ref V_eq_dec En1_eq_dec
    Fk2_eq_dec Att2_eq_dec P alpha x u r).

Definition es_inv (u : TMT) : Prop :=
  forall ty, HSX u (Spec.base_term_type.s_ty ty) ->
  exists a r, PEV u = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm a)
    /\ REF u r /\ WIDE a r
    /\ exists D, Forall LOK D /\ SOD D [] a = Some (inl ty).

(* Inversions of has_sort. *)
Lemma es_hs_en u en : HSX u (Spec.base_term_type.s_en en) ->
  In en (Spec.base_schema.sch_ens TS).
Proof. intros H. inversion H; subst; assumption. Qed.

Lemma es_hs_var v ty : HSX (t_var v) (Spec.base_term_type.s_ty ty) -> False.
Proof.
  intros H. inversion H; subst.
  match goal with Hm : Spec.base_term_type.maps_to _ _ _ |- _ =>
    destruct Hm as (l1 & l2 & E & _); destruct l1; discriminate E end.
Qed.

Lemma es_hs_att att p ty : HSX (t_att att p) (Spec.base_term_type.s_ty ty) ->
  exists en, Spec.base_term_type.maps_to (Spec.base_schema.sch_atts TS) att (en, ty)
    /\ HSX p (Spec.base_term_type.s_en en).
Proof. intros H. inversion H; subst. eexists. split; eassumption. Qed.

Lemma es_hs_sym f us ty : HSX (t_sym f us) (Spec.base_term_type.s_ty ty) ->
  exists dom, Spec.base_term_type.maps_to
      (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts TS)))
      f (dom, ty)
    /\ Forall2 (fun u d => HSX u (Spec.base_term_type.s_ty d)) us dom.
Proof. intros H. inversion H; subst. eexists. split; eassumption. Qed.

Lemma es_hs_obj c ty0 ty : HSX (t_obj c ty0) (Spec.base_term_type.s_ty ty) ->
  ty0 = ty /\ LOK (c, ty).
Proof.
  intros H. inversion H; subst. split; [reflexivity|].
  unfold Spec.sigma_pointwise.lit_ok. rewrite Hsch.
  unfold Spec.base_schema_check.sch_decls. rewrite Hts. cbn [fst snd].
  econstructor; eassumption.
Qed.

Lemma es_var v : es_inv (t_var v).
Proof. intros ty H. exfalso. exact (es_hs_var v ty H). Qed.

Lemma es_fk k p : es_inv (t_fk k p).
Proof. intros ty H. inversion H. Qed.

Lemma es_obj c ty0 : es_inv (t_obj c ty0).
Proof.
  intros ty H. destruct (es_hs_obj c ty0 ty H) as [-> Hok].
  assert (Hs : SOD [(c, ty)] [] (t_obj c ty) = Some (inl ty)).
  { apply es_sod_obj. left. reflexivity. }
  assert (HD : Forall LOK [(c, ty)]) by (constructor; [exact Hok|constructor]).
  exists (t_obj c ty), (t_obj c ty). split; [reflexivity|]. split.
  { exists (t_obj c ty), (t_obj c ty). split; [reflexivity|]. split; reflexivity. }
  split.
  - exact (Proofs.lit_bridge.lit_provable_refl_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      _ _ [] (t_obj c ty) (inl ty) es_ctx_nil (es_lit_sort _ _ _ HD Hs)).
  - exists [(c, ty)]. split; [exact HD|exact Hs].
Qed.

Lemma es_declared_ok :
  Forall LOK (Spec.pi_inst.po_declared o ++ []).
Proof.
  apply Forall_forall. intros q Hq. rewrite app_nil_r in Hq.
  apply (proj2 (Proofs.lit_bridge.lit_bridge_lit_ok_iff_proof _ _ _ _ _ _ _ _
    java_tys obj_test Ty_eq_dec (Spec.base_instance.inst_sch IP) q)).
  exact (FULL Proofs.pi_declared_accepted.pi_declared_accepted_proof Hpi q Hq).
Qed.

Lemma es_lkp_unique en (P0 P1 : PART) :
  In P0 (Spec.pi_inst.po_parts o) -> Spec.pi_inst.pp_en P0 = en ->
  LKP en = Some P1 -> P0 = P1.
Proof.
  intros Hin Hen H1.
  assert (H0 : LKP en = Some P0).
  { apply Proofs.pi_fk_sound.key_lookup_nodup_hit.
    - replace (map fst _) with (map Spec.pi_inst.pp_en (Spec.pi_inst.po_parts o))
        by (rewrite map_map; reflexivity).
      rewrite (FULL Proofs.pi_inst.pi_parts_are_entities_proof Hpi). exact HT.
    - apply in_map_iff. exists P0. rewrite Hen. split; [reflexivity|exact Hin]. }
  rewrite H0 in H1. injection H1 as ->. reflexivity.
Qed.

Lemma es_att att p : es_inv (t_att att p).
Proof.
  intros ty H. destruct (es_hs_att att p ty H) as (en & Hm & Hp).
  pose proof (es_hs_en p en Hp) as Hen.
  destruct (Proofs.pi_fk_sound_path.pfs_classify _ _ _ _ _ _ _ _ V_eq_dec En2_eq_dec
              Fk2_eq_dec java_tys obj_test TS x t p en Hp) as (ks & Hks & Hend).
  destruct (Proofs.pi_fk_path_comp_reduce.pfc_reach java_tys obj_test cls_enum V_eq_dec
              Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o x p Hpi
              ks t j P alpha en HP Ha Hks Hend) as (j' & P' & beta & Hev & HP' & Hb).
  (* the value of att at the row (en, j') *)
  assert (Hrow : Spec.pi_universal.pu_row En2_eq_dec o (en, j') = Some beta).
  { unfold Spec.pi_universal.pu_row, Spec.pi_universal.pu_part. cbn [fst snd].
    rewrite HP'. exact Hb. }
  destruct (FULL Proofs.pi_fk_sound.pfs_row_entries en j' beta Hpi HT Hrow)
    as (P0 & fs & vs & HinP & HPen & Hnth & _ & _ & Hvs & Hmap).
  pose proof (es_lkp_unique en P0 P' HinP HPen HP') as E0. subst P0.
  pose proof (Proofs.pi_fk_sound_path.pfs_maps_to_lookup _ _ Att2_eq_dec _ _ _ Hm) as Hk.
  assert (Hlat : Spec.base_saturate.key_lookup Att2_eq_dec att
      (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec TS en) = Some ty).
  { unfold Spec.base_talg.atts_from.
    apply (es_kl_from Att2_eq_dec En2_eq_dec att en ty).
    rewrite Proofs.pi_fk_path_comp_reduce.pfc_lookup_first_keys. exact Hk. }
  apply Proofs.pi_parts_by_prep.pi_map_forall2 in Hmap.
  destruct (es_kl_forall2 Att2_eq_dec _ _ _ att ty Hmap
              (fun q c Hc => Proofs.pi_nodup_unique_match.pnu_att_one_key _ _ _ _ _ _ _ Hc)
              Hlat) as (w0 & Hw0 & Hone).
  unfold Spec.pi_inst.pi_att_one in Hone. cbv zeta in Hone.
  destruct (Spec.base_saturate.sat_gen _ _ _ _) as [xg|] eqn:Hg; [|discriminate Hone].
  destruct (Spec.base_transform.tf_sk_img _ _ _) as [w'|] eqn:Hw'; [|discriminate Hone].
  injection Hone as <-. cbn [fst] in Hw'.
  (* the tables of t and en *)
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part t P Hpi HP) as (_ & HRT & _).
  destruct (FULL Proofs.pi_fk_path_comp_want.pfw_part en P' Hpi HP') as (_ & HRT' & _ & Hnull).
  destruct (Proofs.pi_fk_sound_wide_obsD.pfsw_gen_row En2_eq_dec Fk2_eq_dec dY fuel TS en
              _ HRT') as (xg0 & Hxg0 & Hxin).
  assert (Exg : xg0 = xg).
  { pose proof (eq_trans (eq_sym Hxg0) Hg) as E. injection E as ->. reflexivity. }
  subst xg0.
  pose proof (es_kl_first_in Att2_eq_dec att (en, ty) _ Hk) as Hfk.
  pose proof (Hnull en xg att ty Hen Hxin Hfk) as Hplan.
  destruct (FULL Proofs.pi_fk_path_comp_wide_long.pflw_agree_path Hpi HdI HdY Hsch HS Hfix
              x p ks t j P alpha en j' P' beta HP Ha Hks Hend Hev HP' Hb xg att Hplan)
    as (y & w & v & Hy & Hw & Hv & Hwide).
  rewrite Hw' in Hw. injection Hw as <-.
  assert (Hans := Proofs.pi_fk_path_comp_want.pfw_dY_right V Ty Sym En2 Fk2 Att2 Obj Cls
                    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                    Att2_eq_dec Obj_eq_dec dY fuel HdY).
  pose proof (Proofs.pi_fk_sound_wide_evalside_link.esl_link V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec En2_eq_dec
                dY fuel TS t en _ _ ks xg Hans HRT HRT' Hend Hxg0) as Hlink.
  assert (Hny : Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec
                  (Spec.pi_inst.pp_ytab P) (Spec.pi_repr.fk_path ks gen) = Some y).
  { rewrite Hlink. exact Hy. }
  pose proof (Proofs.pi_fk_sound_wide_evalside_link.esl_tx_att V Ty En2 Sym Fk2 Att2 Obj
                V_eq_dec Fk2_eq_dec _ x att p ks y Hks Hny) as Htx.
  (* the sort of the value *)
  destruct (FULL Proofs.pi_fk_path_comp_short.pfs_img en P' beta en xg att ty Hpi HdI Hsch
              HP' (nth_error_In _ _ Hb) Hen Hxin Hfk) as (w1 & Hw1 & Hsrt).
  rewrite Hw' in Hw1. injection Hw1 as <-.
  specialize (Hsrt []).
  unfold Spec.pi_universal.pu_th_with in Hsrt.
  rewrite Proofs.declare_monotone.declare_monotone_dec_collage_proof in Hsrt.
  exists w', v. split; [|split; [|split]].
  - cbn [Spec.pi_fk_sound.pfs_eval]. rewrite Hev. cbv beta iota.
    rewrite Hvs. rewrite Hw0. reflexivity.
  - exists (t_sk (inr (y, att))), (t_sk (inr (y, att))). split; [exact Htx|]. split.
    + reflexivity.
    + cbn [Spec.base_transform.tf_apply]. rewrite Hv. reflexivity.
  - exact Hwide.
  - exists (Spec.pi_inst.po_declared o ++ []). split; [exact es_declared_ok|exact Hsrt].
Qed.

Local Abbreviation LIFT u := (Spec.base_talg.subst1 V_eq_dec x gen
    (Spec.base_collage.col_sch_lift u)).

Lemma es_pgo_cons r a as' : es_pgo x r (a :: as')
  = match PEVX x r a with
    | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
    | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row _) =>
        Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_value a)
    | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm a') =>
        match es_pgo x r as' with
        | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
        | Spec.pi_universal.pu_ok as'' => Spec.pi_universal.pu_ok (a' :: as'')
        end
    end.
Proof. reflexivity. Qed.

Lemma es_tgo_cons (T : TAB) u us : es_tgo T (u :: us)
  = match TX T u with
    | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
    | Spec.base_talg.ta_ok u' =>
        match es_tgo T us with
        | Spec.base_talg.ta_stop w => Spec.base_talg.ta_stop w
        | Spec.base_talg.ta_ok us' => Spec.base_talg.ta_ok (u' :: us')
        end
    end.
Proof. reflexivity. Qed.

Lemma es_dgo_cons u us : es_dgo (u :: us)
  = Spec.delta_inst.dl_bind (DE u) (fun u' =>
      Spec.delta_inst.dl_bind (es_dgo us) (fun us' => Spec.delta_inst.dl_ok (u' :: us'))).
Proof. reflexivity. Qed.

Lemma es_fgo_cons b xs : es_fgo alpha (b :: xs)
  = match Spec.base_transform.tf_apply RD YD (Spec.pi_inst.pe_tf alpha) b with
    | inr e => inr e
    | inl y =>
        match es_fgo alpha xs with
        | inl ys => inl (y :: ys)
        | inr e => inr e
        end
    end.
Proof. reflexivity. Qed.

Lemma es_args (us : list TMT) dom :
  Forall es_inv us ->
  Forall2 (fun u d => HSX u (Spec.base_term_type.s_ty d)) us dom ->
  exists as_ rs ls bs D,
    es_pgo x (t, j) us = Spec.pi_universal.pu_ok as_
    /\ es_tgo (Spec.pi_inst.pp_ytab P) (map (Spec.base_talg.subst1 V_eq_dec x gen)
          (map Spec.base_collage.col_sch_lift us)) = Spec.base_talg.ta_ok ls
    /\ es_dgo ls = Spec.delta_inst.dl_ok bs
    /\ es_fgo alpha bs = inl rs
    /\ Forall2 (fun a r => WIDE a r) as_ rs
    /\ Forall LOK D
    /\ Forall2 (fun a d => SOD D [] a = Some (inl d)) as_ dom.
Proof.
  intros Hall H2. revert Hall.
  induction H2 as [|u d us dom Hu _ IH]; intros Hall.
  - exists [], [], [], [], []. repeat split; constructor.
  - pose proof (Forall_inv Hall) as Iu. pose proof (Forall_inv_tail Hall) as Ius.
    destruct (Iu d Hu) as (a & r & Hev & (l & b & Htx & Hde & Htf) & Hw & (D1 & HD1 & Hs1)).
    destruct (IH Ius) as (as_ & rs & ls & bs & D2 & Hp & Ht & Hd & Hf & HW & HD2 & HS2).
    exists (a :: as_), (r :: rs), (l :: ls), (b :: bs), (D1 ++ D2).
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    + rewrite es_pgo_cons, Hev, Hp. reflexivity.
    + cbn [map]. rewrite es_tgo_cons, Htx, Ht. reflexivity.
    + rewrite es_dgo_cons, Hde. cbn [Spec.delta_inst.dl_bind]. rewrite Hd. reflexivity.
    + rewrite es_fgo_cons, Htf, Hf. reflexivity.
    + constructor; assumption.
    + apply Forall_app. split; assumption.
    + constructor.
      * apply (es_sod_mono D1); [apply incl_appl, incl_refl|exact Hs1].
      * eapply Forall2_impl; [|exact HS2]. intros a0 d0 E.
        apply (es_sod_mono D2); [apply incl_appr, incl_refl|exact E].
Qed.

Lemma es_sym f us : Forall es_inv us -> es_inv (t_sym f us).
Proof.
  intros Hall ty H. destruct (es_hs_sym f us ty H) as (dom & Hm & H2).
  destruct (es_args us dom Hall H2)
    as (as_ & rs & ls & bs & D & Hp & Ht & Hd & Hf & HW & HD & HS2).
  pose proof (Proofs.pi_fk_sound_path.pfs_maps_to_lookup _ _ Sym_eq_dec _ _ _ Hm) as Hk.
  assert (Hk' : Spec.base_saturate.key_lookup Sym_eq_dec f
      (Spec.base_sig.sig_syms (Spec.base_collage.col_sig IC)) = Some (dom, ty)).
  { change (Spec.base_collage.col_sig IC)
      with (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP))).
    rewrite Hsch, Hts. exact Hk. }
  assert (Hs : SOD D [] (t_sym f as_) = Some (inl ty)).
  { apply (es_sod_sym D f dom ty as_ Hk'). apply es_f2_inl. exact HS2. }
  exists (t_sym f as_), (t_sym f rs). split; [|split; [|split]].
  - rewrite es_pev_sym, Hp. reflexivity.
  - exists (t_sym f ls), (t_sym f bs). split; [|split].
    + cbn [Spec.base_collage.col_sch_lift Spec.base_talg.subst1].
      rewrite es_tx_sym, Ht. reflexivity.
    + rewrite es_de_sym, Hd. reflexivity.
    + rewrite es_tf_sym, Hf. reflexivity.
  - exact (Proofs.lit_bridge.lit_provable_cong_sym_proof _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec
      Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      _ _ [] f as_ rs (inl ty) es_ctx_nil HW (es_lit_sort _ _ _ HD Hs)).
  - exists D. split; [exact HD|exact Hs].
Qed.

Lemma es_main u : es_inv u.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk2 Att2 Empty_set Empty_set Obj
            es_inv es_var es_sym (fun att p _ => es_att att p) (fun k p _ => es_fk k p)
            (fun g => match g with end) (fun s => match s with end) es_obj u).
Qed.

End Row.

Lemma es_side_here (t : En2) (j : nat) (alpha : ELEM)
    (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj) :
  SETTING ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
  NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
  Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
  In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
  Spec.base_schema.sch_eq_en e = t ->
  forall (u : TMT) (ty : Ty),
  Spec.base_schema_check.sch_has_sort java_tys obj_test TS e u (Spec.base_term_type.s_ty ty) ->
  exists P a r,
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P
    /\ PEVX (Spec.base_schema.sch_eq_var e) (t, j) u
       = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm a)
    /\ Proofs.pi_fk_sound_wide_obs.pfsw_ref V_eq_dec En1_eq_dec Fk2_eq_dec Att2_eq_dec
         P alpha (Spec.base_schema.sch_eq_var e) u r
    /\ WIDE a r.
Proof.
  intros Hset HS HT Hrow _ Het u ty Hsort.
  pose proof Hset as Hset'.
  destruct Hset' as (_ & _ & Hts & _ & _ & Hsch & _ & HdI & HdY & Hpi).
  pose proof (Proofs.pi_fk_path_comp_wide_long.pflw_fixed_step_proof V Ty Sym En1 Fk1 Att1
    En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o fk_var
    (Proofs.pi_fk_path_comp.pfc_faithful_all V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M)
    (Proofs.pi_fk_path_comp_wide_shift.pflw_shift_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    (Proofs.pi_fk_path_comp_wide_kept.pflw_kept_all_proof V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
       Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o)
    Hset) as Hfix.
  unfold Spec.pi_universal.pu_row in Hrow. cbn [fst snd] in Hrow.
  destruct (Spec.pi_universal.pu_part En2_eq_dec o t) as [P|] eqn:HP; [|discriminate Hrow].
  unfold Spec.base_schema_check.sch_has_sort, Spec.base_schema_check.eq_ctxt,
    Spec.base_schema_check.eq_ctxe in Hsort.
  rewrite Het in Hsort.
  destruct (es_main t j P alpha (Spec.base_schema.sch_eq_var e) Hpi HdI HdY Hsch Hts HS HT
              Hfix HP Hrow u ty Hsort) as (a & r & Hev & Href & Hw & _).
  exists P, a, r. split; [reflexivity|]. split; [exact Hev|]. split; [exact Href|exact Hw].
Qed.

End ES.

Theorem pfsw_obs_eval_side_proof : Proofs.pi_fk_sound_wide_obs.pfsw_obs_eval_side.
Proof.
  unfold Proofs.pi_fk_sound_wide_obs.pfsw_obs_eval_side.
  exact es_side_here.
Qed.

Print Assumptions pfsw_obs_eval_side_proof.
