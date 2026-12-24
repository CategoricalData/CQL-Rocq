(* Piece rdec_sh_m_part1 (piece rel-delta-eq-eval), generic core.
   For any presentation P, any th = col_theory (pi_dec_collage P js) and
   any rsh_ev model whose type values are read in ims_talg_theory T' A ms:
   if generators, labelled nulls, foreign keys and attributes have values
   of their sorts, P's typeside signature is T''s, and P's declared values
   are in ms, then every well-sorted term has a value of its sort (part 1).
   The pattern is part1_cip_gen of Proofs/eval_coeval_id_presents_one.v. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_schema.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.base_decide_free Spec.base_decide_cong Spec.pi_inst Spec.base_typeside
  Spec.base_sig.
From CqlCoq Require Import Spec.base_inst_model_sound.
From CqlCoq Require Proofs.base_term.
From CqlCoq Require Import Proofs.base_inst_model_sound_lookup.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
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

Section P1Core.

  Variables V Ty En Sym Fk Att G K Obj R En' Fk' Att' Sk' : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable G_eq_dec   : forall x y : G,   {x = y} + {x <> y}.
  Variable K_eq_dec   : forall x y : K,   {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Att'_eq_dec : forall x y : Att', {x = y} + {x <> y}.
  Variable Sk'_eq_dec : forall x y : Sk', {x = y} + {x <> y}.

  Variable P : inst_pres V Ty En Sym Fk Att G K Obj.
  Variables js ms : list (Obj * Ty).
  Variable T' : schema V Ty En' Sym Fk' Att' Obj.
  Variable A : talg V Ty Sym Sk' Att' Obj.
  Variable car : En -> R -> Prop.
  Variable gv : G -> option R.
  Variable kv : K -> option (talg_term V Ty Sym Sk' Att' Obj).
  Variable fkf : Fk -> R -> option R.
  Variable attf : Att -> R -> option (talg_term V Ty Sym Sk' Att' Obj).

  Local Notation tm := (term V Ty Sym Fk Att G K Obj).
  Local Notation ttm := (talg_term V Ty Sym Sk' Att' Obj).
  Local Notation val := ((R + ttm)%type).
  Local Notation DCP := (Spec.pi_inst.pi_dec_collage P js).
  Local Notation th := (Spec.base_saturate_correct.col_theory DCP).
  Local Notation TC := (Spec.pi_inst.pi_dec_collage (ims_talg_pres T' A) ms).
  Local Notation TTH := (ims_talg_theory T' A ms).
  Local Notation SO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec th).
  Local Notation KSP := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec G_eq_dec K_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation TSO := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att'_eq_dec Sk'_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation TPA := (Spec.base_decide_sound.provable_args V_eq_dec Ty_eq_dec
    Sym_eq_dec Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att'_eq_dec Sk'_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec TTH).
  Local Notation EV := (rsh_ev gv kv fkf attf).
  Local Notation SAME := (rsh_same car
    (ims_talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att'_eq_dec Sk'_eq_dec
       Obj_eq_dec T' A ms)
    (ims_talg_provable V_eq_dec Ty_eq_dec Sym_eq_dec Att'_eq_dec Sk'_eq_dec
       Obj_eq_dec T' A ms)).
  Local Notation HOLDS := (rsh_holds EV SAME).
  Local Notation VS := (rsh_vs SO (fun x => t_var x) SAME).

  (* The model's facts. *)
  Hypothesis Hsig : Spec.base_typeside.ts_sig (sch_ts (inst_sch P))
                    = Spec.base_typeside.ts_sig (sch_ts T').
  Hypothesis Hms : incl (js ++ ims_col_values P) ms.
  Hypothesis Hgen : forall g e, key_lookup G_eq_dec g (inst_gens P) = Some e ->
    exists x, gv g = Some x /\ car e x.
  Hypothesis Hsk : forall k ty, key_lookup K_eq_dec k (inst_sks P) = Some ty ->
    exists w, kv k = Some w /\ TSO [] w = Some (inl ty).
  Hypothesis Hfk : forall k e1 e2 x,
    key_lookup Fk_eq_dec k (sch_fks (inst_sch P)) = Some (e1, e2) -> car e1 x ->
    exists y, fkf k x = Some y /\ car e2 y.
  Hypothesis Hatt : forall a e ty x,
    key_lookup Att_eq_dec a (sch_atts (inst_sch P)) = Some (e, ty) -> car e x ->
    exists w, attf a x = Some w /\ TSO [] w = Some (inl ty).

  (* ---------------- collages ---------------- *)

  Lemma p1_dcp_sig : col_sig DCP = Spec.base_typeside.ts_sig (sch_ts T').
  Proof. rewrite <- Hsig. destruct js; reflexivity. Qed.
  Lemma p1_dcp_atts : col_atts DCP = sch_atts (inst_sch P).
  Proof. destruct js; reflexivity. Qed.
  Lemma p1_dcp_fks : col_fks DCP = sch_fks (inst_sch P).
  Proof. destruct js; reflexivity. Qed.
  Lemma p1_dcp_gens : col_gens DCP = inst_gens P.
  Proof. destruct js; reflexivity. Qed.
  Lemma p1_dcp_sks : col_sks DCP = inst_sks P.
  Proof. destruct js; reflexivity. Qed.
  Lemma p1_tc_sig : col_sig TC = Spec.base_typeside.ts_sig (sch_ts T').
  Proof. destruct ms; reflexivity. Qed.

  Lemma p1_objs_dcp : forall p, In p (col_objs DCP) -> In p ms.
  Proof.
    intros p H. apply Hms. destruct js as [|q js'] eqn:Ej.
    - exact H.
    - unfold col_objs in H. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare
        col_eqs] in H.
      rewrite flat_map_app in H. apply in_app_iff in H as [H|H].
      + apply in_or_app. right. exact H.
      + apply in_or_app. left. apply in_flat_map in H as [ce [Hce Hp]].
        apply in_map_iff in Hce as [q0 [<- Hq0]].
        destruct q0 as [o ty]. cbn in Hp. destruct Hp as [<-|[<-|[]]]; exact Hq0.
  Qed.

  Lemma p1_tc_objs : forall p, In p ms -> In p (col_objs TC).
  Proof.
    intros p H. destruct ms as [|m ms'] eqn:Em; [destruct H|].
    unfold col_objs. cbn [Spec.pi_inst.pi_dec_collage Spec.pi_inst.pi_declare col_eqs].
    rewrite flat_map_app. apply in_app_iff. right.
    apply in_flat_map. exists (Build_col_eq [] (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))).
    split.
    - rewrite <- Em. apply in_map_iff. exists p. split; [reflexivity|]. rewrite Em. exact H.
    - cbn. left. destruct p; reflexivity.
  Qed.

  Lemma p1_tctx_nil : Spec.base_decide_sound.ctx_declared TTH [].
  Proof. intros x s H. destruct H. Qed.

  Lemma p1_same_ty : forall w ty, TSO [] w = Some (inl ty) ->
    SAME (inl ty) (inr w) (inr w).
  Proof.
    intros w ty Hs. cbn. unfold ims_talg_sort, ims_talg_provable.
    split; [exact Hs|]. split; [exact Hs|].
    eapply Spec.base_decide_sound.pv_refl; [exact p1_tctx_nil|exact Hs].
  Qed.

  (* ---------------- the evaluator on symbols ---------------- *)

  Fixpoint p1_ev_list (rho : V -> val) (ts : list tm) : option (list ttm) :=
    match ts with
    | [] => Some []
    | u :: us =>
        match EV rho u with
        | Some (inr w) =>
            match p1_ev_list rho us with
            | Some ws => Some (w :: ws)
            | None => None
            end
        | _ => None
        end
    end.

  Lemma p1_ev_sym : forall rho f (args : list tm),
    EV rho (t_sym f args) =
    match p1_ev_list rho args with
    | Some ws => Some (inr (t_sym f ws))
    | None => None
    end.
  Proof.
    intros rho f args. cbn [rsh_ev].
    match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
      assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
    induction args as [|u us IH]; [reflexivity|].
    cbn [p1_ev_list]. rewrite <- IH. reflexivity.
  Qed.

  (* ---------------- part (1) ---------------- *)

  Lemma p1_core : forall t : tm, forall c s rho rho',
    SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G K Obj
      (fun t => forall c s rho rho',
         SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t)
      _ _ _ _ _ _ _).
    - (* var *)
      intros x c s rho rho' Hs Hv. exists (rho x), (rho' x).
      split; [reflexivity|]. split; [reflexivity|]. exact (Hv x s Hs).
    - (* sym *)
      intros f args HF c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sym_iff in Hs as [ss [Hl Hargs]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hl.
      rewrite sym_lk, p1_dcp_sig in Hl.
      destruct (key_lookup Sym_eq_dec f
        (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts T'))))
        as [[tys ty]|] eqn:Ef; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      assert (Gq : forall args', Forall (fun t => forall c s rho rho',
                 SO c t = Some s -> VS c rho rho' -> HOLDS s rho rho' t t) args' ->
               forall tys', Forall2 (fun u s0 => KSP (Spec.base_decide_free.kb_syms th) c u = Some s0)
                 args' (map inl tys') ->
               exists ws ws', p1_ev_list rho args' = Some ws /\ p1_ev_list rho' args' = Some ws'
                 /\ Forall2 (fun w s0 => TSO [] w = Some s0) ws (map inl tys')
                 /\ Forall2 (fun w s0 => TSO [] w = Some s0) ws' (map inl tys')
                 /\ TPA [] ws ws').
      { induction args' as [|u us IH]; intros HF' tys' H2.
        - destruct tys'; [|inversion H2]. exists [], [].
          split; [reflexivity|]. split; [reflexivity|]. split; [constructor|].
          split; [constructor|]. apply Spec.base_decide_sound.pa_nil.
        - destruct tys' as [|ty0 tys']; [inversion H2|].
          inversion H2 as [|u0 s0 us0 ss0 Hu Hus]; subst.
          inversion HF' as [|u1 us1 Hu' Hus']; subst.
          destruct (Hu' c (inl ty0) rho rho' Hu Hv) as [v0 [v0' [E1 [E2 Sv]]]].
          destruct v0 as [?|w]; [destruct Sv|]. destruct v0' as [?|w']; [destruct Sv|].
          destruct Sv as [Sw [Sw' Pw]].
          destruct (IH Hus' tys' Hus) as [ws [ws' [F1 [F2 [F3 [F4 F5]]]]]].
          exists (w :: ws), (w' :: ws').
          cbn [p1_ev_list]. rewrite E1, E2, F1, F2.
          split; [reflexivity|]. split; [reflexivity|].
          split; [constructor; [exact Sw|exact F3]|].
          split; [constructor; [exact Sw'|exact F4]|].
          apply Spec.base_decide_sound.pa_cons; [exact Pw|exact F5]. }
      destruct (Gq args HF tys Hargs) as [ws [ws' [F1 [F2 [F3 [F4 F5]]]]]].
      assert (Tl : Spec.base_decide_cong.sym_lookup Ty Empty_set Sym Empty_set
          Empty_set Empty_set (talg_gen Sk' Att') Obj Ty_eq_dec Sym_eq_dec
          Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
          Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att'_eq_dec Sk'_eq_dec)
          Obj_eq_dec (h_sym Ty Sym Empty_set Empty_set Empty_set (talg_gen Sk' Att') Obj f)
          (Spec.base_decide_free.kb_syms TTH) = Some (map inl tys, inl ty)).
      { cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory]. rewrite sym_lk, p1_tc_sig, Ef. reflexivity. }
      assert (T1 : TSO [] (t_sym f ws) = Some (inl ty)).
      { unfold Spec.base_decide_sound.sort_of. apply ks_sym_iff.
        exists (map inl tys). split; [exact Tl|exact F3]. }
      assert (T2 : TSO [] (t_sym f ws') = Some (inl ty)).
      { unfold Spec.base_decide_sound.sort_of. apply ks_sym_iff.
        exists (map inl tys). split; [exact Tl|exact F4]. }
      exists (inr (t_sym f ws)), (inr (t_sym f ws')).
      rewrite !p1_ev_sym, F1, F2.
      split; [reflexivity|]. split; [reflexivity|].
      cbn. unfold ims_talg_sort, ims_talg_provable.
      split; [exact T1|]. split; [exact T2|].
      eapply Spec.base_decide_sound.pv_sym; [exact p1_tctx_nil|exact F5|exact T1|exact T2].
    - (* att *)
      intros a u IH c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_att_inv in Hs as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hl.
      rewrite att_lk, p1_dcp_atts in Hl.
      destruct (key_lookup Att_eq_dec a (sch_atts (inst_sch P)))
        as [[en ty]|] eqn:Ea; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH c (inr en) rho rho' Hu Hv) as [v0 [v0' [E1 [E2 Sv]]]].
      destruct v0 as [x|?]; [|destruct Sv]. destruct v0' as [y|?]; [|destruct Sv].
      destruct Sv as [Hx <-].
      destruct (Hatt a en ty x Ea Hx) as [w [Hw Tw]].
      exists (inr w), (inr w). cbn [rsh_ev]. rewrite E1, E2, Hw.
      split; [reflexivity|]. split; [reflexivity|]. exact (p1_same_ty w ty Tw).
    - (* fk *)
      intros k u IH c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_fk_inv in Hs as [s0 [Hl Hu]].
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hl.
      rewrite fk_lk, p1_dcp_fks in Hl.
      destruct (key_lookup Fk_eq_dec k (sch_fks (inst_sch P)))
        as [[e1 e2]|] eqn:Ek; [|discriminate].
      cbn in Hl. injection Hl as <- <-.
      destruct (IH c (inr e1) rho rho' Hu Hv) as [v0 [v0' [E1 [E2 Sv]]]].
      destruct v0 as [x|?]; [|destruct Sv]. destruct v0' as [y|?]; [|destruct Sv].
      destruct Sv as [Hx <-].
      destruct (Hfk k e1 e2 x Ek Hx) as [y [Hy Cy]].
      exists (inl y), (inl y). cbn [rsh_ev]. rewrite E1, E2, Hy.
      split; [reflexivity|]. split; [reflexivity|]. cbn. split; [exact Cy|reflexivity].
    - (* gen *)
      intros g c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_gen_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hs.
      rewrite gen_lk, p1_dcp_gens in Hs.
      destruct (key_lookup G_eq_dec g (inst_gens P)) as [en|] eqn:Eg; [|discriminate].
      cbn in Hs. injection Hs as <-.
      destruct (Hgen g en Eg) as [x [Hx Cx]].
      exists (inl x), (inl x). cbn [rsh_ev]. rewrite Hx.
      split; [reflexivity|]. split; [reflexivity|]. cbn. split; [exact Cx|reflexivity].
    - (* sk *)
      intros g c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_sk_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hs.
      rewrite sk_lk, p1_dcp_sks in Hs.
      destruct (key_lookup K_eq_dec g (inst_sks P)) as [ty|] eqn:Ey; [|discriminate].
      cbn in Hs. injection Hs as <-.
      destruct (Hsk g ty Ey) as [w [Hw Tw]].
      exists (inr w), (inr w). cbn [rsh_ev]. rewrite Hw.
      split; [reflexivity|]. split; [reflexivity|]. exact (p1_same_ty w ty Tw).
    - (* obj *)
      intros o ty c s rho rho' Hs Hv.
      unfold Spec.base_decide_sound.sort_of in Hs. apply ks_obj_iff in Hs.
      cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
        col_to_kb] in Hs.
      apply obj_lk_some in Hs as [E Hin]. injection E as ->.
      assert (Ts : TSO [] (t_obj o ty) = Some (inl ty)).
      { unfold Spec.base_decide_sound.sort_of. apply ks_obj_iff.
        cbn [Spec.base_decide_free.kb_syms Spec.base_saturate_correct.col_theory
          col_to_kb ims_talg_theory].
        apply obj_lk_in. apply p1_tc_objs, p1_objs_dcp. exact Hin. }
      exists (inr (t_obj o ty)), (inr (t_obj o ty)).
      split; [reflexivity|]. split; [reflexivity|].
      exact (p1_same_ty _ ty Ts).
  Qed.

End P1Core.
