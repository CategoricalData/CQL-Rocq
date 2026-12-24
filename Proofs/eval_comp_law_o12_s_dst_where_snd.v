(* Helper for step ecl_o12_dst_where of eval-comp-law:
   soundness of `provable` in a typed model, as ecl_o12c_sound of
   eval_comp_law_s_o12_closed_sound.v, but the equations of the theory
   need only hold where both sides are well sorted in a declared
   context (the pv_ax premises). Proof copied from ecl_o12c_sound. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_free.
From CqlCoq Require Import Spec.base_decide_cong Spec.base_decide_sound.
From CqlCoq Require Proofs.base_term Proofs.base_decide_sound.

Section DwSound.
  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gend : forall x y : Gen, {x = y} + {x <> y}.
  Variable Skd  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Ty + En)%type.
  Local Abbreviation hd := (head Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctx := (dp_ctx V Ty En).
  Local Abbreviation theory := (kb_theory V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation lookup := (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).
  Local Abbreviation ksort := (kb_sort Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation clookup := (ctx_lookup V Ty En Vd).
  Local Abbreviation pv := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation subst := (@tm_subst V Ty Sym Fk Att Gen Sk Obj).

  Variable M : Type.
  Variable W : srt -> M -> Prop.
  Variable msym : Sym -> list M -> M.
  Variable mfk : Fk -> M -> M.
  Variable matt : Att -> M -> M.
  Variable mgen : Gen -> M.
  Variable msk : Sk -> M.
  Variable mobj : Obj -> Ty -> M.

  Definition ecl_o12_dw_c_sem (env : V -> M) : tm -> M :=
    term_fold env mobj msym mfk matt mgen msk.

  Definition ecl_o12_dw_c_env_ok (c : ctx) (env : V -> M) : Prop :=
    forall x s, clookup x c = Some s -> W s (env x).

  Lemma ecl_o12_dw_c_srt_eqb_true : forall a b : srt, srt_eqb Tyd End a b = true -> a = b.
  Proof.
    intros [a|a] [b|b]; cbn; try (destruct (Tyd a b)); try (destruct (End a b));
      intro H; congruence.
  Qed.

  Lemma ecl_o12_dw_c_sem_sym : forall env f args,
    ecl_o12_dw_c_sem env (t_sym V Ty Sym Fk Att Gen Sk Obj f args)
    = msym f (map (ecl_o12_dw_c_sem env) args).
  Proof. reflexivity. Qed.

  (* Well-sorted terms have well-sorted values. *)
  Section Typing.
    Variable syms : list (hd * (list srt * srt)).
    Hypothesis Hsym : forall f ss r ms, lookup (h_sym Ty Sym Fk Att Gen Sk Obj f) syms = Some (ss, r) ->
      Forall2 W ss ms -> W r (msym f ms).
    Hypothesis Hfk : forall k s r m, lookup (h_fk Ty Sym Fk Att Gen Sk Obj k) syms = Some ([s], r) ->
      W s m -> W r (mfk k m).
    Hypothesis Hatt : forall a s r m, lookup (h_att Ty Sym Fk Att Gen Sk Obj a) syms = Some ([s], r) ->
      W s m -> W r (matt a m).
    Hypothesis Hgen : forall g r, lookup (h_gen Ty Sym Fk Att Gen Sk Obj g) syms = Some ([], r) ->
      W r (mgen g).
    Hypothesis Hsk : forall g r, lookup (h_sk Ty Sym Fk Att Gen Sk Obj g) syms = Some ([], r) ->
      W r (msk g).
    Hypothesis Hobj : forall o ty r, lookup (h_obj Ty Sym Fk Att Gen Sk Obj o ty) syms = Some ([], r) ->
      W r (mobj o ty).

    Lemma ecl_o12_dw_c_typed : forall c env, ecl_o12_dw_c_env_ok c env ->
      forall t s, ksort syms c t = Some s -> W s (ecl_o12_dw_c_sem env t).
    Proof.
      intros c env Henv.
      refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
        (fun t => forall s, ksort syms c t = Some s -> W s (ecl_o12_dw_c_sem env t))
        _ _ _ _ _ _ _).
      - intros x s H. exact (Henv x s H).
      - intros f args HF s H. cbn [kb_sort] in H. rewrite ecl_o12_dw_c_sem_sym.
        destruct (lookup (h_sym Ty Sym Fk Att Gen Sk Obj f) syms) as [[ss r]|] eqn:E;
          [|discriminate].
        match type of H with (if ?b then _ else _) = _ => destruct b eqn:Eb end;
          [|discriminate].
        injection H as <-.
        apply (Hsym f ss r _ E). clear E.
        revert ss Eb. induction HF as [|u args Hu HF IH]; intros [|s0 ss] H.
        + constructor.
        + discriminate.
        + discriminate.
        + cbn. destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
          destruct (srt_eqb Tyd End s0 s') eqn:Es; [|discriminate]. cbn in H.
          apply ecl_o12_dw_c_srt_eqb_true in Es. subst s'.
          constructor; [exact (Hu s0 eq_refl)| exact (IH ss H)].
      - intros a u IH s H. cbn [kb_sort] in H.
        destruct (lookup (h_att Ty Sym Fk Att Gen Sk Obj a) syms) as [[[|s0 [|s1 ss]] r]|] eqn:E;
          try discriminate.
        destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
        destruct (srt_eqb Tyd End s0 s') eqn:Es; [|discriminate].
        apply ecl_o12_dw_c_srt_eqb_true in Es. subst s'. injection H as <-.
        exact (Hatt a s0 r _ E (IH s0 eq_refl)).
      - intros k u IH s H. cbn [kb_sort] in H.
        destruct (lookup (h_fk Ty Sym Fk Att Gen Sk Obj k) syms) as [[[|s0 [|s1 ss]] r]|] eqn:E;
          try discriminate.
        destruct (ksort syms c u) as [s'|] eqn:Eu; [|discriminate].
        destruct (srt_eqb Tyd End s0 s') eqn:Es; [|discriminate].
        apply ecl_o12_dw_c_srt_eqb_true in Es. subst s'. injection H as <-.
        exact (Hfk k s0 r _ E (IH s0 eq_refl)).
      - intros g s H. cbn [kb_sort] in H.
        destruct (lookup (h_gen Ty Sym Fk Att Gen Sk Obj g) syms) as [[[|s0 ss] r]|] eqn:E;
          try discriminate. injection H as <-. exact (Hgen g r E).
      - intros g s H. cbn [kb_sort] in H.
        destruct (lookup (h_sk Ty Sym Fk Att Gen Sk Obj g) syms) as [[[|s0 ss] r]|] eqn:E;
          try discriminate. injection H as <-. exact (Hsk g r E).
      - intros o ty s H. cbn [kb_sort] in H.
        destruct (lookup (h_obj Ty Sym Fk Att Gen Sk Obj o ty) syms) as [[[|s0 ss] r]|] eqn:E;
          try discriminate. injection H as <-. exact (Hobj o ty r E).
    Qed.
  End Typing.

  Lemma ecl_o12_dw_c_subst_sym : forall (sigma : V -> tm) f (args : list tm),
    subst sigma (t_sym V Ty Sym Fk Att Gen Sk Obj f args)
    = t_sym V Ty Sym Fk Att Gen Sk Obj f (map (subst sigma) args).
  Proof.
    intros sigma f args. cbn [tm_subst]. f_equal.
  Qed.

  Lemma ecl_o12_dw_c_sem_subst : forall env (sigma : V -> tm) (t : tm),
    ecl_o12_dw_c_sem env (subst sigma t)
    = ecl_o12_dw_c_sem (fun x => ecl_o12_dw_c_sem env (sigma x)) t.
  Proof.
    intros env sigma.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => ecl_o12_dw_c_sem env (subst sigma t)
                = ecl_o12_dw_c_sem (fun x => ecl_o12_dw_c_sem env (sigma x)) t)
      _ _ _ _ _ _ _).
    - intros v. reflexivity.
    - intros f args HF.
      rewrite ecl_o12_dw_c_subst_sym.
      rewrite !ecl_o12_dw_c_sem_sym. f_equal.
      rewrite map_map. apply map_ext_in. intros a Ha. rewrite Forall_forall in HF. exact (HF a Ha).
    - intros a u IH. cbn [tm_subst]. unfold ecl_o12_dw_c_sem in *. cbn [term_fold]. rewrite IH. reflexivity.
    - intros k u IH. cbn [tm_subst]. unfold ecl_o12_dw_c_sem in *. cbn [term_fold]. rewrite IH. reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
    - intros; reflexivity.
  Qed.

  (* Soundness. *)
  Section Soundness.
    Variable th : theory.
    Hypothesis Hsym : forall f ss r ms, lookup (h_sym Ty Sym Fk Att Gen Sk Obj f) (kb_syms th) = Some (ss, r) ->
      Forall2 W ss ms -> W r (msym f ms).
    Hypothesis Hfk : forall k s r m, lookup (h_fk Ty Sym Fk Att Gen Sk Obj k) (kb_syms th) = Some ([s], r) ->
      W s m -> W r (mfk k m).
    Hypothesis Hatt : forall a s r m, lookup (h_att Ty Sym Fk Att Gen Sk Obj a) (kb_syms th) = Some ([s], r) ->
      W s m -> W r (matt a m).
    Hypothesis Hgen : forall g r, lookup (h_gen Ty Sym Fk Att Gen Sk Obj g) (kb_syms th) = Some ([], r) ->
      W r (mgen g).
    Hypothesis Hsk : forall g r, lookup (h_sk Ty Sym Fk Att Gen Sk Obj g) (kb_syms th) = Some ([], r) ->
      W r (msk g).
    Hypothesis Hobj : forall o ty r, lookup (h_obj Ty Sym Fk Att Gen Sk Obj o ty) (kb_syms th) = Some ([], r) ->
      W r (mobj o ty).
    Hypothesis Heqs : forall c l r s, In (c, l, r) (kb_eqs th) ->
      ctx_declared th c ->
      ksort (kb_syms th) c l = Some s -> ksort (kb_syms th) c r = Some s ->
      forall env, ecl_o12_dw_c_env_ok c env -> ecl_o12_dw_c_sem env l = ecl_o12_dw_c_sem env r.

    Theorem ecl_o12_dw_c_sound : forall c (t u : tm), pv th c t u ->
      forall env, ecl_o12_dw_c_env_ok c env -> ecl_o12_dw_c_sem env t = ecl_o12_dw_c_sem env u.
    Proof.
      intros c t u H.
      induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2 | c l r s Hin Hd Hl Hr
                     | c f ts us s Hd _ IH Hl Hr | c a u u' s _ IH Hl Hr | c k u u' s _ IH Hl Hr
                     | gamma theta t t' sigma _ IH Hd Hm | c | c t u ts us _ IH _ IH0]
        using Proofs.base_decide_sound.pv_mut
        with (P0 := fun c ts us _ => forall env, ecl_o12_dw_c_env_ok c env ->
                      map (ecl_o12_dw_c_sem env) ts = map (ecl_o12_dw_c_sem env) us).
      - intros env _. reflexivity.
      - intros env He. symmetry. apply IH, He.
      - intros env He. etransitivity; [apply IH1, He | apply IH2, He].
      - intros env He. exact (Heqs c l r s Hin Hd Hl Hr env He).
      - intros env He. rewrite !ecl_o12_dw_c_sem_sym. rewrite (IH env He). reflexivity.
      - intros env He. unfold ecl_o12_dw_c_sem in *. cbn [term_fold map]. rewrite (IH env He). reflexivity.
      - intros env He. unfold ecl_o12_dw_c_sem in *. cbn [term_fold map]. rewrite (IH env He). reflexivity.
      - intros env He. rewrite !ecl_o12_dw_c_sem_subst. apply IH.
        intros x s Hx. apply (ecl_o12_dw_c_typed (kb_syms th) Hsym Hfk Hatt Hgen Hsk Hobj gamma env He).
        exact (Hm x s Hx).
      - intros env _. reflexivity.
      - intros env He. unfold ecl_o12_dw_c_sem in *. cbn [term_fold map]. rewrite (IH env He), (IH0 env He). reflexivity.
    Qed.
  End Soundness.
End DwSound.

Print Assumptions ecl_o12_dw_c_sound.
