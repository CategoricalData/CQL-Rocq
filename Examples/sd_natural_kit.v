(* Shared helpers for the examples of piece string_dec-natural. Not an example by itself; the other sd_natural_*.v files
   import it. Nothing here is used by the spec;
   nothing here is trusted by it.

   Contents
   1. Deciders of equality of instance presentations (tf_comp needs one
      on the middle presentation): ipg_dec over any generator and
      labelled-null types with deciders, in CQL's string encoding.
   2. The parts of the two squares in the string encoding:
        dtr     Spec.delta_trans.delta_trans
        sttD    Spec.sigma_trans.sigma_trans on delta presentations
        comp*   Spec.base_transform_id_comp.tf_comp with ipg_dec
        jsat0   Spec.base_saturate.saturate_inst (unguarded, as the
                counit square's hypotheses use it), jtalg0 talg_of.
   3. prov_same_b / prov_same_by_auto: a computed boolean (same source
      and target by ipg_dec; for every declared generator and labelled
      null of the source both images exist, `auto` built on the target's
      collage answers "equal", and both images have one sort there)
      implies Spec.sd_natural.tf_prov_same. Soundness comes from
      Proofs.base_decide_auto.auto_decider_right_proof.
   4. unit_sq / counit_sq: run a square, report its pieces as text
      (unit_report, counit_report); unit_sq_b / counit_sq_b, booleans,
      and unit_square_by_auto / counit_square_by_auto: a true boolean
      implies the conclusion of sd_unit_natural / sd_counit_natural for
      those inputs (with the deciders of presentations set to ipg_dec).
   5. Hypothesis helpers: auto_sdn_right (any `auto` decider meets
      sdn_decider_right), tactics for sdn_mapping_ok, sdn_mapping_respects,
      sdn_inst_on, and booleans + lemmas for the parts of sdn_tf_valid
      (total, sorts, respects); tm_names_in by a tactic.
   6. The composite transforms of a square printed in the transform
      lines of the comparison format. *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_decide_auto Spec.base_decide_sound
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_transform Spec.base_transform_id_comp Spec.base_transform_check
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.delta_inst Spec.sigma_tables Spec.sigma_trans
  Spec.delta_trans Spec.sd_unit Spec.sd_counit Spec.sd_natural
  Proofs.base_decide_auto Proofs.base_term
  Proofs.base_schema_check Proofs.base_mapping_check Proofs.base_instance_check.
From CqlCoq Require Export Examples.sd_valid_ukit Examples.sigma_functor_kit.
From CqlCoq Require Examples.sd_counit_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. Deciders of presentations.                                       *)
(* ------------------------------------------------------------------ *)

Section IpDec.
  Variables Gen Sk : Type.
  Variable dG : forall x y : Gen, {x = y} + {x <> y}.
  Variable dS : forall x y : Sk, {x = y} + {x <> y}.

  Definition gp_dec : forall x y : Gen * string, {x = y} + {x <> y}.
  Proof. intros [a b] [c d]. destruct (dG a c); [|right; congruence].
    destruct (string_dec b d); [left; congruence | right; congruence]. Defined.
  Definition sp_dec : forall x y : Sk * string, {x = y} + {x <> y}.
  Proof. intros [a b] [c d]. destruct (dS a c); [|right; congruence].
    destruct (string_dec b d); [left; congruence | right; congruence]. Defined.
  Definition gtm_dec :
    forall t u : term string string string K K Gen Sk string, {t = u} + {t <> u} :=
    fterm_dec string_dec string_dec string_dec pair_dec pair_dec dG dS string_dec.
  Definition gie_dec :
    forall x y : inst_eq string string string K K Gen Sk string, {x = y} + {x <> y}.
  Proof. intros [a b] [c d]. destruct (gtm_dec a c); [|right; congruence].
    destruct (gtm_dec b d); [left; congruence | right; congruence]. Defined.
  Definition ipg_dec :
    forall x y : inst_pres string string string string K K Gen Sk string,
      {x = y} + {x <> y}.
  Proof. intros [a b c d] [a' b' c' d'].
    destruct (fsch_dec a a'); [|right; congruence].
    destruct (list_eq_dec gp_dec b b'); [|right; congruence].
    destruct (list_eq_dec sp_dec c c'); [|right; congruence].
    destruct (list_eq_dec gie_dec d d'); [left; congruence | right; congruence].
  Defined.
End IpDec.

Arguments ipg_dec {Gen Sk} dG dS x y.

Definition ipS_dec := ipg_dec string_dec string_dec.                  (* gens, nulls: string *)
Definition ipD_dec := ipg_dec udrow utg2.             (* delta_row string, talg_gen string K *)

(* ------------------------------------------------------------------ *)
(* 2. The parts, in the string encoding.                               *)
(* ------------------------------------------------------------------ *)

Abbreviation DTO := (delta_trans_out string string string string K K string string K string).
Abbreviation DTF := (transform string string string string K K DROW TG2 DROW TG2 string).
Abbreviation STOD := (sigma_trans_out string string string string K K DROW TG2 DROW TG2 string).
Abbreviation KDEC := Examples.sd_counit_kit.DEC3.
Abbreviation SCO := Examples.sd_counit_kit.SCO.
(* unit composites: I1 -> delta(sigma(I2)) *)
Abbreviation UCT := (transform string string string string K K string string DROW TG2 string).
(* counit composites: sigma(delta(J1)) -> J2 *)
Abbreviation KCT := (transform string string string string K K DROW TG2 string string string).

Definition dtr (M : MAP) (h : TF) (JT1 : TB2) (JA1 : TA2) (JT2 : TB2) (JA2 : TA2) :=
  delta_trans string string string string K K string K K string string string string string
    string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec M h JT1 JA1 JT2 JA2.

Definition sttD (o1 : diverge_opts) (d1 : KDEC) (f1 : nat)
    (o2 : diverge_opts) (d2 : KDEC) (f2 : nat) (M : MAP) (h : DTF) :=
  sigma_trans string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec pair_dec pair_dec
    udrow utg2 udrow utg2 string_dec o1 d1 f1 o2 d2 f2 M h.

Definition jsat0 (d : DEC2) (fuel : nat) (J : IP) :=
  saturate_inst string_dec pair_dec string_dec d fuel J.
Definition jtalg0 (J : IP) (JT : TB2) :=
  talg_of string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec (inst_sch J) (inst_collage J) JT.

Definition sdcK (o : diverge_opts) (d : KDEC) (fuel : nat) (M : MAP) (J : IP)
    (JT : TB2) (JA : TA2) := Examples.sd_counit_kit.sdc o d fuel M J JT JA.

(* ------------------------------------------------------------------ *)
(* 3. tf_prov_same from `auto`.                                        *)
(* ------------------------------------------------------------------ *)

Section ProvSame.
  Variables Gen1 Sk1 Gen2 Sk2 : Type.
  Variable dG1 : forall x y : Gen1, {x = y} + {x <> y}.
  Variable dS1 : forall x y : Sk1, {x = y} + {x <> y}.
  Variable dG2 : forall x y : Gen2, {x = y} + {x <> y}.
  Variable dS2 : forall x y : Sk2, {x = y} + {x <> y}.

  Local Abbreviation T := (transform string string string string K K Gen1 Sk1 Gen2 Sk2 string).
  Local Abbreviation tm2 := (term string string string K K Gen2 Sk2 string).
  Local Abbreviation qf := (question_fn string string string string K K Gen2 Sk2 string).

  Definition th_of (P : inst_pres string string string string K K Gen2 Sk2 string) :=
    col_to_kb (inst_collage P).

  Definition sort2 P (t : tm2) :=
    sort_of string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec (th_of P) [] t.

  Definition eq_ok (P : inst_pres string string string string K K Gen2 Sk2 string)
      (q : qf) (v v' : tm2) : bool :=
    match q [] v v' with
    | d_equal => srt_eqb string_dec string_dec (sort2 P v) (sort2 P v')
    | _ => false
    end.

  Definition imgs_ok {X : Type} (P : inst_pres string string string string K K Gen2 Sk2 string)
      (q : qf) (a b : option tm2) : bool :=
    match a, b with
    | Some v, Some v' => eq_ok P q v v'
    | _, _ => false
    end.

  Definition prov_same_b (fuel : nat) (A B : T) : bool :=
    (if ipg_dec dG1 dS1 (tf_src A) (tf_src B) then true else false) &&
    (if ipg_dec dG2 dS2 (tf_dst A) (tf_dst B) then true else false) &&
    match auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)) with
    | built_refused _ => false
    | built_ok q =>
        forallb (fun p => imgs_ok (X := unit) (tf_dst A) q
                   (tf_gen_img dG1 A (fst p)) (tf_gen_img dG1 B (fst p)))
          (inst_gens (tf_src A)) &&
        forallb (fun p => imgs_ok (X := unit) (tf_dst A) q
                   (tf_sk_img dS1 A (fst p)) (tf_sk_img dS1 B (fst p)))
          (inst_sks (tf_src A))
    end.

  Lemma eq_ok_provable : forall fuel P q v v',
    auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of P) = built_ok q ->
    eq_ok P q v v' = true ->
    pres_provable string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec P v v'.
  Proof.
    intros fuel P q v v' Hb H. unfold eq_ok in H.
    destruct (q [] v v') eqn:Hq; try discriminate.
    apply srt_eqb_some in H. destruct H as [s [Hl Hr]].
    pose proof (auto_decider_right_proof string string string string K K Gen2 Sk2 string
                  string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of P) q Hb) as Hright.
    unfold pres_provable, col_theory.
    apply (proj1 (Hright [] v v' (conj (fun x s' (Hin' : In (x, s') []) => match Hin' with end)
                                    (ex_intro _ s (conj Hl Hr))))).
    exact Hq.
  Qed.

  Lemma prov_same_by_auto : forall fuel A B,
    prov_same_b fuel A B = true ->
    tf_prov_same string_dec string_dec string_dec pair_dec pair_dec dG1 dS1 dG2 dS2 string_dec string_dec A B.
  Proof.
    intros fuel A B H. unfold prov_same_b in H.
    destruct (ipg_dec dG1 dS1 (tf_src A) (tf_src B)) as [Es|]; [|discriminate].
    destruct (ipg_dec dG2 dS2 (tf_dst A) (tf_dst B)) as [Ed|]; [|discriminate].
    simpl in H.
    destruct (auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)))
      as [q|why] eqn:Hb; [|discriminate].
    apply andb_true_iff in H. destruct H as [Hg Hs].
    rewrite forallb_forall in Hg, Hs.
    split; [exact Es|]. split; [exact Ed|]. split.
    - intros g [e Hin]. specialize (Hg (g, e) Hin). simpl in Hg.
      unfold imgs_ok in Hg.
      destruct (tf_gen_img dG1 A g) as [v|]; [|discriminate].
      destruct (tf_gen_img dG1 B g) as [v'|]; [|discriminate].
      exists v, v'. split; [reflexivity|]. split; [reflexivity|].
      exact (eq_ok_provable fuel (tf_dst A) q v v' Hb Hg).
    - intros s [e Hin]. specialize (Hs (s, e) Hin). simpl in Hs.
      unfold imgs_ok in Hs.
      destruct (tf_sk_img dS1 A s) as [v|]; [|discriminate].
      destruct (tf_sk_img dS1 B s) as [v'|]; [|discriminate].
      exists v, v'. split; [reflexivity|]. split; [reflexivity|].
      exact (eq_ok_provable fuel (tf_dst A) q v v' Hb Hs).
  Qed.

  (* Per generator / null: which ones fail (for reports). *)
  Definition bad_gens (fuel : nat) (A B : T) : list Gen1 :=
    let _ := (dG1, dS1, dG2, dS2) in
    match auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)) with
    | built_refused _ => map fst (inst_gens (tf_src A))
    | built_ok q =>
        map fst (filter (fun p => negb (imgs_ok (X := unit) (tf_dst A) q
                   (tf_gen_img dG1 A (fst p)) (tf_gen_img dG1 B (fst p))))
          (inst_gens (tf_src A)))
    end.
  Definition bad_sks (fuel : nat) (A B : T) : list Sk1 :=
    let _ := (dG1, dS1, dG2, dS2) in
    match auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)) with
    | built_refused _ => map fst (inst_sks (tf_src A))
    | built_ok q =>
        map fst (filter (fun p => negb (imgs_ok (X := unit) (tf_dst A) q
                   (tf_sk_img dS1 A (fst p)) (tf_sk_img dS1 B (fst p))))
          (inst_sks (tf_src A)))
    end.

  (* "not equal" answered by auto for some declared generator: then
     tf_prov_same fails (refutation, from the same soundness). *)
  Definition ne_gen_b (fuel : nat) (A B : T) : bool :=
    let _ := (dG1, dS1, dG2, dS2) in
    match auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)) with
    | built_refused _ => false
    | built_ok q =>
        existsb (fun p =>
          match tf_gen_img dG1 A (fst p), tf_gen_img dG1 B (fst p) with
          | Some v, Some v' =>
              match q [] v v' with
              | d_not_equal => srt_eqb string_dec string_dec (sort2 (tf_dst A) v) (sort2 (tf_dst A) v')
              | _ => false
              end
          | _, _ => false
          end) (inst_gens (tf_src A))
    end.

  Lemma not_prov_same_by_auto : forall fuel A B,
    ne_gen_b fuel A B = true ->
    ~ tf_prov_same string_dec string_dec string_dec pair_dec pair_dec dG1 dS1 dG2 dS2 string_dec string_dec A B.
  Proof.
    intros fuel A B H [_ [_ [Hg _]]]. unfold ne_gen_b in H.
    destruct (auto_decider string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)))
      as [q|why] eqn:Hb; [|discriminate].
    apply existsb_exists in H. destruct H as [[g e] [Hin H]]. simpl in H.
    destruct (Hg g (ex_intro _ e Hin)) as [v [v' [Ha [Hb' Hp]]]].
    rewrite Ha, Hb' in H.
    destruct (q [] v v') eqn:Hq; try discriminate.
    apply srt_eqb_some in H. destruct H as [s [Hl Hr]].
    pose proof (auto_decider_right_proof string string string string K K Gen2 Sk2 string
                  string_dec string_dec string_dec pair_dec pair_dec dG2 dS2 string_dec string_dec fuel (th_of (tf_dst A)) q Hb) as Hright.
    exact (proj2 (Hright [] v v' (conj (fun x s' (Hin' : In (x, s') []) => match Hin' with end)
                                    (ex_intro _ s (conj Hl Hr)))) Hq Hp).
  Qed.
End ProvSame.

Arguments prov_same_b {Gen1 Sk1 Gen2 Sk2} dG1 dS1 dG2 dS2 fuel A B.
Arguments prov_same_by_auto {Gen1 Sk1 Gen2 Sk2} dG1 dS1 dG2 dS2 fuel A B _.
Arguments not_prov_same_by_auto {Gen1 Sk1 Gen2 Sk2} dG1 dS1 dG2 dS2 fuel A B _.
Arguments bad_gens {Gen1 Sk1 Gen2 Sk2} dG1 dS1 dG2 dS2 fuel A B.
Arguments bad_sks {Gen1 Sk1 Gen2 Sk2} dG1 dS1 dG2 dS2 fuel A B.
Arguments ne_gen_b {Gen1 Sk1 Gen2 Sk2} dG1 dS1 dG2 dS2 fuel A B.

(* ------------------------------------------------------------------ *)
(* 4. The squares.                                                     *)
(* ------------------------------------------------------------------ *)

Definition compU1 (u : UTF) (d : DTF) := tf_comp string_dec string_dec udrow utg2 ipD_dec u d.
Definition compU2 (h : TF) (u : UTF) := tf_comp string_dec string_dec string_dec string_dec ipS_dec h u.
Definition compK1 (s : DTF) (k : KCT) := tf_comp udrow utg2 udrow utg2 ipD_dec s k.
Definition compK2 (k : KCT) (h : TF) := tf_comp udrow utg2 string_dec string_dec ipS_dec k h.

Definition ce_str {A B C D : Type} (e : tc_error A B C D) : string :=
  match e with
  | tce_mismatch => "tce_mismatch (middle presentations differ)"
  | tce_no_image _ => "tce_no_image"
  | tce_bad_image _ _ => "tce_bad_image"
  end.

(* The unit square on (o1,d1,f1), (o2,d2,f2), M, h. *)
Inductive usq_res :=
| usq_vacuous (why : string)                  (* a hypothesis run did not finish *)
| usq_fail (why : string)                     (* the conclusion fails at an existence *)
| usq_done (c1 c2 : UCT).

Definition unit_sq (o1 : diverge_opts) (d1 : DEC2) (f1 : nat)
    (o2 : diverge_opts) (d2 : DEC2) (f2 : nat) (M : MAP) (h : TF) : usq_res :=
  match sdu o1 d1 f1 M (tf_src h), sdu o2 d2 f2 M (tf_dst h),
        stt o1 d1 f1 o2 d2 f2 M h with
  | sdu_ok u1, sdu_ok u2, str_ok s =>
      match dtr M (sto_trans s)
              (sgt_out_tables (sto_src s)) (sgt_out_talg (sto_src s))
              (sgt_out_tables (sto_dst s)) (sgt_out_talg (sto_dst s)) with
      | dtr_stop _ => usq_fail "delta_trans of sigma(h) stopped"
      | dtr_ok dh =>
          match compU1 (sdu_out_trans u1) (dto_trans dh),
                compU2 h (sdu_out_trans u2) with
          | inl c1, inl c2 => usq_done c1 c2
          | inr e, _ => usq_fail ("u1 ; dh: " ++ ce_str e)
          | _, inr e => usq_fail ("h ; u2: " ++ ce_str e)
          end
      end
  | sdu_stop _, _, _ => usq_vacuous "unit of I1 stopped"
  | _, sdu_stop _, _ => usq_vacuous "unit of I2 stopped"
  | _, _, _ => usq_vacuous "sigma(h) stopped"
  end.

Definition unit_sq_b (fuel : nat) o1 d1 f1 o2 d2 f2 M h : bool :=
  match unit_sq o1 d1 f1 o2 d2 f2 M h with
  | usq_vacuous _ => true
  | usq_fail _ => false
  | usq_done c1 c2 => prov_same_b string_dec string_dec udrow utg2 fuel c1 c2
  end.

Lemma unit_square_by_auto : forall fuel o1 d1 f1 o2 d2 f2 M h,
  unit_sq_b fuel o1 d1 f1 o2 d2 f2 M h = true ->
  forall u1 u2 s,
  sd_unit string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec o1 d1 f1 M (tf_src h)
    = sdu_ok u1 ->
  sd_unit string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec o2 d2 f2 M (tf_dst h)
    = sdu_ok u2 ->
  sigma_trans string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec
    o1 d1 f1 o2 d2 f2 M h = str_ok s ->
  exists dh c1 c2,
    delta_trans string string string string K K string K K string string string string string
      string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec
      M (sto_trans s)
      (sgt_out_tables (sto_src s)) (sgt_out_talg (sto_src s))
      (sgt_out_tables (sto_dst s)) (sgt_out_talg (sto_dst s)) = dtr_ok dh /\
    tf_comp string_dec string_dec (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec) ipD_dec
      (sdu_out_trans u1) (dto_trans dh) = inl c1 /\
    tf_comp string_dec string_dec string_dec string_dec ipS_dec h (sdu_out_trans u2) = inl c2 /\
    tf_prov_same string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec (delta_row_eq_dec string_dec)
      (talg_gen_eq_dec pair_dec string_dec) string_dec string_dec c1 c2.
Proof.
  intros fuel o1 d1 f1 o2 d2 f2 M h H u1 u2 s H1 H2 H3.
  unfold unit_sq_b, unit_sq, sdu, stt in H.
  rewrite H1, H2, H3 in H. unfold dtr in H.
  destruct (delta_trans string string string string K K string K K string string string string string
      string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec
      M (sto_trans s)
      (sgt_out_tables (sto_src s)) (sgt_out_talg (sto_src s))
      (sgt_out_tables (sto_dst s)) (sgt_out_talg (sto_dst s))) as [dh|w] eqn:Hd;
    [|discriminate].
  unfold compU1, compU2 in H.
  destruct (tf_comp string_dec string_dec udrow utg2 ipD_dec (sdu_out_trans u1) (dto_trans dh)) as [c1|e1] eqn:Hc1;
    [|discriminate].
  destruct (tf_comp string_dec string_dec string_dec string_dec ipS_dec h (sdu_out_trans u2)) as [c2|e2] eqn:Hc2;
    [|discriminate].
  exists dh, c1, c2. split; [reflexivity|]. split; [first [exact Hc1 | reflexivity]|]. split; [first [exact Hc2 | reflexivity]|].
  exact (prov_same_by_auto string_dec string_dec udrow utg2 fuel c1 c2 H).
Qed.

(* The counit square. *)
Inductive ksq_res :=
| ksq_vacuous (why : string)
| ksq_fail (why : string)
| ksq_nosigma (dh : DTO)          (* dh exists; sigma(dh) did not finish: rest vacuous *)
| ksq_done (dh : DTO) (c1 c2 : KCT).

Definition counit_sq (dJ1 : DEC2) (fJ1 : nat) (dJ2 : DEC2) (fJ2 : nat)
    (o1 : diverge_opts) (d1 : KDEC) (f1 : nat)
    (o2 : diverge_opts) (d2 : KDEC) (f2 : nat) (M : MAP) (h : TF) : ksq_res :=
  match jsat0 dJ1 fJ1 (tf_src h), jsat0 dJ2 fJ2 (tf_dst h) with
  | run_ok JT1, run_ok JT2 =>
      match jtalg0 (tf_src h) JT1, jtalg0 (tf_dst h) JT2 with
      | ta_ok JA1, ta_ok JA2 =>
          match sdcK o1 d1 f1 M (tf_src h) JT1 JA1, sdcK o2 d2 f2 M (tf_dst h) JT2 JA2 with
          | sdr_ok k1, sdr_ok k2 =>
              match dtr M h JT1 JA1 JT2 JA2 with
              | dtr_stop _ => ksq_fail "delta_trans of h stopped"
              | dtr_ok dh =>
                  match sttD o1 d1 f1 o2 d2 f2 M (dto_trans dh) with
                  | str_stop _ => ksq_nosigma dh
                  | str_ok s =>
                      match compK1 (sto_trans s) (sdo_trans k2), compK2 (sdo_trans k1) h with
                      | inl c1, inl c2 => ksq_done dh c1 c2
                      | inr e, _ => ksq_fail ("s ; k2: " ++ ce_str e)
                      | _, inr e => ksq_fail ("k1 ; h: " ++ ce_str e)
                      end
                  end
              end
          | _, _ => ksq_vacuous "a counit stopped"
          end
      | _, _ => ksq_vacuous "a type algebra stopped"
      end
  | _, _ => ksq_vacuous "a saturation stopped"
  end.

Definition counit_sq_b (fuel : nat) dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 M h : bool :=
  match counit_sq dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 M h with
  | ksq_vacuous _ => true
  | ksq_fail _ => false
  | ksq_nosigma _ => true
  | ksq_done _ c1 c2 => prov_same_b udrow utg2 string_dec string_dec fuel c1 c2
  end.

Lemma counit_square_by_auto : forall fuel dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 M h,
  counit_sq_b fuel dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 M h = true ->
  forall JT1 JA1 JT2 JA2 k1 k2,
  saturate_inst string_dec pair_dec string_dec dJ1 fJ1 (tf_src h) = run_ok JT1 ->
  talg_of string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec (inst_sch (tf_src h))
    (inst_collage (tf_src h)) JT1 = ta_ok JA1 ->
  saturate_inst string_dec pair_dec string_dec dJ2 fJ2 (tf_dst h) = run_ok JT2 ->
  talg_of string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec (inst_sch (tf_dst h))
    (inst_collage (tf_dst h)) JT2 = ta_ok JA2 ->
  sd_counit string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec
    o1 d1 f1 M (tf_src h) JT1 JA1 = sdr_ok k1 ->
  sd_counit string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec
    o2 d2 f2 M (tf_dst h) JT2 JA2 = sdr_ok k2 ->
  exists dh,
    delta_trans string string string string K K string K K string string string string string
      string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec
      M h JT1 JA1 JT2 JA2 = dtr_ok dh /\
    forall s,
      sigma_trans string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec pair_dec pair_dec
        (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec)
        (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec) string_dec
        o1 d1 f1 o2 d2 f2 M (dto_trans dh) = str_ok s ->
      exists c1 c2,
        tf_comp (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec)
          (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec) ipD_dec
          (sto_trans s) (sdo_trans k2) = inl c1 /\
        tf_comp (delta_row_eq_dec string_dec) (talg_gen_eq_dec pair_dec string_dec) string_dec string_dec ipS_dec
          (sdo_trans k1) h = inl c2 /\
        tf_prov_same string_dec string_dec string_dec pair_dec pair_dec (delta_row_eq_dec string_dec)
          (talg_gen_eq_dec pair_dec string_dec) string_dec string_dec string_dec string_dec c1 c2.
Proof.
  intros fuel dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 M h H JT1 JA1 JT2 JA2 k1 k2
    HJ1 HA1 HJ2 HA2 Hk1 Hk2.
  unfold counit_sq_b, counit_sq, jsat0, jtalg0, sdcK, Examples.sd_counit_kit.sdc in H.
  rewrite HJ1, HJ2, HA1, HA2, Hk1, Hk2 in H. unfold dtr in H.
  destruct (delta_trans string string string string K K string K K string string string string string
      string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec
      M h JT1 JA1 JT2 JA2) as [dh|w] eqn:Hd; [|discriminate].
  exists dh. split; [reflexivity|].
  intros s Hs. unfold sttD in H.
  change (delta_row_eq_dec string_dec) with udrow in Hs.
  change (talg_gen_eq_dec pair_dec string_dec) with utg2 in Hs.
  rewrite Hs in H.
  unfold compK1, compK2 in H.
  destruct (tf_comp udrow utg2 udrow utg2 ipD_dec (sto_trans s) (sdo_trans k2)) as [c1|e1] eqn:Hc1;
    [|discriminate].
  destruct (tf_comp udrow utg2 string_dec string_dec ipS_dec (sdo_trans k1) h) as [c2|e2] eqn:Hc2;
    [|discriminate].
  exists c1, c2. split; [first [exact Hc1 | reflexivity]|]. split; [first [exact Hc2 | reflexivity]|].
  exact (prov_same_by_auto udrow utg2 string_dec string_dec fuel c1 c2 H).
Qed.

(* ------------------------------------------------------------------ *)
(* 5. Hypothesis helpers.                                              *)
(* ------------------------------------------------------------------ *)

Lemma auto_sdn_right :
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
         Sk_eq_dec Obj_eq_dec En_eq_dec,
  @sdn_decider_right V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec
    (fun fuel Z => auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                     Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     fuel (col_to_kb Z)).
Proof.
  intros. intros fuel Z q H.
  exact (auto_decider_right_proof V Ty En Sym Fk Att Gen Sk Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En_eq_dec fuel (col_to_kb Z) q H).
Qed.

Lemma dauto_sdn_right :
  sdn_decider_right string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec dauto.
Proof. exact (auto_sdn_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.

Lemma kauto_sdn_right :
  sdn_decider_right string_dec string_dec string_dec pair_dec pair_dec (delta_row_eq_dec string_dec)
    (talg_gen_eq_dec pair_dec string_dec) string_dec string_dec Examples.sd_counit_kit.kauto.
Proof. exact (auto_sdn_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). Qed.

Ltac sdn_map_ok_by_check :=
  unfold sdn_mapping_ok; split; [sch_wf_by_check|]; split; [sch_wf_by_check|];
  split; [reflexivity|];
  apply (proj1 (map_check_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _
                  string_dec string_dec string_dec string_dec pair_dec pair_dec
                  string_dec pair_dec pair_dec string_dec _));
  vm_compute; reflexivity.

Ltac sdn_respects_by_auto :=
  unfold sdn_mapping_respects;
  apply (respects_by_auto_map string_dec string_dec string_dec string_dec pair_dec
           pair_dec string_dec pair_dec pair_dec string_dec 1000);
  vm_compute; reflexivity.

Ltac sdn_inst_on_by_check :=
  unfold sdn_inst_on; split; [reflexivity | inst_wf_by_check].

(* Parts of sdn_tf_valid for transforms between string presentations. *)
Definition total_b (h : TF) : bool :=
  forallb (fun p => match tf_gen_img string_dec h (fst p) with Some _ => true | None => false end)
    (inst_gens (tf_src h)) &&
  forallb (fun p => match tf_sk_img string_dec h (fst p) with Some _ => true | None => false end)
    (inst_sks (tf_src h)).

Lemma total_by_b : forall h, total_b h = true -> tf_total string_dec string_dec h.
Proof.
  intros h H. unfold total_b in H. apply andb_true_iff in H. destruct H as [Hg Hs].
  rewrite forallb_forall in Hg, Hs. split.
  - intros g [e Hin]. specialize (Hg (g, e) Hin). simpl in Hg.
    destruct (tf_gen_img string_dec h g) as [v|]; [eauto | discriminate].
  - intros s [e Hin]. specialize (Hs (s, e) Hin). simpl in Hs.
    destruct (tf_sk_img string_dec h s) as [v|]; [eauto | discriminate].
Qed.

Definition sortT (h : TF) (t : TM) :=
  sort_of string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec
    (col_theory (inst_collage (tf_dst h))) [] t.

Definition gsort_b (h : TF) : bool :=
  forallb (fun p => match tf_gen_img string_dec h (fst p) with
                    | Some v => srt_eqb string_dec string_dec (sortT h v) (Some (inr (snd p)))
                    | None => true end) (inst_gens (tf_src h)).
Definition ssort_b (h : TF) : bool :=
  forallb (fun p => match tf_sk_img string_dec h (fst p) with
                    | Some v => srt_eqb string_dec string_dec (sortT h v) (Some (inl (snd p)))
                    | None => true end) (inst_sks (tf_src h)).

Lemma maps_to_in : forall (A B : Type) (l : list (A * B)) k v, maps_to l k v -> In (k, v) l.
Proof.
  intros A B l k v [l1 [l2 [E _]]]. subst l. apply in_or_app. right. left. reflexivity.
Qed.

Lemma gsort_by_b : forall h, gsort_b h = true ->
  forall g en v, maps_to (inst_gens (tf_src h)) g en -> tf_gen_img string_dec h g = Some v ->
  sort_of string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec
    (col_theory (inst_collage (tf_dst h))) [] v = Some (inr en).
Proof.
  intros h H g en v Hm Hv. apply maps_to_in in Hm.
  unfold gsort_b in H. rewrite forallb_forall in H. specialize (H (g, en) Hm).
  simpl in H. rewrite Hv in H. apply srt_eqb_some in H. destruct H as [s [E1 E2]].
  unfold sortT in E1. rewrite E1, E2. reflexivity.
Qed.

Lemma ssort_by_b : forall h, ssort_b h = true ->
  forall s ty v, maps_to (inst_sks (tf_src h)) s ty -> tf_sk_img string_dec h s = Some v ->
  sort_of string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec
    (col_theory (inst_collage (tf_dst h))) [] v = Some (inl ty).
Proof.
  intros h H s ty v Hm Hv. apply maps_to_in in Hm.
  unfold ssort_b in H. rewrite forallb_forall in H. specialize (H (s, ty) Hm).
  simpl in H. rewrite Hv in H. apply srt_eqb_some in H. destruct H as [x [E1 E2]].
  unfold sortT in E1. rewrite E1, E2. reflexivity.
Qed.

Definition hresp_b (h : TF) : bool :=
  resp_auto_b string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec 1000 (tf_dst h) h.

Lemma has_key_by_b : forall (A B : Type) (dA : forall x y : A, {x = y} + {x <> y})
    (l : list (A * B)) k,
  existsb (fun p => if dA (fst p) k then true else false) l = true -> has_key l k.
Proof.
  intros A B dA l k H. apply existsb_exists in H. destruct H as [[a b] [Hin H]].
  simpl in H. destruct (dA a k); [subst; exists b; exact Hin | discriminate].
Qed.

Lemma in_keys : forall (A B : Type) (l : list (A * B)) k, has_key l k -> In k (map fst l).
Proof.
  intros A B l k [v Hin]. apply in_map_iff. exists (k, v). split; [reflexivity | exact Hin].
Qed.

(* tm_names_in on a concrete image: split into has_key goals, each
   closed from a boolean. *)
Ltac names_leaf :=
  first [ exact I
        | apply (has_key_by_b _ _ string_dec); vm_compute; reflexivity ].
Ltac names_term :=
  cbn [tm_names_in term_fold map fold_right];
  repeat match goal with
         | |- _ /\ _ => split
         end;
  names_leaf.

(* tf_names_in_dst for a concrete h with string generators and nulls. *)
Ltac names_in_by_cases :=
  split;
  [ intros g v Hk Hv; apply in_keys in Hk; vm_compute in Hk;
    repeat (destruct Hk as [Hk|Hk]; [subst g; vm_compute in Hv; injection Hv as <-; names_term|]);
    destruct Hk
  | intros s v Hk Hv; apply in_keys in Hk; vm_compute in Hk;
    repeat (destruct Hk as [Hk|Hk]; [subst s; vm_compute in Hv; injection Hv as <-; names_term|]);
    destruct Hk ].

Ltac tf_valid_by_check :=
  unfold sdn_tf_valid; cbv zeta;
  split; [apply total_by_b; vm_compute; reflexivity|];
  split; [names_in_by_cases|];
  split; [apply gsort_by_b; vm_compute; reflexivity|];
  split; [apply ssort_by_b; vm_compute; reflexivity|];
  apply (respects_by_auto string_dec string_dec string_dec string_dec pair_dec pair_dec string_dec string_dec string_dec string_dec string_dec 1000);
  vm_compute; reflexivity.

(* ------------------------------------------------------------------ *)
(* 6. Reports.                                                         *)
(* ------------------------------------------------------------------ *)

Definition ue_report (fuel : nat) o1 d1 f1 o2 d2 f2 (M : MAP) (h : TF) : list string :=
  match unit_sq o1 d1 f1 o2 d2 f2 M h with
  | usq_vacuous w => ["vacuous: " ++ w]
  | usq_fail w => ["FAIL: " ++ w]
  | usq_done c1 c2 =>
      ["c1 = u1;dh and c2 = h;u2 built";
       "prov_same (auto): " ++ bstr (prov_same_b string_dec string_dec udrow utg2 fuel c1 c2);
       "generators failing: " ++ String.concat " " (bad_gens string_dec string_dec udrow utg2 fuel c1 c2);
       "nulls failing: " ++ String.concat " " (bad_sks string_dec string_dec udrow utg2 fuel c1 c2);
       "auto answers not-equal on a generator: " ++ bstr (ne_gen_b string_dec string_dec udrow utg2 fuel c1 c2)]
  end.

Definition ke_report (fuel : nat) dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 (M : MAP) (h : TF)
    : list string :=
  match counit_sq dJ1 fJ1 dJ2 fJ2 o1 d1 f1 o2 d2 f2 M h with
  | ksq_vacuous w => ["vacuous: " ++ w]
  | ksq_fail w => ["FAIL: " ++ w]
  | ksq_nosigma _ => ["dh built; sigma(dh) did not finish (rest vacuous)"]
  | ksq_done _ c1 c2 =>
      ["c1 = s;k2 and c2 = k1;h built";
       "prov_same (auto): " ++ bstr (prov_same_b udrow utg2 string_dec string_dec fuel c1 c2);
       "generators failing: " ++
         String.concat " " (map Examples.sd_counit_kit.row_s (bad_gens udrow utg2 string_dec string_dec fuel c1 c2));
       "nulls failing: " ++ nat_str (List.length (bad_sks udrow utg2 string_dec string_dec fuel c1 c2));
       "auto answers not-equal on a generator: " ++ bstr (ne_gen_b udrow utg2 string_dec string_dec fuel c1 c2)]
  end.

(* The hypotheses of the square, computed (booleans; proofs are in the
   example files). *)
Definition hyp_report (M : MAP) (h : TF) : list string :=
  ["sch_wf src/dst, map_wf: " ++ bstr (sch_okb (map_src M)) ++ " " ++ bstr (sch_okb (map_dst M))
     ++ " " ++ bstr (map_okb M);
   "respects (auto): " ++ bstr (resp_b M);
   "src/dst inst_wf: " ++ bstr (iokb (ichk (tf_src h))) ++ " " ++ bstr (iokb (ichk (tf_dst h)));
   "h total, sorts, respects: " ++ bstr (total_b h) ++ " " ++ bstr (gsort_b h) ++ " "
     ++ bstr (ssort_b h) ++ " " ++ bstr (hresp_b h)].
