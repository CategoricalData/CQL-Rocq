(* Shared helpers for the examples of piece eval-coeval-chain. Not an example by itself.
   Nothing here is used by the spec. Every carrier of the
   statement is string (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3
   Gen Sk Obj Cls, and TE.. OX), every decider string_dec.

   Contents
   1. Types: the composite's generators CG = (v, j, u) and nulls CK (as
      in eval_coeval_pres_kit); the chained side's generators, again
      ce_gen string string = CG (v, k, t), and nulls CK2 = ce_sk string
      string CK string.
   2. The statement's chain on concrete inputs: Q = query_comp nm Q1 Q2,
      JT = saturate_inst dJ fJ IJ, JA = talg_of (inst_sch IJ)
      (inst_collage IJ) JT, o2 = coeval_tables along Q2, Pc =
      coeval_pres (inst_sch IJ) JT JA Q, P1 = coeval_pres over o2's
      schema, cv_out_tables o2, cv_out_talg o2, along Q1.
   3. Looking for F and B: Pc and P1 saturated (monoidal decider), a
      bijection of rows commuting with foreign keys searched for
      (backtracking), F g:= representative in P1 of the row matched to
      g's row, B the other way. Whatever is found is checked by 4.
   4. The conclusion as booleans: ccc_map_ok and ccc_round_trip, with
      pres_provable read off a decider built on the presentation's
      collage (a decider proved right: d_equal on a well-sorted question
      is a proof). Lemmas: true booleans give the Props of the spec
      (map_ok_b_ok, round_b_ok).
   5. Scope booleans (entity-sorted FROM) with their lemmas.
   6. Printing: the two presentations renamed to strings, saturated and
      printed in the comparison format. *)

From Stdlib Require Import List String Ascii Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_monoidal Spec.base_typeside Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_diverge_guard Spec.rel_query
  Spec.eval_coeval_pres Spec.eval_coeval Spec.eval_coeval_chain
  Examples.base_saturate_kit Examples.base_talg_kit
  Examples.base_talg_simplify_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Examples.eval_coeval_check_kit
  Examples.eval_coeval_kit.
From CqlCoq Require Spec.base_decide_sound Spec.base_saturate_correct
  Spec.eval_query_comp Examples.eval_query_comp_kit
  Examples.eval_query_check_kit Proofs.base_decide_monoidal.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* 1. Types                                                            *)
(* ------------------------------------------------------------------ *)

Abbreviation CK2 := (ce_sk string string CK string).
Abbreviation CP2 := (inst_pres string string string string string string CG CK2 string).
Abbreviation TMC2 := (term string string string string string CG CK2 string).
Abbreviation COLC2 := (collage string string string string string string CG CK2 string).
Abbreviation DECC2 := (decider string string string string string string CG CK2 string COLC2).
Abbreviation TBC2 := (sat_tables string string string string string string CG CK2 string).
Abbreviation CR2 := (coeval_result string string string string string string string string
                       string CK string).

Definition KD2 := ce_sk_eq_dec (V := string) (En2 := string) sd sd KD sd.

(* ------------------------------------------------------------------ *)
(* 2. The chain                                                        *)
(* ------------------------------------------------------------------ *)

(* An injective FROM-name function (the kits' vv uses nat_str with a
   fuel of 20 digits, so it is not injective on all of nat). *)
Fixpoint xs (n : nat) : string :=
  match n with O => "" | S k => String "x"%char (xs k) end.
Definition nmx (i : nat) : string := String "v"%char (xs i).

Lemma xs_len n : String.length (xs n) = n.
Proof. induction n as [|n IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma nmx_inj : forall i j, nmx i = nmx j -> i = j.
Proof.
  intros i j H. unfold nmx in H. injection H as H.
  rewrite <- (xs_len i), <- (xs_len j), H. reflexivity.
Qed.

(* A name function that is not injective. *)
Definition nm_const (_ : nat) : string := "vv".

Definition qc (nm : nat -> string) (Q1 Q2 : QRY) : Examples.eval_query_comp_kit.QCR :=
  Spec.eval_query_comp.query_comp Examples.eval_query_check_kit.sjt
    Examples.eval_query_check_kit.otest nm "_y_"
    Examples.eval_query_comp_kit.ent_cmp Examples.eval_query_comp_kit.ent_cmp
    Examples.eval_query_comp_kit.ent_cmp Examples.eval_query_comp_kit.hs_trove
    sd sd sd sd sd sd sd sd sd Q1 Q2.

(* the chained coeval_pres, at Gen:= CG, Sk:= CK (Sk_eq_dec:= KD) *)
Definition cev2 (JS : SCH) (JT : TBC) (JA : TAC) (Q1 : QRY) : CR2 :=
  coeval_pres string string string string string string string string string CG CK string
    sd sd sd sd sd sd sd sd KD sd JS JT JA Q1.

Record cok : Type := mk_cok {
  k_Q : QRY; k_JT : TB; k_JA : TA; k_o2 : OUTC; k_Pc : CP; k_P1 : CP2 }.

Inductive crun : Type :=
| c_stop (why : string)
| c_ok (r : cok).

Definition chain (nm : nat -> string) (dJ : DEC) (fJ : nat) (o : diverge_opts) (d2 : DECC)
    (fuel : nat) (order2 : list nat) (red : Z) (req fast : bool) (XJ XQ : RX)
    (Q1 Q2 : QRY) (IJ : IP) : crun :=
  match qc nm Q1 Q2 with
  | inr e => c_stop ("composite: " ++ Examples.eval_query_comp_kit.qcerr_str e)
  | inl Q =>
  match sat dJ fJ IJ with
  | run_stop w => c_stop ("J saturation: " ++ stop_str w)
  | run_ok JT =>
  match ta_of (inst_sch IJ) (inst_collage IJ) JT with
  | ta_stop w => c_stop ("J type algebra: " ++ tstop_str w)
  | ta_ok JA =>
  match cvt o d2 fuel order2 red req fast XJ XQ (inst_sch IJ) JT JA Q2 with
  | cv_stop w => c_stop ("coeval Q2: " ++ stop_why w)
  | cv_ok o2 =>
  match cev (inst_sch IJ) JT JA Q with
  | ce_err e => c_stop ("composite coeval_pres: " ++ err_str e)
  | ce_ok Pc =>
  match cev2 (inst_sch (cv_out_pres o2)) (cv_out_tables o2) (cv_out_talg o2) Q1 with
  | ce_err e => c_stop ("chained coeval_pres: " ++ err_str e)
  | ce_ok P1 => c_ok (mk_cok Q JT JA o2 Pc P1)
  end end end end end end.

(* The equation order of the Q2 run: ts_written_order of the
   presentation coeval_checked builds (as every coeval comparison). *)
Definition order2_of (dJ : DEC) (fJ : nat) (XJ XQ : RX) (Q2 : QRY) (IJ : IP) : list nat :=
  worder dJ fJ XJ XQ Q2 IJ.

(* The run with the defaults used throughout: monoidal deciders, fuel
   200, diverge guard on (32), talg_reduction 0, require_consistency
   false, fast check on, XJ = XQ = nm "U". *)
Definition dmonC : DECC := fun fuel Z =>
  monoidal_decider sd sd sd sd sd GD KD sd sd fuel (col_to_kb Z).
Definition dmonC2 : DECC2 := fun fuel Z =>
  monoidal_decider sd sd sd sd sd GD KD2 sd sd fuel (col_to_kb Z).

Definition XU : RX := nm "U".

Definition run_with (nm : nat -> string) (dJ : DEC) (d2 : DECC) (Q1 Q2 : QRY) (IJ : IP) : crun :=
  chain nm dJ 200 dv_def d2 200 (order2_of dJ 200 XU XU Q2 IJ) 0%Z false true XU XU Q1 Q2 IJ.

Definition run (Q1 Q2 : QRY) (IJ : IP) : crun := run_with nmx dmon dmonC Q1 Q2 IJ.

(* ------------------------------------------------------------------ *)
(* 3. Looking for F and B                                              *)
(* ------------------------------------------------------------------ *)

Definition satPc (f : nat) (P : CP) := saturate_inst sd sd GD dmonC f P.
Definition satP1 (f : nat) (P : CP2) := saturate_inst sd sd GD dmonC2 f P.

Section Iso.
  Context {G1 K1 G2 K2 : Type}.
  Variable S : SCH.
  Variable T1 : sat_tables string string string string string string G1 K1 string.
  Variable T2 : sat_tables string string string string string string G2 K2 string.

  Abbreviation ASG := (list (nat * nat)).   (* row of T1 |-> row of T2 *)

  Fixpoint alook (x : nat) (l : ASG) : option nat :=
    match l with [] => None | (a, b) :: l' => if Nat.eqb a x then Some b else alook x l' end.

  Definition fks_of (e : string) : list (string * string) := fks_from sd sd S e.

  (* every assigned pair respects every foreign key whose both ends are
     assigned *)
  Definition consistent (en_of : nat -> string) (l : ASG) : bool :=
    forallb (fun ab =>
      let '(a, b) := ab in
      forallb (fun kp =>
        match sat_fk sd T1 (fst kp) a with
        | None => false
        | Some z =>
            match alook z l with
            | None => true
            | Some w => match sat_fk sd T2 (fst kp) b with
                        | Some w' => Nat.eqb w w'
                        | None => false
                        end
            end
        end) (fks_of (en_of a))) l.

  Definition used (b : nat) (l : ASG) : bool := existsb (fun p => Nat.eqb (snd p) b) l.

  Fixpoint bt (en_of : nat -> string) (nodes : list (string * nat)) (l : ASG) : option ASG :=
    match nodes with
    | [] => Some l
    | (e, x) :: rest =>
        let fix try (cs : list nat) : option ASG :=
          match cs with
          | [] => None
          | c :: cs' =>
              let l' := (x, c) :: l in
              if negb (used c l) && consistent en_of l' then
                match bt en_of rest l' with Some a => Some a | None => try cs' end
              else try cs'
          end in
        try (sat_en sd T2 e)
    end.

  Definition en_of1 (x : nat) : string :=
    match find (fun r => Nat.eqb (fst r) x) (sat_rows T1) with
    | Some (_, (e, _)) => e | None => "" end.

  Definition nodes : list (string * nat) :=
    flat_map (fun e => map (fun x => (e, x)) (sat_en sd T1 e)) (sch_ens S).

  Definition same_sizes : bool :=
    forallb (fun e => Nat.eqb (List.length (sat_en sd T1 e)) (List.length (sat_en sd T2 e)))
      (sch_ens S).

  Definition find_iso : option ASG :=
    if same_sizes then bt en_of1 nodes [] else None.
End Iso.

Definition rep_of {G K : Type} (T : sat_tables string string string string string string G K string)
    (x : nat) : option (term string string string string string G K string) :=
  match find (fun r => Nat.eqb (fst r) x) (sat_rows T) with
  | Some (_, (_, t)) => Some t | None => None end.

Definition inv (l : list (nat * nat)) : list (nat * nat) := map (fun p => (snd p, fst p)) l.

(* F and B from a row bijection l between Pc's tables Tc and P1's T1;
   a generator with no row, or a row with no image, goes to a dummy
   generator (which the checks then reject). *)
Definition dummyC : CG := ("?", 0, "?").
Definition F_of (Tc : TBC) (T1 : TBC2) (l : list (nat * nat)) (g : CG) : TMC2 :=
  match sat_gen sd GD Tc g with
  | Some x => match alook x l with
              | Some y => match rep_of T1 y with Some t => t | None => t_gen _ _ _ _ _ _ _ _ dummyC end
              | None => t_gen _ _ _ _ _ _ _ _ dummyC
              end
  | None => t_gen _ _ _ _ _ _ _ _ dummyC
  end.
Definition B_of (Tc : TBC) (T1 : TBC2) (l : list (nat * nat)) (g : CG) : TMC :=
  match sat_gen sd GD T1 g with
  | Some y => match alook y (inv l) with
              | Some x => match rep_of Tc x with Some t => t | None => t_gen _ _ _ _ _ _ _ _ dummyC end
              | None => t_gen _ _ _ _ _ _ _ _ dummyC
              end
  | None => t_gen _ _ _ _ _ _ _ _ dummyC
  end.

(* ------------------------------------------------------------------ *)
(* 4. The conclusion as booleans                                       *)
(* ------------------------------------------------------------------ *)

Section Checks.
  Context {G1 K1 G2 K2 : Type}.
  Variable G1D : forall x y : G1, {x = y} + {x <> y}.
  Variable K1D : forall x y : K1, {x = y} + {x <> y}.
  Variable G2D : forall x y : G2, {x = y} + {x <> y}.
  Variable K2D : forall x y : K2, {x = y} + {x <> y}.

  Abbreviation P1T := (inst_pres string string string string string string G1 K1 string).
  Abbreviation P2T := (inst_pres string string string string string string G2 K2 string).
  Abbreviation TM1 := (term string string string string string G1 K1 string).
  Abbreviation TM2 := (term string string string string string G2 K2 string).
  Abbreviation D1 := (decider string string string string string string G1 K1 string
                        (collage string string string string string string G1 K1 string)).

  Definition srt_of {G K : Type} (GD' : forall x y : G, {x = y} + {x <> y})
      (KD' : forall x y : K, {x = y} + {x <> y})
      (P : inst_pres string string string string string string G K string)
      (t : term string string string string string G K string) :=
    Spec.base_decide_sound.sort_of sd sd sd sd sd GD' KD' sd sd
      (Spec.base_saturate_correct.col_theory (inst_collage P)) [] t.

  Definition srt_eqb (a b : option (string + string)%type) : bool :=
    match a, b with
    | Some (inl x), Some (inl y) => String.eqb x y
    | Some (inr x), Some (inr y) => String.eqb x y
    | _, _ => false
    end.

  Definition en_b {G K : Type} GD' KD' (P : inst_pres string string string string string string G K string)
      (en : string) (t : term string string string string string G K string) : bool :=
    match srt_of GD' KD' P t with Some (inr e) => String.eqb e en | _ => false end.

  Lemma en_b_ok {G K : Type} GD' KD' P en t :
    en_b (G := G) (K := K) GD' KD' P en t = true ->
    Spec.base_saturate_correct.pres_en_term sd sd sd sd sd GD' KD' sd sd P en t.
  Proof.
    unfold en_b, srt_of, Spec.base_saturate_correct.pres_en_term.
    destruct (Spec.base_decide_sound.sort_of _ _ _ _ _ _ _ _ _ _ _ _) as [[x|x]|]; try discriminate.
    intro H. apply String.eqb_eq in H. subst. reflexivity.
  Qed.

  (* provable, read off decider d on P's collage, on a well-sorted
     question *)
  Definition prov_b {G K : Type} GD' KD'
      (d : decider string string string string string string G K string
             (collage string string string string string string G K string))
      (P : inst_pres string string string string string string G K string)
      (l r : term string string string string string G K string) : bool :=
    srt_eqb (srt_of GD' KD' P l) (srt_of GD' KD' P r) &&
    match d 200 (inst_collage P) with
    | built_ok q => match q [] l r with d_equal => true | _ => false end
    | built_refused _ => false
    end.

  Lemma srt_eqb_ok a b : srt_eqb a b = true -> exists s, a = Some s /\ b = Some s.
  Proof.
    destruct a as [[x|x]|], b as [[y|y]|]; cbn; try discriminate;
      intro H; apply String.eqb_eq in H; subst; eexists; split; reflexivity.
  Qed.

  Lemma prov_b_ok {G K : Type} GD' KD' d P l r :
    (forall n Z q, d n Z = built_ok q ->
       Spec.base_decide_sound.answers_right sd sd sd sd sd GD' KD' sd sd
         (Spec.base_saturate_correct.col_theory Z) q) ->
    prov_b (G := G) (K := K) GD' KD' d P l r = true ->
    Spec.base_saturate_correct.pres_provable sd sd sd sd sd GD' KD' sd sd P l r.
  Proof.
    intros Hd H. unfold prov_b in H. apply andb_prop in H as [Hs Hq].
    destruct (d 200 (inst_collage P)) as [q|] eqn:E; [|discriminate].
    destruct (q [] l r) eqn:Eq; try discriminate.
    pose proof (Hd _ _ _ E) as Hr.
    apply srt_eqb_ok in Hs as [s [Hl Hr']].
    unfold Spec.base_saturate_correct.pres_provable.
    destruct (Hr [] l r) as [Heq _].
    { split; [intros x s0 []|exists s; split; assumption]. }
    exact (Heq Eq).
  Qed.

  Definition ap {G K G' K' : Type} (GD' : forall x y : G, {x = y} + {x <> y})
      (KD' : forall x y : K, {x = y} + {x <> y})
      (P : inst_pres string string string string string string G K string)
      (P' : inst_pres string string string string string string G' K' string)
      (F : G -> term string string string string string G' K' string)
      (t : term string string string string string G K string) :=
    tf_apply GD' KD' (ccc_transform P P' F) t.

  Definition map_ok_b (d2 : decider string string string string string string G2 K2 string
                             (collage string string string string string string G2 K2 string))
      (P : P1T) (P' : P2T) (F : G1 -> TM2) : bool :=
    forallb (fun p => en_b G2D K2D P' (snd p) (F (fst p))) (inst_gens P) &&
    forallb (fun e =>
      match ap G1D K1D P P' F (ieq_lhs e), ap G1D K1D P P' F (ieq_rhs e) with
      | inl l, inl r => prov_b G2D K2D d2 P' l r
      | _, _ => false
      end) (inst_eqs P).

  Lemma map_ok_b_ok d2 P P' F :
    (forall n Z q, d2 n Z = built_ok q ->
       Spec.base_decide_sound.answers_right sd sd sd sd sd G2D K2D sd sd
         (Spec.base_saturate_correct.col_theory Z) q) ->
    map_ok_b d2 P P' F = true ->
    ccc_map_ok sd sd sd sd sd G1D K1D G2D K2D sd sd P P' F.
  Proof.
    intros Hd H. unfold map_ok_b in H. apply andb_prop in H as [Hg He].
    rewrite forallb_forall in Hg, He. split.
    - intros g en Hin. exact (en_b_ok _ _ _ _ _ (Hg _ Hin)).
    - intros e Hin. specialize (He e Hin). unfold ap in He.
      destruct (tf_apply G1D K1D (ccc_transform P P' F) (ieq_lhs e)) as [l|] eqn:El;
        [|discriminate].
      destruct (tf_apply G1D K1D (ccc_transform P P' F) (ieq_rhs e)) as [r|] eqn:Er;
        [|discriminate].
      exists l, r. split; [reflexivity|]. split; [reflexivity|].
      exact (prov_b_ok _ _ _ _ _ _ Hd He).
  Qed.

  Definition round_b (d1 : D1) (P : P1T) (P' : P2T) (F : G1 -> TM2) (B : G2 -> TM1) : bool :=
    forallb (fun p =>
      match ap G2D K2D P' P B (F (fst p)) with
      | inl t => prov_b G1D K1D d1 P (t_gen _ _ _ _ _ _ _ _ (fst p)) t
      | inr _ => false
      end) (inst_gens P).

  Lemma round_b_ok d1 P P' F B :
    (forall n Z q, d1 n Z = built_ok q ->
       Spec.base_decide_sound.answers_right sd sd sd sd sd G1D K1D sd sd
         (Spec.base_saturate_correct.col_theory Z) q) ->
    round_b d1 P P' F B = true ->
    ccc_round_trip sd sd sd sd sd G1D K1D G2D K2D sd sd P P' F B.
  Proof.
    intros Hd H. unfold round_b in H. rewrite forallb_forall in H.
    intros g en Hin. specialize (H _ Hin). cbn in H. unfold ap in H.
    destruct (tf_apply G2D K2D (ccc_transform P' P B) (F g)) as [t|] eqn:Et; [|discriminate].
    exists t. split; [reflexivity|]. exact (prov_b_ok _ _ _ _ _ _ Hd H).
  Qed.
End Checks.

(* The four booleans of ccc_equiv for F, B, in the spec's order:
   map_ok Pc P1 F, map_ok P1 Pc B, round Pc P1 F B, round P1 Pc B F. *)
Definition equiv_parts (Pc : CP) (P1 : CP2) (F : CG -> TMC2) (B : CG -> TMC) : list bool :=
  [map_ok_b GD KD GD KD2 dmonC2 Pc P1 F;
   map_ok_b GD KD2 GD KD dmonC P1 Pc B;
   round_b GD KD GD KD2 dmonC Pc P1 F B;
   round_b GD KD2 GD KD dmonC2 P1 Pc B F].

Definition all_true (l : list bool) : bool := forallb (fun b => b) l.

Lemma dmonC_right : forall n Z q, dmonC n Z = built_ok q ->
  Spec.base_decide_sound.answers_right sd sd sd sd sd GD KD sd sd
    (Spec.base_saturate_correct.col_theory Z) q.
Proof.
  intros n Z q H.
  exact (Proofs.base_decide_monoidal.monoidal_decider_right_proof _ _ _ _ _ _ _ _ _
           sd sd sd sd sd GD KD sd sd n _ q H).
Qed.
Lemma dmonC2_right : forall n Z q, dmonC2 n Z = built_ok q ->
  Spec.base_decide_sound.answers_right sd sd sd sd sd GD KD2 sd sd
    (Spec.base_saturate_correct.col_theory Z) q.
Proof.
  intros n Z q H.
  exact (Proofs.base_decide_monoidal.monoidal_decider_right_proof _ _ _ _ _ _ _ _ _
           sd sd sd sd sd GD KD2 sd sd n _ q H).
Qed.
Lemma dmon_right' : forall n Z q, dmon n Z = built_ok q ->
  Spec.base_decide_sound.answers_right sd sd sd sd sd sd sd sd sd
    (Spec.base_saturate_correct.col_theory Z) q.
Proof.
  intros n Z q H.
  exact (Proofs.base_decide_monoidal.monoidal_decider_right_proof _ _ _ _ _ _ _ _ _
           sd sd sd sd sd sd sd sd sd n _ q H).
Qed.

Lemma equiv_of_parts Pc P1 F B :
  all_true (equiv_parts Pc P1 F B) = true ->
  ccc_equiv sd sd sd sd sd GD KD GD KD2 sd sd Pc P1.
Proof.
  unfold all_true, equiv_parts. cbn. intro H.
  apply andb_prop in H as [H1 H]. apply andb_prop in H as [H2 H].
  apply andb_prop in H as [H3 H]. apply andb_prop in H as [H4 _].
  exists F, B. split; [|split; [|split]].
  - exact (map_ok_b_ok _ _ _ _ _ _ _ _ dmonC2_right H1).
  - exact (map_ok_b_ok _ _ _ _ _ _ _ _ dmonC_right H2).
  - exact (round_b_ok _ _ _ _ _ _ _ _ _ dmonC_right H3).
  - exact (round_b_ok _ _ _ _ _ _ _ _ _ dmonC2_right H4).
Qed.

(* The same with the deciders' fuel fixed at f (the checks above call
   the decider at fuel 200; dmonCf f ignores that and uses f). *)
Definition dmonCf (f : nat) : DECC := fun _ Z => dmonC f Z.
Definition dmonC2f (f : nat) : DECC2 := fun _ Z => dmonC2 f Z.

Definition equiv_parts_f (f : nat) (Pc : CP) (P1 : CP2) (F : CG -> TMC2) (B : CG -> TMC)
    : list bool :=
  [map_ok_b GD KD GD KD2 (dmonC2f f) Pc P1 F;
   map_ok_b GD KD2 GD KD (dmonCf f) P1 Pc B;
   round_b GD KD GD KD2 (dmonCf f) Pc P1 F B;
   round_b GD KD2 GD KD (dmonC2f f) P1 Pc B F].

Lemma equiv_of_parts_f f Pc P1 F B :
  all_true (equiv_parts_f f Pc P1 F B) = true ->
  ccc_equiv sd sd sd sd sd GD KD GD KD2 sd sd Pc P1.
Proof.
  unfold all_true, equiv_parts_f. cbn. intro H.
  apply andb_prop in H as [H1 H]. apply andb_prop in H as [H2 H].
  apply andb_prop in H as [H3 H]. apply andb_prop in H as [H4 _].
  assert (R1 : forall n Z q, dmonCf f n Z = built_ok q ->
    Spec.base_decide_sound.answers_right sd sd sd sd sd GD KD sd sd
      (Spec.base_saturate_correct.col_theory Z) q)
    by (intros n Z q E; exact (dmonC_right f Z q E)).
  assert (R2 : forall n Z q, dmonC2f f n Z = built_ok q ->
    Spec.base_decide_sound.answers_right sd sd sd sd sd GD KD2 sd sd
      (Spec.base_saturate_correct.col_theory Z) q)
    by (intros n Z q E; exact (dmonC2_right f Z q E)).
  exists F, B. split; [|split; [|split]].
  - exact (map_ok_b_ok _ _ _ _ _ _ _ _ R2 H1).
  - exact (map_ok_b_ok _ _ _ _ _ _ _ _ R1 H2).
  - exact (round_b_ok _ _ _ _ _ _ _ _ _ R1 H3).
  - exact (round_b_ok _ _ _ _ _ _ _ _ _ R2 H4).
Qed.

(* Everything on one finished run: the two saturations, the bijection,
   F and B, the four parts. *)
Inductive verdict : Type :=
| v_stop (why : string)
| v_sat_stop (side : string)
| v_no_iso (sizes_c sizes_1 : list (string * nat))
| v_parts (parts : list bool) (sizes : list (string * nat)).

Definition sizes_of {G K : Type} (S : SCH)
    (T : sat_tables string string string string string string G K string) : list (string * nat) :=
  map (fun e => (e, List.length (sat_en sd T e))) (sch_ens S).

Definition F_B (S : SCH) (Pc : CP) (P1 : CP2)
    : option ((CG -> TMC2) * (CG -> TMC)) :=
  match satPc 200 Pc, satP1 200 P1 with
  | run_ok Tc, run_ok T1 =>
      match find_iso S Tc T1 with
      | Some l => Some (F_of Tc T1 l, B_of Tc T1 l)
      | None => None
      end
  | _, _ => None
  end.

Definition judge_f (f : nat) (r : crun) : verdict :=
  match r with
  | c_stop why => v_stop why
  | c_ok k =>
      let S := inst_sch (k_Pc k) in
      match satPc f (k_Pc k), satP1 f (k_P1 k) with
      | run_stop _, _ => v_sat_stop "Pc"
      | _, run_stop _ => v_sat_stop "P1"
      | run_ok Tc, run_ok T1 =>
          match find_iso S Tc T1 with
          | None => v_no_iso (sizes_of S Tc) (sizes_of S T1)
          | Some l => v_parts (equiv_parts_f f (k_Pc k) (k_P1 k) (F_of Tc T1 l) (B_of Tc T1 l))
                              (sizes_of S Tc)
          end
      end
  end.

Definition judge (r : crun) : verdict := judge_f 200 r.

(* Counts: generators and equations of Pc and P1, nulls of each. *)
Definition counts (r : crun) : list nat :=
  match r with
  | c_ok k => [List.length (inst_gens (k_Pc k)); List.length (inst_sks (k_Pc k));
               List.length (inst_eqs (k_Pc k));
               List.length (inst_gens (k_P1 k)); List.length (inst_sks (k_P1 k));
               List.length (inst_eqs (k_P1 k))]
  | c_stop _ => []
  end.

(* ------------------------------------------------------------------ *)
(* 5. Scope booleans                                                   *)
(* ------------------------------------------------------------------ *)

Definition ent_from_b (Q : QRY) : bool :=
  forallb (fun eb => forallb (fun p => match snd p with inl _ => true | inr _ => false end)
                       (qb_from (snd eb))) (q_ens Q).

Lemma ent_from_b_ok (Q : QRY) : ent_from_b Q = true -> ccc_entity_from Q.
Proof.
  unfold ent_from_b, ccc_entity_from. intros H e b Hin v ty Hv.
  rewrite forallb_forall in H. specialize (H _ Hin). cbn in H.
  rewrite forallb_forall in H. specialize (H _ Hv). cbn in H. discriminate.
Qed.

(* ------------------------------------------------------------------ *)
(* 6. Printing                                                         *)
(* ------------------------------------------------------------------ *)

Definition kname2 (k : CK2) : string :=
  match k with
  | inl g => gname g
  | inr (inl k') => "J:" ++ kname k'
  | inr (inr (x, a)) => "J:" ++ nat_str x ++ "." ++ a
  end.

Definition rn2 (u : TMC2) : TM := ce_term_map (fun k => k) (fun a => a) gname kname2 u.

Definition to_ip2 (P : CP2) : IP :=
  Build_inst_pres (inst_sch P)
    (map (fun p => (gname (fst p), snd p)) (inst_gens P))
    (map (fun p => (kname2 (fst p), snd p)) (inst_sks P))
    (map (fun e => ieq (rn2 (ieq_lhs e)) (rn2 (ieq_rhs e))) (inst_eqs P)).

Definition show_chain (r : crun) : list string :=
  match r with
  | c_stop why => ["STOP " ++ why]
  | c_ok k =>
      ("-- Pc (composite)" :: pshow (to_ip (k_Pc k)))
      ++ ("-- o2 (coeval Q2 J), presentation" :: pshow (to_ip (cv_out_pres (k_o2 k))))
      ++ ("-- P1 (chained)" :: pshow (to_ip2 (k_P1 k)))
  end.

(* Comparison lines: J (CQL prints it at its own options jopts), the
   intermediate C2 = coeval Q2 J (from cv_out_tables o2), then A2 =
   coeval [Q1;Q2] J (Pc renamed, saturated) and B2 = coeval Q1 C2 (P1
   renamed, saturated), each saturated with dmon at fuel 200, equations
   in written order, type algebra simplified at the given options. *)
Definition cmp_chain (IJ : IP) (jopts copts : list (string * string))
    (jn c2n an bn : string) (r : crun) : list string :=
  match r with
  | c_stop why => ["error " ++ why]
  | c_ok k =>
      let Ic := to_ip (k_Pc k) in
      let I1 := to_ip2 (k_P1 k) in
      cmp_ts jn dmon 200 IJ (written IJ) jopts
      ++ out_lines c2n (k_o2 k)
      ++ cmp_ts an dmon 200 Ic (written Ic) copts
      ++ cmp_ts bn dmon 200 I1 (written I1) copts
  end.

(* The same run with the decider fuel and saturation fuel f for the Q2
   co-eval. *)
Definition run_f (f : nat) (Q1 Q2 : QRY) (IJ : IP) : crun :=
  chain nmx dmon 200 dv_def dmonC f (order2_of dmon 200 XU XU Q2 IJ) 0%Z false true XU XU Q1 Q2 IJ.

(* cmp_chain with the saturation fuel f for J, Pc and P1. *)
Definition cmp_chain_f (f : nat) (IJ : IP) (jopts copts : list (string * string))
    (jn c2n an bn : string) (r : crun) : list string :=
  match r with
  | c_stop why => ["error " ++ why]
  | c_ok k =>
      let Ic := to_ip (k_Pc k) in
      let I1 := to_ip2 (k_P1 k) in
      cmp_ts jn dmon f IJ (written IJ) jopts
      ++ out_lines c2n (k_o2 k)
      ++ cmp_ts an dmon f Ic (written Ic) copts
      ++ cmp_ts bn dmon f I1 (written I1) copts
  end.
