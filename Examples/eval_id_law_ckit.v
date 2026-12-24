(* Co-eval half helpers for the examples of piece eval-id-law. Not an example by itself. Builds on
   Examples.eval_id_law_kit (iso_b) and Examples.eval_coeval_kit (cvt,
   cv_with, the deciders on the co-eval collage, cmp_cv).

   Contents
   1. cv_id: the statement's run: JT = saturate_inst dJ fJ IJ, JA =
      talg_of S (inst_collage IJ) JT, coeval_tables of query_id v S on
      (S, JT, JA), XJ = XQ = nm "S".
   2. The views of the statement (eil_tables_view, eil_coeval_view) and a
      bijection found from the answer: row x of J at e goes to the row of
      CT that holds the generator (v, x, e) (sat_gen).
   3. The value relation pres_provable P w2 (eil_up w1), read by asking
      a decider built on P's collage (the congruence or the auto
      decider; both proved right in base_decide_sound / base_decide_auto,
      so d_equal on a well-sorted question is evidence of provability).
   4. The two null clauses as booleans.
   5. coeval_id_check: everything on one input. *)

From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_decide_cong Spec.base_decide_auto Spec.base_decide_free
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.rel_query Spec.eval_coeval_pres Spec.eval_coeval Spec.eval_id_law
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Examples.eval_coeval_check_kit
  Examples.eval_coeval_kit Examples.eval_id_law_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* The free decider on the co-eval collage (proved right:
   Proofs.base_decide_sound.free_decider_right_proof). *)
Definition dfreeC : DECC := fun fuel Z =>
  free_decider sd sd sd sd sd GD KD sd fuel (col_to_kb Z).

(* 1. The run *)
Definition cv_id (v : string) (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC)
    (fuel : nat) (order : list nat) (red : Z) (req fast : bool) (IJ : IP) : cvrun :=
  cv_with dJ fJ o d fuel order red req fast (nm "S") (nm "S") (qidk v (inst_sch IJ)) IJ.

(* the order every comparison passes: ts_written_order of the
   presentation co-eval builds *)
Definition id_order (v : string) (dJ : DEC) (fJ : nat) (IJ : IP) : list nat :=
  worder dJ fJ (nm "S") (nm "S") (qidk v (inst_sch IJ)) IJ.

(* 2. Views and the bijection *)
Definition cview (CT : TBC) := eil_coeval_view sd sd CT.

Definition f_found (v : string) (CT : TBC) (e : string) (x : nat) : nat :=
  match sat_gen sd GD CT (v, x, e) with Some y => y | None => 999999 end.

(* 3. The value relation, by a decider on P's collage *)
Definition provable_by (dC : DECC) (P : CP) (t u : TMC) : bool :=
  match dC 200 (inst_collage P) with
  | built_ok q => match q [] t u with d_equal => true | _ => false end
  | built_refused _ => false
  end.

Definition up (w : TTM) : TMC :=
  eil_up (Fk := string) (En := string) w.

(* 4. Nulls *)
Definition ck_eqb (k l : CK) : bool := if KD k l then true else false.
Definition nulls_iff (JA : TA) (P : CP) : bool :=
  forallb (fun p => existsb (fun q => ck_eqb (inr (fst p)) (fst q) && String.eqb (snd p) (snd q))
                            (inst_sks P)) (talg_sks JA)
  && forallb (fun q => match fst q with
                       | inr y => existsb (fun p => tgen_eqb (y, snd q) p) (talg_sks JA)
                       | inl _ => true
                       end) (inst_sks P).
Definition nulls_all_inr (P : CP) : bool :=
  forallb (fun q => match fst q with inr _ => true | inl _ => false end) (inst_sks P).

(* 5. Everything on one input: kind, null clause 1, null clause 2, and
   iso_b with the bijection f_found and values read by dC. *)
Definition coeval_id_check (v : string) (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC)
    (fuel : nat) (order : list nat) (red : Z) (req fast : bool) (dC : DECC) (IJ : IP)
    : string * bool * bool * (bool * bool * bool) :=
  match sat dJ fJ IJ with
  | run_stop _ => ("stop: J saturation", false, false, (false, false, false))
  | run_ok JT =>
      match ta_of (inst_sch IJ) (inst_collage IJ) JT with
      | ta_stop _ => ("stop: J type algebra", false, false, (false, false, false))
      | ta_ok JA =>
          let r := cvt o d fuel order red req fast (nm "S") (nm "S") (inst_sch IJ) JT JA
                     (qidk v (inst_sch IJ)) in
          match r with
          | cv_ok out =>
              let P := cv_out_pres out in
              let CT := cv_out_tables out in
              ("cv_ok", nulls_iff JA P, nulls_all_inr P,
               iso_b (inst_sch IJ) (tview JT JA) (cview CT) Nat.eqb Nat.eqb
                 (fun w1 w2 => provable_by dC P w2 (up w1)) (f_found v CT))
          | cv_stop _ => (kind (cv_res r), false, false, (false, false, false))
          end
      end
  end.

(* Row counts of each entity on both sides. *)
Definition coeval_id_sizes (v : string) (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC)
    (fuel : nat) (order : list nat) (red : Z) (req fast : bool) (IJ : IP)
    : list (string * nat * nat) :=
  match sat dJ fJ IJ with
  | run_ok JT =>
      match cv_id v dJ fJ o d fuel order red req fast IJ with
      | cv_res (cv_ok out) =>
          map (fun e => (e, List.length (sat_en sd JT e),
                         List.length (sat_en sd (cv_out_tables out) e)))
              (sch_ens (inst_sch IJ))
      | _ => []
      end
  | _ => []
  end.
