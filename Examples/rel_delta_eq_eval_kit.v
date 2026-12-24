(* Shared helpers for the examples of piece rel-delta-eq-eval. Not an example by itself.
   Nothing here is used
   by the spec. All carriers are strings. A source schema whose
   attributes share names across entities (CQL's Delta.cql: T1.first and
   T2.first) is written with keys "T1/first", "T2/first"; the printers
   below print such a key as the part after its last "/" (strip).

   Contents
   1. jrun: JT = saturate_inst dJ fJ IJ and JA = talg_of T (inst_collage
      IJ) JT, exactly as the statement writes them.
   2. A complete search for the bijection f of eil_iso: for each entity
      of S, every pairing of the rows of the first view with a
      permutation of the rows of the second, each tried with iso_b
      (Examples.eval_id_law_kit). Small inputs only (product of
      factorials of the row counts).
   3. half_eval: the hypotheses and conclusion of rel_delta_eval_iso and
      rel_delta_eval_finish on one input (delta_inst F, eval_inst of
      to_query v F, q given).
   4. half_coeval: the same for rel_delta_coeval_iso (to_coquery with
      gname/skname, coeval_tables with the auto decider, values read by
      Examples.eval_id_law_tkit.dP with the shared values declared, the
      type side by tkit's talg_iso_check).
   5. rde_up is eil_up (by computation of the definitions).
   6. Printing in the comparison format, and input lines. *)

From Stdlib Require Import List String Ascii Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.rel_query Spec.delta_inst Spec.eval_inst Spec.eval_coeval_pres
  Spec.eval_coeval Spec.eval_id_law Spec.pi_coquery
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Examples.eval_coeval_check_kit
  Examples.delta_inst_kit Examples.pi_inst_kit
  Examples.eval_coeval_kit Examples.eval_id_law_kit Examples.eval_id_law_ckit
  Examples.eval_id_law_tkit Show.cql_input.
From CqlCoq Require Spec.rel_delta_eq_eval Spec.rel_toquery
  Examples.rel_toquery_kit Examples.eval_inst_kit Examples.pi_coquery_kit
  Examples.base_option_values_nkit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

Module RDE := Spec.rel_delta_eq_eval.

(* ------------------------------------------------------------------ *)
(* 1. J                                                                *)
(* ------------------------------------------------------------------ *)

Definition jrun (dJ : DEC) (fJ : nat) (IJ : IP) : option (TB * TA) :=
  match sat dJ fJ IJ with
  | run_ok JT =>
      match ta_of (inst_sch IJ) (inst_collage IJ) JT with
      | ta_ok JA => Some (JT, JA)
      | ta_stop _ => None
      end
  | run_stop _ => None
  end.

Definition jstop_str (dJ : DEC) (fJ : nat) (IJ : IP) : string :=
  match sat dJ fJ IJ with
  | run_stop w => "J saturation: " ++ stop_str w
  | run_ok JT =>
      match ta_of (inst_sch IJ) (inst_collage IJ) JT with
      | ta_stop w => "J type algebra: " ++ tstop_str w
      | ta_ok _ => "J ok"
      end
  end.

(* ------------------------------------------------------------------ *)
(* 2. Bijection search                                                 *)
(* ------------------------------------------------------------------ *)

Fixpoint inserts {A : Type} (x : A) (l : list A) : list (list A) :=
  match l with
  | [] => [[x]]
  | y :: l' => (x :: l) :: map (cons y) (inserts x l')
  end.
Fixpoint perms {A : Type} (l : list A) : list (list A) :=
  match l with
  | [] => [[]]
  | x :: l' => flat_map (inserts x) (perms l')
  end.

Definition rows_or_nil {R W : Type} (v : eil_view string string string R W) (e : string)
    : list R :=
  match eil_rows v e with Some l => l | None => [] end.

Fixpoint choices {R1 R2 W1 W2 : Type} (v1 : eil_view string string string R1 W1)
    (v2 : eil_view string string string R2 W2) (ens : list string)
    : list (list (string * list (R1 * R2))) :=
  match ens with
  | [] => [[]]
  | e :: es =>
      let l1 := rows_or_nil v1 e in
      flat_map (fun p => map (fun rest => (e, combine l1 p) :: rest) (choices v1 v2 es))
               (perms (rows_or_nil v2 e))
  end.

Fixpoint assoc_r {R1 R2 : Type} (eqb1 : R1 -> R1 -> bool) (x : R1) (l : list (R1 * R2))
    : option R2 :=
  match l with
  | [] => None
  | (a, b) :: l' => if eqb1 x a then Some b else assoc_r eqb1 x l'
  end.

Definition f_of {R1 R2 : Type} (eqb1 : R1 -> R1 -> bool) (dflt : R2)
    (c : list (string * list (R1 * R2))) (e : string) (x : R1) : R2 :=
  match key_lookup string_dec e c with
  | Some l => match assoc_r eqb1 x l with Some y => y | None => dflt end
  | None => dflt
  end.

Definition all3 (b : bool * bool * bool) : bool :=
  match b with (x, y, z) => x && y && z end.

(* (number of candidate bijections tried, whether one passes iso_b) *)
Definition search {R1 R2 W1 W2 : Type} (S : SCH)
    (v1 : eil_view string string string R1 W1) (v2 : eil_view string string string R2 W2)
    (eqb1 : R1 -> R1 -> bool) (eqb2 : R2 -> R2 -> bool) (vrelb : W1 -> W2 -> bool)
    (dflt : R2) : nat * bool :=
  let cs := choices v1 v2 (nodup string_dec (sch_ens S)) in
  (List.length cs,
   existsb (fun c => all3 (iso_b S v1 v2 eqb1 eqb2 vrelb (f_of eqb1 dflt c))) cs).

(* ------------------------------------------------------------------ *)
(* 3. Eval half                                                        *)
(* ------------------------------------------------------------------ *)

Abbreviation DOUT := (Examples.delta_inst_kit.DOUT).
Abbreviation EOUT := (Examples.eval_inst_kit.EOUT).

Definition dview (d : DOUT) := RDE.rde_delta_view sd sd sd d.
Definition eview2 (o : EOUT) := RDE.rde_eval_view sd sd sd sd sd sd sd sd sd sd sd o.
Definition drow_eqb (r s : DROW) : bool := if delta_row_eq_dec sd r s then true else false.

Definition tq (v : string) (F : MP) := Examples.rel_toquery_kit.tq v F.
Definition evr (Q : QRY) (JT : TB) (JA : TA) (q : QF) := Examples.eval_inst_kit.ev Q JT JA q.

(* the named bijection: delta's row (e', x) of e goes to the eval row
   with the one cell v:= x (toQuery's block for e is {from v: F e}) *)
Definition f_tq (v : string) (e : string) (r : DROW) : EROWk :=
  mk_eval_row e [(v, inl (snd r))].

(* Result of the eval half:
   (kind, dlo_talg = JA, evo_talg = JA, iso_b with f_tq,
    (candidates, some candidate passes)).
   kind: "both finish", "both stop", "BREAK finish: delta ok, eval stops",
   "BREAK finish: delta stops, eval ok", or why a hypothesis failed. *)
Definition half_eval (v : string) (dJ : DEC) (fJ : nat) (q : QF) (F : MP) (IJ : IP)
    : string * bool * bool * (bool * bool * bool) * (nat * bool) :=
  let no := (false, false, (false, false, false), (0, false)) in
  match jrun dJ fJ IJ with
  | None => let '(a, b, c, d) := no in (jstop_str dJ fJ IJ, a, b, c, d)
  | Some (JT, JA) =>
      match tq v F with
      | inr m => let '(a, b, c, d) := no in
                 ("toQuery refused: " ++ Examples.rel_toquery_kit.miss_str (fun s => s) m, a, b, c, d)
      | inl Q =>
          match dl F JT JA, evr Q JT JA q with
          | dl_ok d, ev_ok o =>
              ("both finish", talg_eqb (dlo_talg d) JA, talg_eqb (evo_talg o) JA,
               iso_b (map_src F) (dview d) (eview2 o) drow_eqb rowbk ttm_eqb (f_tq v),
               search (map_src F) (dview d) (eview2 o) drow_eqb rowbk ttm_eqb (mk_eval_row "" []))
          | dl_stop w, ev_stop w' =>
              let '(a, b, c, d) := no in
              ("both stop: delta " ++ dstop_s w ++ "; eval " ++ Examples.eval_inst_kit.estop_str w',
               a, b, c, d)
          | dl_ok _, ev_stop w' =>
              let '(a, b, c, d) := no in
              ("BREAK finish: delta ok, eval stops: " ++ Examples.eval_inst_kit.estop_str w', a, b, c, d)
          | dl_stop w, ev_ok _ =>
              let '(a, b, c, d) := no in
              ("BREAK finish: delta stops, eval ok: " ++ dstop_s w, a, b, c, d)
          end
      end
  end.

(* Row counts per entity of S: (entity, delta view, eval view). *)
Definition sizes_eval (v : string) (dJ : DEC) (fJ : nat) (q : QF) (F : MP) (IJ : IP)
    : list (string * nat * nat) :=
  match jrun dJ fJ IJ with
  | Some (JT, JA) =>
      match tq v F with
      | inl Q =>
          match dl F JT JA, evr Q JT JA q with
          | dl_ok d, ev_ok o =>
              map (fun e => (e, List.length (rows_or_nil (dview d) e),
                             List.length (rows_or_nil (eview2 o) e))) (sch_ens (map_src F))
          | _, _ => []
          end
      | inr _ => []
      end
  | None => []
  end.

(* ------------------------------------------------------------------ *)
(* 4. Co-eval half                                                     *)
(* ------------------------------------------------------------------ *)

Definition tcq (dY : DECY) (fY : nat) (F : MP) := Examples.pi_coquery_kit.tcq dY fY F.

(* The coeval run of the statement: schema expressions nm "T", the
   equations in the order coeval_checked writes them (worder). *)
Definition cv_of (dJ : DEC) (fJ : nat) (o : diverge_opts) (d : DECC) (fuel : nat)
    (red : Z) (req fast : bool) (F : MP) (IJ : IP) (JT : TB) (JA : TA) (Q : QRY) : RESC :=
  let XJ := nm "T" in
  cvt o d fuel (worder dJ fJ XJ XJ Q IJ) red req fast XJ XJ (map_dst F) JT JA Q.

Definition value_rel (jt : list (string * unit)) (S : SCH) (JA : TA) (P : CP)
    : TTM -> TMC -> bool :=
  match dP jt S JA P with
  | built_ok qp => fun w1 w2 =>
      match qp [] w2 (RDE.rde_up w1) with d_equal => true | _ => false end
  | built_refused _ => fun _ _ => false
  end.

(* Result of the co-eval half:
   (kind, dlo_talg = JA, (candidates, some candidate passes),
    talg_iso_check (keeps types, (pairs, disagreements), (atoms, not hit))).
   kind: "both finish", "BREAK: coeval ok, delta stops", or why a
   hypothesis failed (toCoQuery or coeval stops: nothing is claimed). *)
Definition half_coeval (jt : list (string * unit)) (dJ : DEC) (fJ : nat)
    (dY : DECY) (fY : nat) (o : diverge_opts) (d : DECC) (fuel : nat)
    (red : Z) (req fast : bool) (F : MP) (IJ : IP)
    : string * bool * (nat * bool)
      * (bool * (nat * list (string * string * string * string)) * (nat * nat)) :=
  let no_t := (false, (0, []), (0, 0)) in
  match jrun dJ fJ IJ with
  | None => (jstop_str dJ fJ IJ, false, (0, false), no_t)
  | Some (JT, JA) =>
      match tcq dY fY F with
      | cq_fail w => ("toCoQuery stops: " ++ Examples.pi_coquery_kit.cstop_str w, false, (0, false), no_t)
      | cq_ok Q =>
          match cv_of dJ fJ o d fuel red req fast F IJ JT JA Q with
          | cv_stop w => ("coeval stops: " ++ stop_why w, false, (0, false), no_t)
          | cv_ok out =>
              let P := cv_out_pres out in
              let CT := cv_out_tables out in
              let S := map_src F in
              match dl F JT JA with
              | dl_stop w => ("BREAK: coeval ok, delta stops: " ++ dstop_s w, false, (0, false), no_t)
              | dl_ok dd =>
                  ("both finish", talg_eqb (dlo_talg dd) JA,
                   search S (dview dd) (cview CT) drow_eqb Nat.eqb (value_rel jt S JA P) 1000,
                   talg_iso_check jt S JA P)
              end
          end
      end
  end.

Definition sizes_coeval (dJ : DEC) (fJ : nat) (dY : DECY) (fY : nat) (o : diverge_opts)
    (d : DECC) (fuel : nat) (red : Z) (req fast : bool) (F : MP) (IJ : IP)
    : list (string * nat * nat) :=
  match jrun dJ fJ IJ with
  | Some (JT, JA) =>
      match tcq dY fY F with
      | cq_ok Q =>
          match cv_of dJ fJ o d fuel red req fast F IJ JT JA Q, dl F JT JA with
          | cv_ok out, dl_ok dd =>
              map (fun e => (e, List.length (rows_or_nil (dview dd) e),
                             List.length (sat_en sd (cv_out_tables out) e)))
                  (sch_ens (map_src F))
          | _, _ => []
          end
      | cq_fail _ => []
      end
  | None => []
  end.

(* Readable listing of the coeval answer. *)
Definition show_coeval (dJ : DEC) (fJ : nat) (dY : DECY) (fY : nat) (o : diverge_opts)
    (d : DECC) (fuel : nat) (red : Z) (req fast : bool) (F : MP) (IJ : IP) : list string :=
  match jrun dJ fJ IJ with
  | Some (JT, JA) =>
      match tcq dY fY F with
      | cq_ok Q => show_cv (cv_res (cv_of dJ fJ o d fuel red req fast F IJ JT JA Q))
      | cq_fail w => ["toCoQuery stops: " ++ Examples.pi_coquery_kit.cstop_str w]
      end
  | None => [jstop_str dJ fJ IJ]
  end.

Definition show_query (dY : DECY) (fY : nat) (F : MP) : list string :=
  Examples.pi_coquery_kit.show_run (tcq dY fY F).

(* ------------------------------------------------------------------ *)
(* 5. rde_up is eil_up                                                 *)
(* ------------------------------------------------------------------ *)

Lemma rde_up_is_eil_up (u : TTM) :
  RDE.rde_up (Fk1 := string) (Att1 := string) (En2 := string) u
  = eil_up (Fk := string) (En := string) u.
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* 6. Printing                                                         *)
(* ------------------------------------------------------------------ *)

(* the part of a key after its last "/" *)
Fixpoint strip_go (s acc : string) : string :=
  match s with
  | EmptyString => acc
  | String c s' => if Ascii.eqb c "/"%char then strip_go s' "" else strip_go s' (acc ++ String c "")
  end.
Definition strip (s : string) : string := strip_go s "".

Definition strip_line (l : string) : string :=
  match l with
  | String "a" (String "t" (String "t" (String " " rest))) => "att " ++ strip rest
  | _ => l
  end.

(* Prints a source schema whose keys are "Entity/name" as CQL writes it. *)
Definition sh_strip : shows string string string string string string string string string :=
  mk_shows str_id str_id str_id str_id strip strip str_id str_id str_id.

Definition delta_lines (name : string) (F : MP) (JT : TB) (JA : TA) : list string :=
  match dl F JT JA with
  | dl_ok d => Examples.delta_inst_kit.out_lines string sd (fun s => s) name (map_src F) d
  | dl_stop w => ["error delta: " ++ dstop_s w]
  end.

Definition eval_lines (name v : string) (q : QF) (F : MP) (JT : TB) (JA : TA) : list string :=
  match tq v F with
  | inr m => ["error toQuery: " ++ Examples.rel_toquery_kit.miss_str (fun s => s) m]
  | inl Q =>
      match evr Q JT JA q with
      | ev_ok o => Examples.eval_inst_kit.out_lines name (map_src F) o
      | ev_stop w => ["error eval: " ++ Examples.eval_inst_kit.estop_str w]
      end
  end.

Definition coeval_lines (name : string) (dJ : DEC) (fJ : nat) (dY : DECY) (fY : nat)
    (o : diverge_opts) (d : DECC) (fuel : nat) (red : Z) (req fast : bool)
    (F : MP) (IJ : IP) (JT : TB) (JA : TA) : list string :=
  match tcq dY fY F with
  | cq_fail w => ["error toCoQuery: " ++ Examples.pi_coquery_kit.cstop_str w]
  | cq_ok Q =>
      match cv_of dJ fJ o d fuel red req fast F IJ JT JA Q with
      | cv_ok out => Examples.eval_coeval_kit.out_lines name out
      | cv_stop w => ["error coeval: " ++ stop_why w]
      end
  end.

(* The three instances of the program
     instance dname = delta F J
     instance ename = eval (toQuery F) J
     instance cname = coeval (toCoQuery F) J
   in the comparison format, attribute keys stripped. One error line
   when J itself stops. *)
Definition three_lines (dname ename cname v : string) (q : QF) (dJ : DEC) (fJ : nat)
    (dY : DECY) (fY : nat) (o : diverge_opts) (d : DECC) (fuel : nat) (red : Z)
    (req fast : bool) (F : MP) (IJ : IP) : list string :=
  match jrun dJ fJ IJ with
  | None => ["error " ++ jstop_str dJ fJ IJ]
  | Some (JT, JA) =>
      map strip_line
        (delta_lines dname F JT JA ++ eval_lines ename v q F JT JA
         ++ coeval_lines cname dJ fJ dY fY o d fuel red req fast F IJ JT JA)
  end.

(* Input lines for the three declarations (no options on any node). *)
Definition three_expr_lines (dname ename cname fname jname : string) : list string :=
  Examples.base_option_values_nkit.expr_lines ["delta"; fname; jname] ["instance"; dname] []
  ++ Examples.base_option_values_nkit.expr_lines ["eval"; jname] ["instance"; ename] []
  ++ Examples.base_option_values_nkit.expr_lines ["toQuery"; fname] ["instance"; ename; "eval"] []
  ++ Examples.base_option_values_nkit.expr_lines ["coeval"; jname] ["instance"; cname] []
  ++ Examples.base_option_values_nkit.expr_lines ["toCoQuery"; fname] ["instance"; cname; "coeval"] [].

(* The question function q: J's own decider on its whole collage, as
   CQL's J.dp() (eval_inst_kit.iq); never asked by toQuery's queries
   (no WHERE), so any q gives the same answer. *)
Definition qJ (dJ : DEC) (fJ : nat) (IJ : IP) : QF :=
  match Examples.eval_inst_kit.iq dJ fJ IJ with
  | Some q => q
  | None => fun _ _ _ => d_undecided (dr_cannot "no decider")
  end.
Definition qnever : QF := fun _ _ _ => d_undecided (dr_cannot "never").
