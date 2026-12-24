(* Shared helpers for the examples of piece pi-fk-sound. Not an example by itself. Nothing here is used by the spec.
   All carriers are strings.

   Contents
   1. The deciders. dIr is pi_inst_kit's dIauto; dYr is dYauto with
      base_talg's empty_set_eq_dec for y(t)'s labelled nulls, the
      equality test pu_setting_pi itself passes, so that
      pu_decider_right can be proved for it (pi_fk_sound_proved.v).
   2. pfs: the spec's pfs_eval at string carriers.
   3. fs_lines: for an input (java, listing, deciders, fuel, size, M, I),
      run pi_inst; for every row (t, j) that pu_row reads (the first
      part named t, every j of it) and every equation e of T with
      sch_eq_en e = t, evaluate both sides with pfs and judge the two
      values as pu_val_same does: rows by equality; terms by pi-universal
      kit's eqI (I's auto decider on pu_th_with's collage; "equal" read
      as provable, which is right exactly when that decider answers
      rightly, as pu_setting_pi assumes). Each check gives one line;
      a summary line counts them. *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_decide_auto
  Spec.base_decide_free Spec.pi_inst Spec.pi_universal Spec.pi_fk_sound
  Examples.base_schema_kit Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit Examples.pi_universal_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Deciders *)
Definition dIr : DEC := fun fuel Z =>
  auto_decider sd sd sd sd sd sd sd sd sd fuel (col_to_kb Z).
Definition dYr : DECY := fun fuel Z =>
  auto_decider sd sd sd sd sd pi_unit_eq_dec empty_set_eq_dec sd sd fuel (col_to_kb Z).

(* A decider that is built and never decides: right by definition
   (answers_right asks nothing of an undecided answer). *)
Definition dIsilent : DEC := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "silent")).
Definition dYsilent : DECY := fun _ _ => built_ok (fun _ _ _ => d_undecided (dr_cannot "silent")).
(* A decider that answers d_equal only on two identical terms, and is
   undecided otherwise (right whenever identical terms are provable). *)
Definition dIsyn : DEC := fun _ _ =>
  built_ok (fun _ l r => if term_eqb sd sd sd sd sd sd sd sd l r then d_equal
                         else d_undecided (dr_cannot "syntactic")).
(* Lying deciders (break pu_decider_right on purpose). *)
Definition dIall_eq : DEC := fun _ _ => built_ok (fun _ _ _ => d_equal).

(* 2. pfs_eval at string carriers *)
Abbreviation STMT := (sch_term string string string string string string).
Abbreviation FSRUN := (pu_run string string string string string string string
                         Empty_set Empty_set string (pu_val string TM)).
Definition pfs (o : POUT) (x : string) (r : string * nat) (u : STMT) : FSRUN :=
  pfs_eval sd sd sd sd o x r u.

Definition fs_val_str (v : pu_val string TM) : string :=
  match v with pv_row r => "row " ++ cell_row r | pv_tm u => ishow u end.

Definition fs_stop_str (w : pu_stop string string string string string string string
                              Empty_set Empty_set string) : string :=
  match w with
  | pus_variable v => "variable " ++ v
  | pus_not_row _ => "not a row" | pus_not_value _ => "not a value"
  | pus_no_fk r k => "no fk " ++ k ++ " at " ++ cell_row r
  | pus_no_att r a => "no att " ++ a ++ " at " ++ cell_row r
  | _ => "other stop"
  end.

Definition fs_run_str (r : FSRUN) : string :=
  match r with pu_ok v => fs_val_str v | pu_fail w => "FAIL(" ++ fs_stop_str w ++ ")" end.

Fixpoint sshow (t : STMT) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ c _ => c
  | t_sym _ _ _ _ _ _ _ _ f xs =>
      match xs with [] => f | _ => f ++ "(" ++ String.concat "," (map sshow xs) ++ ")" end
  | t_fk _ _ _ _ _ _ _ _ k a => sshow a ++ "." ++ k
  | t_att _ _ _ _ _ _ _ _ a u => sshow u ++ "." ++ a
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  | t_sk _ _ _ _ _ _ _ _ s => match s with end
  end.

Definition seq_str (e : SEQ) : string :=
  "forall " ++ sch_eq_var e ++ ":" ++ sch_eq_en e ++ ". " ++ sshow (sch_eq_lhs e)
  ++ " = " ++ sshow (sch_eq_rhs e).

(* The judgment of pu_val_same, read through eqI. *)
Definition fs_same (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT)
    (a b : pu_val string TM) : bool :=
  match a, b with
  | pv_row r, pv_row r' => rowb r r'
  | pv_tm u, pv_tm u' => eqI java fuel I o u u'
  | _, _ => false
  end.

(* Distinct entity names in order: pu_row reads the first part of each. *)
Fixpoint uniq (seen : list string) (l : list string) : list string :=
  match l with
  | [] => []
  | x :: l' => if existsb (String.eqb x) seen then uniq seen l' else x :: uniq (x :: seen) l'
  end.

Definition fs_rows (o : POUT) : list (string * nat) :=
  flat_map (fun t => match pu_part sd o t with
                     | Some P => map (fun j => (t, j)) (List.seq 0 (List.length (pp_elems P)))
                     | None => []
                     end) (uniq [] (map pp_en (po_parts o))).

(* One line per (row, equation); true when the conclusion holds there. *)
Definition fs_one (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT)
    (r : string * nat) (e : SEQ) : bool * string :=
  let l := pfs o (sch_eq_var e) r (sch_eq_lhs e) in
  let rr := pfs o (sch_eq_var e) r (sch_eq_rhs e) in
  let ok := match l, rr with
            | pu_ok a, pu_ok b => fs_same java fuel I o a b
            | _, _ => false
            end in
  (ok, (if ok then "ok   " else "FAILS ") ++ cell_row r ++ " [" ++ seq_str e ++ "]: "
       ++ fs_run_str l ++ " vs " ++ fs_run_str rr).

Definition fs_checks (java : list (string * string)) (fuel : nat) (M : MP) (I : IP) (o : POUT)
    : list (bool * string) :=
  flat_map (fun r =>
    map (fs_one java fuel I o r)
        (filter (fun e => String.eqb (sch_eq_en e) (fst r)) (sch_eqs (map_dst M))))
    (fs_rows o).

Definition fs_lines (java : list (string * string)) (enum : string -> option (list string))
    (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : list string :=
  match pije java enum dI dY fuel size M I with
  | pi_fail w => ["Pi stopped: " ++ pstop_str w]
  | pi_ok o =>
      let cs := fs_checks java fuel M I o in
      ("rows: " ++ String.concat ", " (map cell_row (fs_rows o))
       ++ "; checks " ++ nat_str (List.length cs) ++ ", failing "
       ++ nat_str (List.length (filter (fun c => negb (fst c)) cs)))
      :: map snd cs
  end.

(* Pi's tables as text (rows, fk and att cells), for reading. *)
Definition fs_tables (java : list (string * string)) (enum : string -> option (list string))
    (dI : DEC) (dY : DECY) (fuel size : nat) (M : MP) (I : IP) : list string :=
  match pije java enum dI dY fuel size M I with
  | pi_fail w => ["Pi stopped: " ++ pstop_str w]
  | pi_ok o =>
      map (fun p => "fks " ++ cell_row (fst p) ++ ": "
                    ++ String.concat ", " (map (fun q => fst q ++ "->" ++ cell_row (snd q)) (snd p)))
          (po_fks o)
      ++ map (fun p => "atts " ++ cell_row (fst p) ++ ": "
                    ++ String.concat ", " (map (fun q => fst q ++ "=" ++ ishow (snd q)) (snd p)))
          (po_atts o)
      ++ flat_map part_lines (po_parts o)
  end.

(* The well-formedness checks of pu_setting_pi's Prop parts (sch_wf,
   map_wf, inst_wf), computed with the checkers (whose
   correctness is proved: sch_check_correct_proof,...). *)
Definition fs_wf (java : list (string * string)) (M : MP) (I : IP) : list string :=
  firstn 4 (wf_lines java M I I).

(* 4. NoDup on a concrete list of strings, by computation (the
   statement asks NoDup of both entity lists). *)
Fixpoint nodup_strb (l : list string) : bool :=
  match l with
  | [] => true
  | x :: l' => negb (existsb (String.eqb x) l') && nodup_strb l'
  end.
Lemma nodup_strb_ok : forall l, nodup_strb l = true -> List.NoDup l.
Proof.
  induction l as [|x l IH]; simpl; intro H; [constructor|].
  apply andb_prop in H as [H1 H2]. constructor; [|exact (IH H2)].
  intro Hin. apply Bool.negb_true_iff in H1.
  assert (E : existsb (String.eqb x) l = true)
    by (apply existsb_exists; exists x; split; [exact Hin|apply String.eqb_refl]).
  rewrite E in H1. discriminate.
Qed.
Lemma nodup_strb_bad : forall l, List.NoDup l -> nodup_strb l = true.
Proof.
  induction l as [|x l IH]; simpl; intro H; [reflexivity|].
  inversion H as [|? ? Hn Hd]; subst.
  rewrite (IH Hd), andb_true_r. apply Bool.negb_true_iff.
  destruct (existsb (String.eqb x) l) eqn:E; [|reflexivity].
  apply existsb_exists in E as [y [Hy Ey]]. apply String.eqb_eq in Ey. subst y.
  contradiction.
Qed.
