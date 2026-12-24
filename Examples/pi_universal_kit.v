(* Shared helpers for the examples of piece pi-universal. Not an example by itself; the other pi_universal_*.v files
   import it. Nothing
   here is used by the spec. All carriers are strings.

   Contents
   1. The spec's functions at string carriers: flat (pu_flat), ev
      (pu_eval), sortI (pu_sortI), prow (pu_row), precomp (pu_precomp).
   2. Boolean versions of the spec's propositions on one input. The
      spec's "provably equal in I" (pu_eqI) is read through the auto
      decider dIauto built, per question u = v, on the collage of
      pu_th_with: pi_dec_collage I (po_declared o ++ the accepted
      external values of u and v) (eqI). "equal" is taken as provable,
      anything else as not. That is right exactly when dIauto answers
      rightly on that collage (pu_decider_right, assumed of dIauto as in
      the pi-inst examples) and decides every question asked. Sorts are
      computed exactly (pu_sortI computes, with the same declaring).
   3. Enumeration: every h: J -> Pi_M(I) whose generators go to rows of
      Pi and whose nulls go to listed values (po_values) or to extra
      terms named by the example; every f: Delta_M(J) -> I whose
      generators go to representatives of I's rows and whose nulls go to
      listed values or extra terms. The four clauses of pu_bijection are
      checked over these finite lists only: a "true" says nothing about
      transforms outside them; a "false" comes with the witness.
   4. Naturality: for one k: J' -> J, pu_precomp, Delta_M(k)
      (Spec.delta_trans.delta_trans) and the comparison of pu_natural_J.
   5. Printing. *)

From Stdlib Require Import List String Bool PeanoNat.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_sig
  Spec.base_typeside Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_decide_auto Spec.delta_inst Spec.delta_trans Spec.pi_inst
  Spec.base_term_type Spec.base_instance_check Spec.base_schema_check
  Spec.base_mapping_check Spec.pi_universal
  Examples.base_schema_kit Examples.base_saturate_kit Examples.base_talg_kit
  Examples.delta_inst_kit Examples.pi_inst_kit.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

(* 1. Types and the spec's functions *)
Abbreviation PH := (pu_hom string string string TM).
Abbreviation DP := (inst_pres string string string string string string DROW TGEN string).
Abbreviation TFD := (transform string string string string string string DROW TGEN
                      string string string).
Abbreviation PUV := (pu_val string TM).
Abbreviation PURUN A := (pu_run string string string string string string string string
                          string string A).
Abbreviation DTOUT := (delta_trans_out string string string string string string
                         string string string string).
Abbreviation DTRUN := (delta_trans_run string string string string string string
                         string string string string string string string string
                         DTOUT).
Abbreviation TFJ := (transform string string string string string string string string
                      string string string).

Definition mk_ph (gs : list (string * (string * nat))) (ss : list (string * TM)) : PH :=
  mk_pu_hom gs ss.

Definition flat (I : IP) (o : POUT) (JT : TB) (D : DP) (h : PH) : PURUN TFD :=
  pu_flat sd sd sd sd sd sd I o JT D h.
Definition ev (o : POUT) (h : PH) (t : TM) : PURUN PUV :=
  pu_eval sd sd sd sd sd o h t.
Definition sortI (java : list (string * string)) (I : IP) (o : POUT) (u : TM)
    : option (string + string) :=
  pu_sortI java jtest2 sd sd sd sd sd sd sd sd sd I o u.
Definition prow (o : POUT) (r : string * nat) : option PELEM := pu_row sd o r.
Definition precomp (o : POUT) (K : IP) (h : PH) (k : TFJ) : PURUN PH :=
  pu_precomp sd sd sd sd sd sd sd o K h k.

Definition drd := delta_row_eq_dec (En1:=string) sd.
Definition ygd := talg_gen_eq_dec (Sk:=string) (Att:=string) sd sd.

(* Delta_M(J) of a presentation J on T, through the kits (J's decider
   dIauto). *)
Inductive jrun : Type :=
| jr_stop (why : string)
| jr_ok (JT : TB) (JA : TA) (DJ : DOUT).

Definition jof (fuel : nat) (M : MP) (J : IP) : jrun :=
  match sat dIauto fuel J with
  | run_stop w => jr_stop ("saturating J: " ++ stop_str w)
  | run_ok JT =>
      match ta_of (map_dst M) (inst_collage J) JT with
      | ta_stop w => jr_stop ("type algebra of J: " ++ tstop_str w)
      | ta_ok JA =>
          match dlg string sd M JT JA with
          | dl_stop _ => jr_stop "Delta_M(J) stopped"
          | dl_ok DJ => jr_ok JT JA DJ
          end
      end
  end.

(* 2. Boolean versions *)
Definition dpI (fuel : nat) (I : IP) (o : POUT) : DPI :=
  dIauto fuel (pi_dec_collage I (po_declared o)).

Definition eqb_I (dp : DPI) (u v : TM) : bool := is_equal (ask dp [] u v).

(* The spec's pu_eqI: the question u = v is asked of
   a decider built on pu_th_with's collage, i.e. I's collage with
   po_declared o and the accepted external values of u and v declared
   (pi_dec_collage I (po_declared o ++ pu_term_values... [u; v])).
   eqb_I/dpI above (plain po_declared) are kept only for the counit
   printing of section 6, which does not judge the statement. *)
Definition isorts (I : IP) : list string :=
  sig_sorts (col_sig (inst_collage I)).
Definition dpI_with (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT)
    (ts : list TM) : DPI :=
  dIauto fuel (pi_dec_collage I (List.app (po_declared o)
                                  (pu_term_values java jtest2 sd (isorts I) ts))).
Definition eqI (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (u v : TM) : bool :=
  is_equal (ask (dpI_with java fuel I o [u; v]) [] u v).
Definition undecI (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (u v : TM) : bool :=
  match ask (dpI_with java fuel I o [u; v]) [] u v with d_undecided _ => true | _ => false end.
Definition undecided_I (dp : DPI) (u v : TM) : bool :=
  match ask dp [] u v with d_undecided _ => true | _ => false end.

Definition rowb (a b : string * nat) : bool := if sn_dec a b then true else false.

Definition sort_ty (s : option (string + string)) (ty : string) : bool :=
  match s with Some (inl ty') => String.eqb ty ty' | _ => false end.
Definition sort_en (s : option (string + string)) (en : string) : bool :=
  match s with Some (inr en') => String.eqb en en' | _ => false end.

Definition val_same_b (dp : TM -> TM -> bool) (a b : PUV) : bool :=
  match a, b with
  | pv_row r, pv_row r' => rowb r r'
  | pv_tm u, pv_tm u' => dp u u'
  | _, _ => false
  end.

(* pu_hom_valid *)
Definition hom_valid_b (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (J : IP) (h : PH) : bool :=
  let dp := eqI java fuel I o in
  forallb (fun p =>
    match key_lookup sd (fst p) (ph_gens h) with
    | Some r => String.eqb (fst r) (snd p)
                && match prow o r with Some _ => true | None => false end
    | None => false
    end) (inst_gens J)
  && forallb (fun p =>
    match key_lookup sd (fst p) (ph_sks h) with
    | Some u => sort_ty (sortI java I o u) (snd p)
    | None => false
    end) (inst_sks J)
  && forallb (fun e =>
    match ev o h (ieq_lhs e), ev o h (ieq_rhs e) with
    | pu_ok a, pu_ok b => val_same_b dp a b
    | _, _ => false
    end) (inst_eqs J).

(* pu_hom_same *)
Definition hom_same_b (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (J : IP) (h1 h2 : PH) : bool :=
  let dp := eqI java fuel I o in
  forallb (fun p =>
    match key_lookup sd (fst p) (ph_gens h1), key_lookup sd (fst p) (ph_gens h2) with
    | Some r1, Some r2 => rowb r1 r2
    | _, _ => false
    end) (inst_gens J)
  && forallb (fun p =>
    match key_lookup sd (fst p) (ph_sks h1), key_lookup sd (fst p) (ph_sks h2) with
    | Some u1, Some u2 => dp u1 u2
    | _, _ => false
    end) (inst_sks J).

(* pu_flat_valid_tf (the source and target are not compared: every f
   built here has source D and target I by construction, and pu_flat
   builds Build_transform D I...). *)
Definition tf_valid_b (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (D : DP) (f : TFD) : bool :=
  let dp := eqI java fuel I o in
  forallb (fun p =>
    match tf_gen_img drd f (fst p) with
    | Some u => sort_en (sortI java I o u) (snd p)
    | None => false
    end) (inst_gens D)
  && forallb (fun p =>
    match tf_sk_img ygd f (fst p) with
    | Some u => sort_ty (sortI java I o u) (snd p)
    | None => false
    end) (inst_sks D)
  && forallb (fun e =>
    match tf_apply drd ygd f (ieq_lhs e), tf_apply drd ygd f (ieq_rhs e) with
    | inl l, inl r => dp l r
    | _, _ => false
    end) (inst_eqs D).

(* pu_flat_same_tf *)
Definition tf_same_b (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (D : DP) (f1 f2 : TFD) : bool :=
  let dp := eqI java fuel I o in
  forallb (fun p =>
    match tf_gen_img drd f1 (fst p), tf_gen_img drd f2 (fst p) with
    | Some u1, Some u2 => dp u1 u2
    | _, _ => false
    end) (inst_gens D)
  && forallb (fun p =>
    match tf_sk_img ygd f1 (fst p), tf_sk_img ygd f2 (fst p) with
    | Some u1, Some u2 => dp u1 u2
    | _, _ => false
    end) (inst_sks D).

(* 3. Enumeration *)
Fixpoint choices {A B : Type} (l : list (A * list B)) : list (list (A * B)) :=
  match l with
  | [] => [[]]
  | (a, bs) :: l' =>
      let rest := choices l' in
      flat_map (fun b => map (fun r => (a, b) :: r) rest) bs
  end.

Definition nrows (o : POUT) (t : string) : nat :=
  match pu_part sd o t with Some P => List.length (pp_elems P) | None => 0 end.

(* The values Pi listed for type ty. *)
Definition vals_of (o : POUT) (ty : string) : list TM :=
  match po_values o with
  | Some vs => match key_lookup sd ty vs with Some l => l | None => [] end
  | None => []
  end.

(* extra ty: terms of I the example adds as candidates at type ty. *)
Definition homs (o : POUT) (extra : string -> list TM) (J : IP) : list PH :=
  let gch := map (fun p => (fst p, map (fun j => (snd p, j)) (List.seq 0 (nrows o (snd p)))))
                 (inst_gens J) in
  let sch := map (fun p => (fst p, List.app (vals_of o (snd p)) (extra (snd p)))) (inst_sks J) in
  flat_map (fun gs => map (fun ss => mk_ph gs ss) (choices sch)) (choices gch).

Definition reprs (IT : TB) (en : string) : list TM :=
  flat_map (fun x => match sat_repr IT x with Some u => [u] | None => [] end)
           (sat_en sd IT en).

Definition tfs (I : IP) (IT : TB) (o : POUT) (extra : string -> list TM) (D : DP) : list TFD :=
  let gch := map (fun p => (fst p, reprs IT (snd p))) (inst_gens D) in
  let sch := map (fun p => (fst p, List.app (vals_of o (snd p)) (extra (snd p)))) (inst_sks D) in
  flat_map (fun gs => map (fun ss => Build_transform D I gs ss) (choices sch)) (choices gch).

(* 5. Printing (used by the checks' witnesses) *)
Definition ph_str (h : PH) : string :=
  "h{" ++ String.concat ", " (map (fun p => fst p ++ "->" ++ cell_row (snd p)) (ph_gens h))
  ++ (match ph_sks h with [] => "" | _ => "; " end)
  ++ String.concat ", " (map (fun p => fst p ++ "->" ++ ishow (snd p)) (ph_sks h)) ++ "}".

Definition tfd_str (f : TFD) : string :=
  "f{" ++ String.concat ", " (map (fun p => row_str (fst p) ++ "->" ++ ishow (snd p)) (tf_gens f))
  ++ (match tf_sks f with [] => "" | _ => "; " end)
  ++ String.concat ", " (map (fun p => gen_null (fst p) ++ "->" ++ ishow (snd p)) (tf_sks f)) ++ "}".

Definition pus_str (w : pu_stop string string string string string string string string
                             string string) : string :=
  match w with
  | pus_variable _ => "variable" | pus_no_gen_img g => "no image for generator " ++ g
  | pus_no_sk_img s => "no image for null " ++ s
  | pus_not_row _ => "not a row" | pus_not_value _ => "not a value"
  | pus_no_fk r k => "no fk " ++ k ++ " at " ++ cell_row r
  | pus_no_att r a => "no att " ++ a ++ " at " ++ cell_row r
  | pus_no_repr x => "no representative for row " ++ nat_str x
  | pus_no_part t => "no part " ++ t | pus_no_row r => "no row " ++ cell_row r
  | pus_no_y_gen t => "no y-generator row at " ++ t
  | pus_no_gen_value r g => "no image of " ++ row_str g ++ " at " ++ cell_row r
  | pus_k_no_gen_img => "k: no generator image" | pus_k_no_sk_img => "k: no null image"
  end.

Definition flat_str (r : PURUN TFD) : string :=
  match r with pu_ok f => tfd_str f | pu_fail w => "FAIL " ++ pus_str w end.

(* 2'. The four clauses over the enumerated lists. *)
Record report := mk_report {
  rp_homs : nat;          (* candidate h *)
  rp_valid_homs : nat;    (* valid h *)
  rp_tfs : nat;           (* candidate f *)
  rp_valid_tfs : nat;     (* valid f *)
  rp_c1 : list string;    (* valid h whose flat fails or is not valid *)
  rp_c2 : list string;    (* same h, flats not same *)
  rp_c3 : list string;    (* flats same, h not same *)
  rp_c4 : list string     (* valid f no valid h's flat equals *)
}.

Definition pairs {A : Type} (l : list A) : list (A * A) :=
  flat_map (fun a => map (fun b => (a, b)) l) l.

Definition check (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (J : IP) (JT : TB) (DJ : DOUT)
    (extraJ extraI : string -> list TM) : report :=
  let D := dlo_pres DJ in
  let hs := homs o extraJ J in
  let vhs := filter (hom_valid_b java fuel I o J) hs in
  let fl := map (fun h => (h, flat I o JT D h)) vhs in
  let fs := match sat dIauto fuel I with run_ok IT => tfs I IT o extraI D | run_stop _ => [] end in
  let vfs := filter (tf_valid_b java fuel I o D) fs in
  mk_report (List.length hs) (List.length vhs) (List.length fs) (List.length vfs)
    (flat_map (fun p => match snd p with
                        | pu_ok f => if tf_valid_b java fuel I o D f then []
                                     else ["flat not valid: " ++ ph_str (fst p) ++ " => " ++ tfd_str f]
                        | pu_fail w => ["flat failed: " ++ ph_str (fst p) ++ ": " ++ pus_str w]
                        end) fl)
    (flat_map (fun q => match snd (fst q), snd (snd q) with
       | pu_ok f1, pu_ok f2 =>
           if hom_same_b java fuel I o J (fst (fst q)) (fst (snd q)) && negb (tf_same_b java fuel I o D f1 f2)
           then [ph_str (fst (fst q)) ++ " ~ " ++ ph_str (fst (snd q)) ++ " but flats differ"] else []
       | _, _ => [] end) (pairs fl))
    (flat_map (fun q => match snd (fst q), snd (snd q) with
       | pu_ok f1, pu_ok f2 =>
           if tf_same_b java fuel I o D f1 f2 && negb (hom_same_b java fuel I o J (fst (fst q)) (fst (snd q)))
           then [ph_str (fst (fst q)) ++ " /~ " ++ ph_str (fst (snd q)) ++ " but flats same: "
                 ++ tfd_str f1] else []
       | _, _ => [] end) (pairs fl))
    (flat_map (fun f =>
       if existsb (fun p => match snd p with pu_ok f' => tf_same_b java fuel I o D f' f | _ => false end) fl
       then [] else ["no h for " ++ tfd_str f]) vfs).

Definition report_lines (r : report) : list string :=
  [ "homs " ++ nat_str (rp_homs r) ++ ", valid " ++ nat_str (rp_valid_homs r)
    ++ "; tfs " ++ nat_str (rp_tfs r) ++ ", valid " ++ nat_str (rp_valid_tfs r);
    "c1 (flat of valid h valid): " ++ (match rp_c1 r with [] => "ok" | _ => "FAILS" end);
    "c2 (same h, same flat): " ++ (match rp_c2 r with [] => "ok" | _ => "FAILS" end);
    "c3 (same flat, same h): " ++ (match rp_c3 r with [] => "ok" | _ => "FAILS" end);
    "c4 (onto): " ++ (match rp_c4 r with [] => "ok" | _ => "FAILS" end) ]
  ++ rp_c1 r ++ rp_c2 r ++ rp_c3 r ++ rp_c4 r.

Definition dshow' (t : term string string string string string DROW TGEN string) : string :=
  term_fold (fun x => "var:" ++ x) (fun o _ => o)
    (fun f xs => match xs with [] => f | _ => f ++ "(" ++ String.concat "," xs ++ ")" end)
    (fun k x => x ++ "." ++ k) (fun a x => x ++ "." ++ a)
    (fun g => row_str g) (fun s => gen_null s) t.

(* Everything in one call: Pi, J, the run of each, the check. *)
Definition run_all (java : list (string * string)) (enum : string -> option (list string))
    (fuel size : nat) (M : MP) (I : IP) (J : IP) (extraJ extraI : string -> list TM)
    : list string :=
  match pije java enum dIauto dYauto fuel size M I with
  | pi_fail w => ["Pi stopped: " ++ pstop_str w]
  | pi_ok o =>
      match jof fuel M J with
      | jr_stop why => ["J: " ++ why]
      | jr_ok JT JA DJ =>
          ["Pi rows: " ++ String.concat ", " (map (fun p => fst p ++ "=" ++ nat_str (snd p))
                                                  (n_rows (pi_ok o)))]
          ++ values_lines o
          ++ map (fun p => "D gen " ++ row_str (fst p) ++ " : " ++ snd p) (inst_gens (dlo_pres DJ))
          ++ map (fun p => "D null " ++ gen_null (fst p) ++ " : " ++ snd p) (inst_sks (dlo_pres DJ))
          ++ map (fun e => "D eq " ++ dshow' (ieq_lhs e) ++ " = " ++ dshow' (ieq_rhs e))
                 (inst_eqs (dlo_pres DJ))
          ++ report_lines (check java fuel I o J JT DJ extraJ extraI)
      end
  end.

(* The flat of each listed h, valid or not, for reading. *)
Definition flats (java : list (string * string)) (enum : string -> option (list string))
    (fuel size : nat) (M : MP) (I : IP) (J : IP) (extraJ : string -> list TM) : list string :=
  match pije java enum dIauto dYauto fuel size M I, jof fuel M J with
  | pi_ok o, jr_ok JT _ DJ =>
      map (fun h => ph_str h ++ (if hom_valid_b java fuel I o J h then " (valid)" else " (not valid)")
                    ++ " => " ++ flat_str (flat I o JT (dlo_pres DJ) h))
          (homs o extraJ J)
  | _, _ => ["no run"]
  end.

(* The well-formedness checkers of the spec on the inputs (inst_check,
   sch_check, map_check), for the settings. *)
Definition wf_lines (java : list (string * string)) (M : MP) (I J : IP) : list string :=
  let ok_i (r : inst_check_result string string string string string string string string string string) :=
    match r with inst_ok => "ok" | inst_bad _ => "BAD" end in
  let ok_s (r : sch_check_result string string string string string string string string) :=
    match r with sch_ok => "ok" | sch_bad _ => "BAD" end in
  [ "sch_check S: " ++ ok_s (sch_check java jtest2 sd sd sd sd sd sd (map_src M));
    "sch_check T: " ++ ok_s (sch_check java jtest2 sd sd sd sd sd sd (map_dst M));
    "map_check M: " ++ match map_check java jtest2 "v" sd sd sd sd sd sd sd sd sd sd M with
                       | map_ok => "ok" | map_bad _ => "BAD" end;
    "inst_check I: " ++ ok_i (inst_check java jtest2 sd sd sd sd sd sd sd sd I);
    "inst_check J: " ++ ok_i (inst_check java jtest2 sd sd sd sd sd sd sd sd J) ].

(* 4. Naturality (pu_natural_J) for one k: J' -> J, over every valid h
   listed by homs: the lines name each mismatch or failure; [] means the
   conclusion held for every such h. *)
Definition dtrans (M : MP) (k : TFJ) (KT : TB) (KA : TA) (JT : TB) (JA : TA) : DTRUN :=
  delta_trans string string string string string string string string string string
    string string string string sd sd sd sd sd sd sd sd sd sd sd sd sd sd M k KT KA JT JA.

Definition nat_one (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT) (M : MP) (J K : IP) (k : TFJ) (h : PH)
    : list string :=
  let dp := eqI java fuel I o in
  match jof fuel M J, jof fuel M K with
  | jr_ok JT JA DJ, jr_ok KT KA DK =>
      match flat I o JT (dlo_pres DJ) h, precomp o K h k, dtrans M k KT KA JT JA with
      | pu_ok f, pu_ok hk, dtr_ok dk =>
          match flat I o KT (dlo_pres DK) hk with
          | pu_ok fk =>
              flat_map (fun p =>
                match tf_gen_img drd (dto_trans dk) (fst p), tf_gen_img drd fk (fst p) with
                | Some w, Some u1 =>
                    match tf_apply drd ygd f w with
                    | inl u2 => if dp u1 u2 then []
                                else [ph_str h ++ ": at " ++ row_str (fst p) ++ ": " ++ ishow u1 ++ " vs " ++ ishow u2]
                    | inr _ => [ph_str h ++ ": h^b does not apply at " ++ row_str (fst p)]
                    end
                | _, _ => [ph_str h ++ ": missing image at " ++ row_str (fst p)]
                end) (inst_gens (dlo_pres DK))
              ++ flat_map (fun p =>
                match tf_sk_img ygd (dto_trans dk) (fst p), tf_sk_img ygd fk (fst p) with
                | Some w, Some u1 =>
                    match tf_apply drd ygd f w with
                    | inl u2 => if dp u1 u2 then []
                                else [ph_str h ++ ": at " ++ gen_null (fst p) ++ ": " ++ ishow u1 ++ " vs " ++ ishow u2]
                    | inr _ => [ph_str h ++ ": h^b does not apply at " ++ gen_null (fst p)]
                    end
                | _, _ => [ph_str h ++ ": missing image at " ++ gen_null (fst p)]
                end) (inst_sks (dlo_pres DK))
          | pu_fail w => [ph_str h ++ ": (h o k)^b failed: " ++ pus_str w]
          end
      | pu_ok _, pu_fail w, _ => [ph_str h ++ ": h o k failed: " ++ pus_str w]
      | pu_ok _, _, dtr_stop _ => ["Delta_M(k) stopped"]
      | pu_fail w, _, _ => [ph_str h ++ ": h^b failed: " ++ pus_str w]
      end
  | _, _ => ["J or J' did not finish"]
  end.

Definition nat_all (java : list (string * string)) (enum : string -> option (list string))
    (fuel size : nat) (M : MP) (I : IP) (J K : IP) (k : TFJ) (extraJ : string -> list TM)
    : list string :=
  match pije java enum dIauto dYauto fuel size M I with
  | pi_fail w => ["Pi stopped: " ++ pstop_str w]
  | pi_ok o =>
      let vhs := filter (hom_valid_b java fuel I o J) (homs o extraJ J) in
      ("valid h: " ++ nat_str (List.length vhs))
      :: flat_map (fun h => List.app (
           match precomp o K h k with
           | pu_ok hk => [ph_str h ++ " o k = " ++ ph_str hk
                          ++ (if hom_valid_b java fuel I o K hk then " (valid)" else " (NOT VALID)")]
           | pu_fail w => [ph_str h ++ " o k failed: " ++ pus_str w]
           end) (nat_one java fuel I o M J K k h)) vhs
  end.

(* 6. The counit, for the comparison with Java CQL.
   CQL's `counit_query (toCoQuery F) I: coeval (toCoQuery F) (pi F I) -> I`
   is eps = h^b for h the identity of Pi_M(I). Pi_M(I) is a POUT, not a
   presentation, so pi_J builds a presentation J of it: one generator
   "r<t><j>" per row (t, j), its foreign keys, and its attribute values,
   where a closed value is kept and any other value (a term of I's type
   algebra) becomes a labelled null of J, one per value as printed
   (vstr_g); pi_h is the identity-like h: r<t><j> -> (t, j), each null to
   its value. Then counit_lines prints pu_flat of it as a transform
   in the comparison format: the source is Delta_M(J) (delta_inst_kit's
   printer), the target I's saturated tables with cells printed by
   vstr_g (as Pi's cells are), the map from the images' rows. *)
Definition rgen (r : string * nat) : string := "r" ++ fst r ++ nat_str (snd r).

Definition rows_of_o (o : POUT) : list (string * nat) :=
  flat_map (fun P => map (fun j => (pp_en P, j)) (List.seq 0 (List.length (pp_elems P))))
           (po_parts o).

Fixpoint dedup_by {A : Type} (key : A -> string) (seen : list string) (l : list A) : list A :=
  match l with
  | [] => []
  | a :: l' => if existsb (String.eqb (key a)) seen then dedup_by key seen l'
               else a :: dedup_by key (key a :: seen) l'
  end.

(* A cell value as J holds it: a closed value as itself; a value equal in
   I to a constant or closed equation side (cands_of, in order) as that
   closed term (CQL's Pi prints such cells as the constant); anything else
   is None (it becomes a labelled null of J). *)
Definition closed_of (dp : DPI) (cs : list TM) (v : TM) : option TM :=
  if closedb v then Some v else find (fun c => is_equal (ask dp [] v c)) cs.

(* The non-closed values of Pi's cells with their types. *)
Definition open_vals (fuel : nat) (I : IP) (o : POUT) (T : SCH) : list (TM * string) :=
  let dp := dpI fuel I o in
  let cs := cands_of I in
  let gs := match sat dIauto fuel I with run_ok IT => talg_terms_of I IT | run_stop _ => [] end in
  dedup_by (fun p => vstr_g dp cs gs (fst p)) []
    (flat_map (fun r =>
       match key_lookup sn_dec r (po_atts o) with
       | Some vs => flat_map (fun p =>
           match closed_of dp cs (snd p) with Some _ => [] | None =>
           match key_lookup sd (fst p) (atts_from sd sd T (fst r)) with
                | Some ty => [(snd p, ty)] | None => [] end end) vs
       | None => []
       end) (rows_of_o o)).

Definition null_name (fuel : nat) (I : IP) (o : POUT) (T : SCH) (v : TM) : string :=
  let dp := dpI fuel I o in
  let cs := cands_of I in
  let gs := match sat dIauto fuel I with run_ok IT => talg_terms_of I IT | run_stop _ => [] end in
  let key := vstr_g dp cs gs v in
  let fix go (l : list (TM * string)) (n : nat) :=
    match l with
    | [] => "nX"
    | p :: l' => if String.eqb (vstr_g dp cs gs (fst p)) key then "n" ++ nat_str n else go l' (S n)
    end in
  go (open_vals fuel I o T) 0.

Definition pi_J (fuel : nat) (I : IP) (o : POUT) (T : SCH) : IP :=
  let dp := dpI fuel I o in
  let cs := cands_of I in
  mk_inst T
    (map (fun r => (rgen r, fst r)) (rows_of_o o))
    (map (fun p => (null_name fuel I o T (fst p), snd p)) (open_vals fuel I o T))
    (flat_map (fun r => List.app
       (match key_lookup sn_dec r (po_fks o) with
        | Some fs => map (fun p => ieq (fk (fst p) (gen (rgen r))) (gen (rgen (snd p)))) fs
        | None => [] end)
       (match key_lookup sn_dec r (po_atts o) with
           | Some vs => map (fun p => ieq (att (fst p) (gen (rgen r)))
                                (match closed_of dp cs (snd p) with
                                 | Some c => c
                                 | None => sk (null_name fuel I o T (snd p)) end)) vs
           | None => [] end)) (rows_of_o o)).

Definition pi_h (fuel : nat) (I : IP) (o : POUT) (T : SCH) : PH :=
  mk_ph (map (fun r => (rgen r, r)) (rows_of_o o))
        (map (fun p => (null_name fuel I o T (fst p), fst p)) (open_vals fuel I o T)).

(* The source side as CQL prints it with its type algebra simplified:
   D's nulls are merged along D's type-algebra equations whose two sides
   are each a null or a closed constant; a class prints as its first
   constant if it has one, else as its first null in talg_sks order.
   Equations of any other shape are not used (none arise in the
   comparison examples; if one did, the printed cells would show the
   unmerged nulls and the comparison would fail visibly). *)
Definition atom_key (t : TTM) : option string :=
  match t with
  | t_sk _ _ _ _ _ _ _ _ y => Some (gen_null y)
  | t_sym _ _ _ _ _ _ _ _ f [] => Some f
  | t_obj _ _ _ _ _ _ _ _ o _ => Some o
  | _ => None
  end.

Definition class_of (cls : list (list string)) (k : string) : list string :=
  match find (fun c => existsb (String.eqb k) c) cls with Some c => c | None => [k] end.

Definition merge_cls (cls : list (list string)) (a b : string) : list (list string) :=
  let ca := class_of cls a in
  let cb := class_of cls b in
  if existsb (String.eqb b) ca then cls
  else (List.app ca cb) ::
         (filter (fun c => negb (existsb (String.eqb a) c || existsb (String.eqb b) c)) cls).

Definition talg_classes (A : TA) : list (list string) :=
  fold_left (fun cls e =>
    match atom_key (fst e), atom_key (snd e) with
    | Some a, Some b => merge_cls cls a b
    | _, _ => cls
    end) (talg_eqs A) (map (fun p => [gen_null (fst p)]) (talg_sks A)).

Definition is_null_key (k : string) : bool :=
  String.prefix "?" k.

Definition canon_key (A : TA) (k : string) : string :=
  let c := class_of (talg_classes A) k in
  match find (fun x => negb (is_null_key x)) c with
  | Some x => x
  | None =>
      match find (fun p => existsb (String.eqb (gen_null (fst p))) c) (talg_sks A) with
      | Some p => gen_null (fst p)
      | None => k
      end
  end.

Fixpoint cvshow (A : TA) (t : TTM) : string :=
  match t with
  | t_var _ _ _ _ _ _ _ _ x => x
  | t_obj _ _ _ _ _ _ _ _ o _ => o
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f [a; b] => "(" ++ cvshow A a ++ " " ++ f ++ " " ++ cvshow A b ++ ")"
  | t_sym _ _ _ _ _ _ _ _ f xs => f ++ "(" ++ String.concat ", " (map (cvshow A) xs) ++ ")"
  | t_sk _ _ _ _ _ _ _ _ y => canon_key A (gen_null y)
  | t_fk _ _ _ _ _ _ _ _ k _ => match k with end
  | t_att _ _ _ _ _ _ _ _ a _ => match a with end
  | t_gen _ _ _ _ _ _ _ _ g => match g with end
  end.

Definition src_lines (S : SCH) (o : DOUT) : list string :=
  let A := dlo_talg o in
  flat_map (fun e =>
    let fs := fks_from sd sd S e in
    let as_ := atts_from sd sd S e in
    ("entity " ++ e)
    :: List.app (map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs)
    (List.app (map (fun p => "att " ++ fst p) as_)
    (map (fun r => "row " ++ row_str r ++
             String.concat "" (map (fun p => " | " ++ fk_val string sd o r (fst p)) fs) ++
             String.concat "" (map (fun p => " | " ++
               match key_lookup drd r (dlo_atts o) with
               | Some vs => match key_lookup sd (fst p) vs with
                            | Some v => cvshow A v | None => "none" end
               | None => "none" end) as_))
           (map fst (filter (fun p => String.eqb (snd p) e) (dlo_rows o))))))
    (sch_ens S).

(* The source nulls CQL keeps: those that are their class's print. *)
Definition kept_null (A : TA) (y : TGEN) : bool :=
  String.eqb (canon_key A (gen_null y)) (gen_null y).

(* I's saturated tables, cells by vstr_g. *)
Definition dst_lines (fuel : nat) (I : IP) (o : POUT) (IT : TB) : list string :=
  let dp := dpI fuel I o in
  let cs := cands_of I in
  let gs := talg_terms_of I IT in
  let sc := inst_sch I in
  flat_map (fun e =>
    let fs := fks_from sd sd sc e in
    let as_ := atts_from sd sd sc e in
    ("entity " ++ e)
    :: List.app (map (fun p => "fk " ++ fst p ++ " -> " ++ snd p) fs)
    (List.app (map (fun p => "att " ++ fst p) as_)
    (map (fun x => "row i" ++ nat_str x ++
             String.concat "" (map (fun p => " | " ++
                match sat_fk sd IT (fst p) x with Some y => "i" ++ nat_str y | None => "none" end) fs) ++
             String.concat "" (map (fun p => " | " ++
                match sat_repr IT x with Some u => vstr_g dp cs gs (att (fst p) u) | None => "none" end) as_))
           (sat_en sd IT e))))
    (sch_ens sc).

Definition row_of_I (IT : TB) (u : TM) : option nat :=
  sat_row_of sd sd IT u.

Definition counit_lines (name : string) (java : list (string * string))
    (enum : string -> option (list string)) (fuel size : nat) (M : MP) (I : IP) : list string :=
  match pije java enum dIauto dYauto fuel size M I with
  | pi_fail w => ["error " ++ pstop_str w]
  | pi_ok o =>
      let J := pi_J fuel I o (map_dst M) in
      match jof fuel M J, sat dIauto fuel I with
      | jr_ok JT _ DJ, run_ok IT =>
          let dp := dpI fuel I o in
          let cs := cands_of I in
          let gs := talg_terms_of I IT in
          match flat I o JT (dlo_pres DJ) (pi_h fuel I o (map_dst M)) with
          | pu_ok f =>
              List.app (("transform " ++ name) :: "side src"
              :: src_lines (map_src M) DJ)
              (List.app ("side dst" :: dst_lines fuel I o IT)
              (List.app (map (fun p => "map " ++ fst (fst p) ++ " " ++ row_str (fst p) ++ " -> " ++
                        match row_of_I IT (snd p) with Some x => "i" ++ nat_str x
                                                     | None => "NOROW:" ++ ishow (snd p) end)
                     (tf_gens f))
              (map (fun p => "nullmap " ++ gen_null (fst p) ++ " -> " ++ vstr_g dp cs gs (snd p))
                     (filter (fun p => kept_null (dlo_talg DJ) (fst p)) (tf_sks f)))))
          | pu_fail w => ["error flat: " ++ pus_str w]
          end
      | jr_stop why, _ => ["error J: " ++ why]
      | _, run_stop w => ["error saturating I: " ++ stop_str w]
      end
  end.

(* Readable: J, h and whether h is valid. *)
Definition counit_show (java : list (string * string)) (enum : string -> option (list string))
    (fuel size : nat) (M : MP) (I : IP) : list string :=
  match pije java enum dIauto dYauto fuel size M I with
  | pi_fail w => ["Pi stopped: " ++ pstop_str w]
  | pi_ok o =>
      let J := pi_J fuel I o (map_dst M) in
      let h := pi_h fuel I o (map_dst M) in
      List.app (map (fun p => "J gen " ++ fst p ++ " : " ++ snd p) (inst_gens J))
      (List.app (map (fun p => "J null " ++ fst p ++ " : " ++ snd p) (inst_sks J))
      (List.app (map (fun e => "J eq " ++ ishow (ieq_lhs e) ++ " = " ++ ishow (ieq_rhs e)) (inst_eqs J))
      [ph_str h ++ (if hom_valid_b java fuel I o J h then " (valid)" else " (NOT VALID)")]))
  end.

(* 7. A spot check toward pu_decider_right (not a proof). pu_decider_right
   asks of dIauto that the question function built on a collage Z
   answers rightly for Z with ANY list js of accepted external values
   declared. That quantifies over every collage and js, so it cannot be
   computed. A necessary condition can: the function built on
   Z = pi_dec_collage I (po_declared o) (dpI) and the one built on
   pi_declare-d Z (dpI_with, the spec's own collage for the question)
   must both be right for the declared theory, so when both answer
   definitely they must agree; and a definite answer on Z must not be
   one the declared theory refutes. dr_spot asks both for every pair of
   candidate values at each type and reports
     asked / both definite and DISAGREE / plain definite, declared
     undecided / plain undecided, declared definite. *)
Definition ans_s (a : decide_answer) : string :=
  match a with d_equal => "equal" | d_not_equal => "not_equal" | d_undecided _ => "undecided" end.
Definition definite (a : decide_answer) : bool :=
  match a with d_undecided _ => false | _ => true end.
Definition same_ans (a b : decide_answer) : bool :=
  match a, b with
  | d_equal, d_equal => true | d_not_equal, d_not_equal => true
  | d_undecided _, d_undecided _ => true | _, _ => false
  end.

Definition dr_spot_pairs (java : list (string * string)) (fuel : nat) (I : IP) (o : POUT)
    (ps : list (TM * TM)) : list string :=
  let dp0 := dpI fuel I o in
  let rs := map (fun p => (p, ask dp0 [] (fst p) (snd p),
                                ask (dpI_with java fuel I o [fst p; snd p]) [] (fst p) (snd p))) ps in
  let dis := filter (fun r => let '(_, a, b) := r in definite a && definite b && negb (same_ans a b)) rs in
  let pd := filter (fun r => let '(_, a, b) := r in definite a && negb (definite b)) rs in
  let up := filter (fun r => let '(_, a, b) := r in negb (definite a) && definite b) rs in
  let show r := let '(p, a, b) := r in
    ishow (fst p) ++ " = " ++ ishow (snd p) ++ ": plain " ++ ans_s a ++ ", declared " ++ ans_s b in
  ["asked " ++ nat_str (List.length rs) ++ "; disagree " ++ nat_str (List.length dis)
   ++ "; plain definite/declared undecided " ++ nat_str (List.length pd)
   ++ "; plain undecided/declared definite " ++ nat_str (List.length up)]
  ++ map (fun r => "DISAGREE " ++ show r) dis ++ map show (List.app pd up).

Definition dr_spot (java : list (string * string)) (enum : string -> option (list string))
    (fuel size : nat) (M : MP) (I : IP) (extra : string -> list TM) : list string :=
  match pije java enum dIauto dYauto fuel size M I with
  | pi_fail w => ["Pi stopped: " ++ pstop_str w]
  | pi_ok o =>
      let tys := sig_sorts (ts_sig (sch_ts (inst_sch I))) in
      dr_spot_pairs java fuel I o
        (flat_map (fun ty => pairs (List.app (vals_of o ty) (extra ty))) tys)
  end.
