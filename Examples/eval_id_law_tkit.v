(* Type-side helpers for the examples of piece eval-id-law.
   Not an example by itself.
   coeval_id_iso has the conjunct
     eil_talg_iso... S JA P eil_up
   (keeps types; equal in JA <-> renamings equal in P; onto P's closed
   terms of a type). It quantifies over all closed terms, so it cannot
   be computed. This kit reads it on a finite set of terms:
     U(S, JA)   typeside constants, JA's generators, and every unary
                typeside symbol applied once to those;
     atoms(P)   P's labelled nulls, a(g) for every generator g of P and
                attribute a leaving g's entity, a(k(g)) for every
                foreign key k leaving it, the typeside constants, and
                every unary typeside symbol applied once to those.
   Equality in JA is read with the auto decider built on
   eil_talg_pres S JA (the presentation eil_talg_provable reads), and
   equality in P with the auto decider on P's collage; both are proved
   right (Proofs.base_decide_auto.auto_decider_right_proof), so an
   "eq"/"ne" answer on a well-sorted question is evidence of
   provability / non-provability.
   talg_iso_check returns
     (keeps types on U,
      (number of same-sort pairs of U, the pairs where the JA answer and
       the P answer differ or either is undecided),
      (number of atoms with a type, the atoms with no u in U of the same
       type whose renaming P proves equal)).
   Every judgment is read with external values
   declared. Each reading below takes the external types jt (Cls = unit,
   obj_test = Examples.eval_id_law_wf.ot, which accepts every value) and
   reads with js = eil_shared_values jt ot S JA P, as eil_talg_iso does.
   The deciders are built on the collages with js declared
   (pi_dec_collage... js); U and atoms(P) now also hold the literals of
   js. The statement's theory for one judgment also declares the
   accepted literals of the terms judged; here those literals are
   already in js (U and atoms hold no other literal), so the declared
   list differs only by repeats (same provable equations,
   declare_monotone_th_with_provable). With jt = [] nothing is accepted,
   js = [] and every reading is the one with nothing declared. *)
From Stdlib Require Import List String Bool PeanoNat ZArith.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_decide
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_diverge_guard
  Spec.base_decide_auto Spec.rel_query Spec.eval_coeval Spec.eval_id_law
  Examples.base_saturate_kit Examples.base_talg_kit Examples.rel_query_kit
  Examples.eval_coeval_pres_kit Examples.eval_coeval_check_kit Examples.eval_coeval_kit
  Examples.eval_id_law_kit Examples.eval_id_law_ckit.
From CqlCoq Require Spec.pi_inst Spec.pi_universal Examples.eval_id_law_wf.
Import ListNotations.
Open Scope string_scope.

Set Warnings "-register-all".

Local Infix "+++" := List.app (at level 60, right associativity).

Abbreviation esd := Spec.base_talg.empty_set_eq_dec.
Definition TGD := talg_gen_eq_dec (Att := string) (Sk := string) sd sd.
Abbreviation TPRES :=
  (inst_pres string string Empty_set string Empty_set Empty_set Empty_set TGEN string).

(* The statement's readings, at string carriers, with external types
   jt (Cls = unit) and the test ot that accepts every value. *)
Abbreviation ot := Examples.eval_id_law_wf.ot.
Definition shared (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP)
  : list (string * string) := eil_shared_values jt ot sd S A P.
Definition asort (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) (u : TTM)
  : option (string + Empty_set) :=
  eil_talg_sort jt ot sd sd sd sd sd sd S A (shared jt S A P) u.
Definition psort (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) (t : TMC)
  : option (string + string) :=
  eil_pres_sort jt ot sd sd sd sd sd GD KD sd sd P (shared jt S A P) t.

(* Deciders: on the type algebra as a presentation, and on P, each with
   the shared values declared. *)
Definition dA (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) :=
  auto_decider sd sd sd esd esd esd TGD sd esd 200
    (col_to_kb (Spec.pi_inst.pi_dec_collage (eil_talg_pres S A) (shared jt S A P))).
(* fuel 2000: at 200 the monoidal decider runs out of steps on ja_fk *)
Definition dP (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) :=
  auto_decider sd sd sd sd sd GD KD sd sd 2000
    (col_to_kb (Spec.pi_inst.pi_dec_collage P (shared jt S A P))).

Definition ans_str (a : decide_answer) : string :=
  match a with d_equal => "eq" | d_not_equal => "ne" | d_undecided _ => "?" end.

(* Printing *)
Fixpoint ttm_str (t : TTM) : string :=
  match t with
  | t_sym _ _ _ _ _ _ _ _ f [] => f
  | t_sym _ _ _ _ _ _ _ _ f args =>
      f ++ "(" ++ (fix go (l : list TTM) : string :=
                     match l with
                     | [] => ""
                     | [u] => ttm_str u
                     | u :: l' => ttm_str u ++ "," ++ go l'
                     end) args ++ ")"
  | t_sk _ _ _ _ _ _ _ _ g => gen_str g
  | t_obj _ _ _ _ _ _ _ _ o _ => """" ++ o ++ """"
  | _ => "?"
  end.

(* The finite term sets *)
Definition ts_syms (S : SCH) : list (string * (list string * string)) :=
  sig_syms (ts_sig (sch_ts S)).
Definition tcon0 (f : string) : TTM := t_sym _ _ _ _ _ _ _ _ f [].
Definition consts (S : SCH) : list string :=
  map fst (filter (fun p => match fst (snd p) with [] => true | _ => false end) (ts_syms S)).
Definition unaries (S : SCH) : list string :=
  map fst (filter (fun p => match fst (snd p) with [_] => true | _ => false end) (ts_syms S)).
Definition U (js : list (string * string)) (S : SCH) (A : TA) : list TTM :=
  let base := map tcon0 (consts S) +++ map (fun p => t_sk _ _ _ _ _ _ _ _ (fst p)) (talg_sks A)
              +++ map (fun p => t_obj _ _ _ _ _ _ _ _ (fst p) (snd p)) js in
  base +++ flat_map (fun f => map (fun u => t_sym _ _ _ _ _ _ _ _ f [u]) base) (unaries S).

Definition gC (g : CG) : TMC := t_gen _ _ _ _ _ _ _ _ g.
Definition atoms (js : list (string * string)) (S : SCH) (P : CP) : list TMC :=
  let base :=
    map (fun p => t_sk _ _ _ _ _ _ _ _ (fst p)) (inst_sks P)
    +++ flat_map (fun p =>
         let g := gC (fst p) in
         map (fun a => t_att _ _ _ _ _ _ _ _ (fst a) g)
             (filter (fun a => String.eqb (fst (snd a)) (snd p)) (sch_atts S))
         +++ flat_map (fun k =>
              map (fun a => t_att _ _ _ _ _ _ _ _ (fst a) (t_fk _ _ _ _ _ _ _ _ (fst k) g))
                  (filter (fun a => String.eqb (fst (snd a)) (snd (snd k))) (sch_atts S)))
            (filter (fun k => String.eqb (fst (snd k)) (snd p)) (sch_fks S)))
       (inst_gens P)
    +++ map (fun f => t_sym _ _ _ _ _ _ _ _ f []) (consts S)
    +++ map (fun p => t_obj _ _ _ _ _ _ _ _ (fst p) (snd p)) js in
  base +++ flat_map (fun f => map (fun u => t_sym _ _ _ _ _ _ _ _ f [u]) base) (unaries S).

Definition srt_eqb (a : option (string + Empty_set)) (b : option (string + string)) : bool :=
  match a, b with
  | Some (inl x), Some (inl y) => String.eqb x y
  | _, _ => false
  end.
Definition asrt_eqb (a b : option (string + Empty_set)) : bool :=
  match a, b with
  | Some (inl x), Some (inl y) => String.eqb x y
  | _, _ => false
  end.

(* keeps types *)
Definition keep_b (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) : bool :=
  let js := shared jt S A P in
  forallb (fun u => match asort jt S A P u with
                    | Some (inl _) => srt_eqb (asort jt S A P u) (psort jt S A P (eil_up u))
                    | _ => true
                    end) (U js S A).

(* one to one (both ways) on same-sort pairs of U *)
Definition iff_b (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP)
    : nat * list (string * string * string * string) :=
  let js := shared jt S A P in
  match dA jt S A P, dP jt S A P with
  | built_ok qa, built_ok qp =>
      let us := filter (fun u => match asort jt S A P u with Some (inl _) => true | _ => false end)
                       (U js S A) in
      let prs := flat_map (fun u => map (fun w => (u, w))
                   (filter (fun w => asrt_eqb (asort jt S A P u) (asort jt S A P w)) us)) us in
      (List.length prs,
       flat_map (fun p =>
         let a := ans_str (qa [] (fst p) (snd p)) in
         let b := ans_str (qp [] (eil_up (fst p)) (eil_up (snd p))) in
         if String.eqb a b && negb (String.eqb a "?") then []
         else [(ttm_str (fst p), ttm_str (snd p), a, b)]) prs)
  | built_refused _, _ => (0, [("JA decider refused", "", "", "")])
  | _, built_refused _ => (0, [("P decider refused", "", "", "")])
  end.

(* onto, on the atoms of P *)
Definition onto_b (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) : nat * nat :=
  let js := shared jt S A P in
  match dP jt S A P with
  | built_ok qp =>
      let ats := filter (fun t => match psort jt S A P t with Some (inl _) => true | _ => false end)
                        (atoms js S P) in
      (List.length ats,
       List.length (filter (fun t =>
         negb (existsb (fun u => srt_eqb (asort jt S A P u) (psort jt S A P t)
                                 && String.eqb (ans_str (qp [] t (eil_up u))) "eq") (U js S A)))
         ats))
  | built_refused _ => (0, 999)
  end.

Definition talg_iso_check (jt : list (string * unit)) (S : SCH) (A : TA) (P : CP) :=
  (keep_b jt S A P, iff_b jt S A P, onto_b jt S A P).

(* The statement's run (dJ on IJ, d = dautoC, equations in id_order,
   talg_reduction 0, require_consistency req, fast check on), then the
   type-side check, and the clauses of coeval_id_check beside it. *)
Definition out_of (dJ : DEC) (req : bool) (I : IP) : option (TA * OUTC) :=
  match sat dJ 200 I with
  | run_ok JT =>
      match ta_of (inst_sch I) (inst_collage I) JT with
      | ta_ok JA =>
          match cvt dv_def dautoC 200 (id_order "v" dJ 200 I) 0%Z req true (nm "S") (nm "S")
                  (inst_sch I) JT JA (qidk "v" (inst_sch I)) with
          | cv_ok out => Some (JA, out)
          | _ => None
          end
      | _ => None
      end
  | _ => None
  end.

Definition tside (jt : list (string * unit)) (dJ : DEC) (req : bool) (I : IP) :=
  match out_of dJ req I with
  | Some (JA, out) =>
      ("cv_ok", List.length (U (shared jt (inst_sch I) JA (cv_out_pres out)) (inst_sch I) JA),
       talg_iso_check jt (inst_sch I) JA (cv_out_pres out))
  | None =>
      (kind (cv_id "v" dJ 200 dv_def dautoC 200 (id_order "v" dJ 200 I) 0%Z req true I), 0,
       (false, (0, []), (0, 0)))
  end.

(* An answer presentation with one more equation l = r. *)
Definition add_eq (P : CP) (l r : TMC) : CP :=
  Build_inst_pres (inst_sch P) (inst_gens P) (inst_sks P) (inst_eqs P +++ [Build_inst_eq l r]).

(* With no external type (java_tys = []), no value is accepted: the
   shared list is empty and every "with" theory is the collage's own. *)
Lemma acc_nil {Ty Obj : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (o : unit -> Obj -> Spec.base_term_type.obj_verdict) (sorts : list Ty) (p : Obj * Ty) :
  Spec.pi_universal.pu_obj_accepted (@nil (Ty * unit)) o Tyd sorts p = false.
Proof. unfold Spec.pi_universal.pu_obj_accepted. cbn. apply Bool.andb_false_r. Qed.

Lemma filter_all_false {X : Type} (f : X -> bool) (l : list X) :
  (forall x, f x = false) -> filter f l = [].
Proof. intro H. induction l as [|x l IH]; cbn; [reflexivity|]. rewrite H. exact IH. Qed.

Lemma tv_nil {V Ty Sym Fk Att Gen Sk Obj : Type} (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (o : unit -> Obj -> Spec.base_term_type.obj_verdict) (sorts : list Ty)
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) :
  Spec.pi_universal.pu_term_values (@nil (Ty * unit)) o Tyd sorts ts = [].
Proof.
  unfold Spec.pi_universal.pu_term_values. apply filter_all_false.
  intro p. apply acc_nil.
Qed.

Lemma shared_nil (S : SCH) (A : TA) (P : CP) : shared [] S A P = [].
Proof.
  unfold shared, eil_shared_values, eil_pres_values. rewrite !tv_nil. reflexivity.
Qed.

(* Replace a "with" theory whose declared list computes to [] by the
   collage's own theory (closed presentations only). *)
Ltac plain_th :=
  match goal with |- context [Spec.pi_universal.pu_th_with ?a ?b ?c ?X ?js ?ts] =>
    replace (Spec.pi_universal.pu_th_with a b c X js ts)
      with (Spec.base_saturate_correct.col_theory (inst_collage X))
      by (vm_compute; reflexivity)
  end.
