(* Piece rel-chase: the chase with constraints (CQL's rule chase,
   Constraints.chase / step / triggers / pushout with ED.getQ), with a
   bound on the number of rounds.

   THE ROUND BOUND IS OURS, NOT CQL'S. CQL's loop (Constraints.chase)
   is `for (;; )`, with no bound; its only exit is `step` returning
   null, which happens exactly when there are no triggers. Here the
   bound n is an explicit input: at most n rounds are run, and when n
   rounds have run and triggers remain the answer is cho_not_finished,
   never an instance.

   BORDER: ENTITY-SORTED VARIABLES ONLY. This piece covers EDs whose
   forall and exists variables all range over entities. ch_chase checks
   this first and answers cho_refused_type_var i v (ED number i,
   0-based, has the type-sorted variable v) without running anything
   when it fails; the refusal is a value, not an assumption. Attribute
   terms in the where clauses are allowed. Type-sorted variables are
   left to a later piece.

   One round is CQL's `step`: all triggers of all EDs of the current
   instance, one node each, the fronts glued into one coproduct A0, the
   backs into one coproduct E0, then one pushout of A0 -> E0 and
   A0 -> I. The round's transform is the inclusion of node C (the
   current instance) into the pushout (ColimitInstance.get(THREE.C));
   the chase composes these, starting from the identity.

   A trigger (Constraints.triggers): for ED number i (0-based) whose
   front is not empty (frontIsEmpty), the ED's query (ED.getQ: blocks
   FRONT, BACK and the foreign key UNIT: BACK -> FRONT, made by
   Query.makeQuery, so with redundancy removal) is evaluated on the
   instance; a front row e is a trigger (i, e) when no back row a has
   fk(UNIT, a) row-equal to e (Row.rowEquals, cells compared as row ids,
   or with the instance's decider for values).

   Every way a round cannot finish is reported, with its reason: the
   ED query could not be built, evaluation stopped, a row lookup that
   CQL answers with an anomaly, a value comparison the decider did not
   decide, an image or cell missing while building the round's maps,
   or one of the three colimits (A0, E0, the pushout) did not give an
   instance, in which case its colimit result is passed on unchanged.

   Not here: ED.validate and the Query constructor's checks,
   validateMore on A0 and E0, t.validate(false) on the composite,
   require_consistency, the egglog route, and the option overrides of
   the `chase` and `chase_return` expressions.*)

From Stdlib Require Import List Bool Arith.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_transform_id_comp Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.rel_colimit Spec.rel_query
  Spec.eval_query_redundancy Spec.eval_inst Spec.rel_sigma_eds.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The border: the first type-sorted variable of the EDs, if any.       *)
(* ------------------------------------------------------------------ *)

Definition ch_type_var_of {V Ty En : Type} (l : list (V * sort Ty En))
    : option V :=
  match filter (fun p => match snd p with s_ty _ => true | s_en _ => false end)
               l with
  | [] => None
  | p :: _ => Some (fst p)
  end.

(* ED number i onwards: the first (index, variable) with a type sort,
   forall variables of an ED before its exists variables. *)
Fixpoint ch_first_type_var_from {V Ty En Sym Fk Att Obj : Type}
    (i : nat) (l : list (ed V Ty En Sym Fk Att Obj)) : option (nat * V) :=
  match l with
  | [] => None
  | x :: l' =>
      match ch_type_var_of (ed_as x ++ ed_es x) with
      | Some v => Some (i, v)
      | None => ch_first_type_var_from (Datatypes.S i) l'
      end
  end.

Definition ch_first_type_var {V Ty En Sym Fk Att Obj : Type}
    (C : constraints V Ty En Sym Fk Att Obj) : option (nat * V) :=
  ch_first_type_var_from 0 (cs_eds C).

(* ------------------------------------------------------------------ *)
(* The ED schema: entities FRONT, BACK; foreign key UNIT: BACK -> FRONT *)
(* (ED.getEDSchema). No attributes, no equations; the typeside is the   *)
(* constraint schema's.                                                 *)
(* ------------------------------------------------------------------ *)

Inductive ch_en : Type := chq_front | chq_back.
Inductive ch_fk : Type := chq_unit.

Definition ch_en_eq_dec (x y : ch_en) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition ch_fk_eq_dec (x y : ch_fk) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition ch_ed_schema {V Ty En Sym Fk Att Obj : Type}
    (S : schema V Ty En Sym Fk Att Obj)
    : schema V Ty ch_en Sym ch_fk Empty_set Obj :=
  Build_schema (sch_ts S) [chq_front; chq_back]
    [(chq_unit, (chq_back, chq_front))] [] [].

(* ------------------------------------------------------------------ *)
(* The ED as a query into the ED schema (ED constructor, freeze, getQ). *)
(* ------------------------------------------------------------------ *)

(* Chc.reverse on a sort: an entity becomes inl, a type inr (the FROM
   sort of rel_query.v). *)
Definition ch_sort_from {Ty En : Type} (s : sort Ty En) : (En + Ty)%type :=
  match s with
  | s_en e => inl e
  | s_ty t => inr t
  end.

(* The forall variables, a map: the first entry of a key counts. *)
Definition ch_front_ctx {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (x : ed V Ty En Sym Fk Att Obj) : list (V * sort Ty En) :=
  dedup_keys V_eq_dec (ed_as x).

(* AsEs: As, then Es put over it (Es wins on a shared name). Order: the
   forall variables, then the exists variables not among them. *)
Definition ch_back_ctx {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (x : ed V Ty En Sym Fk Att Obj) : list (V * sort Ty En) :=
  dedup_keys V_eq_dec
    (map (fun p => (fst p, match assoc_lookup V_eq_dec (fst p) (ed_es x) with
                           | Some s => s
                           | None => snd p
                           end)) (ed_as x)
     ++ ed_es x).

(* freeze's map m: As, then Es put over it. *)
Definition ch_freeze_map {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (x : ed V Ty En Sym Fk Att Obj) : list (V * sort Ty En) :=
  dedup_keys V_eq_dec (ed_es x ++ ed_as x).

(* freeze on a term: a variable v of entity sort becomes the generator
   v, of type sort the labelled null v (Term.subst with m); a variable
   not in m stays a variable. *)
Definition ch_freeze_term {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (m : list (V * sort Ty En)) (t : sch_term V Ty Sym Fk Att Obj)
    : q_term V Ty Sym Fk Att Obj :=
  term_fold
    (fun v => match assoc_lookup V_eq_dec v m with
              | Some (s_en _) => t_gen v
              | Some (s_ty _) => t_sk v
              | None => t_var v
              end)
    (fun o ty => t_obj o ty) (fun f a => t_sym f a) (fun k a => t_fk k a)
    (fun a b => t_att a b) (fun (g : Empty_set) => match g with end)
    (fun (s : Empty_set) => match s with end) t.

Definition ch_freeze_eqs {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (m : list (V * sort Ty En))
    (l : list (sch_term V Ty Sym Fk Att Obj * sch_term V Ty Sym Fk Att Obj))
    : list (q_eq V Ty Sym Fk Att Obj) :=
  map (fun p => Build_inst_eq (ch_freeze_term V_eq_dec m (fst p))
                              (ch_freeze_term V_eq_dec m (snd p))) l.

(* The query getQ hands to makeQuery: block FRONT = the forall
   variables where Awh; block BACK = AsEs where Awh union Ewh; the
   clause of UNIT sends each entity-sorted forall variable v to the
   generator v (Map1) and each type-sorted one to the labelled null v
   (Map2). No attributes. Sets are lists without repeats (dedup_by). *)
Definition ch_ed_query {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : schema V Ty En Sym Fk Att Obj) (x : ed V Ty En Sym Fk Att Obj)
    : query V Ty En Sym Fk Att ch_en ch_fk Empty_set Obj :=
  let eqb := eq_pair_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
               Obj_eq_dec in
  let m := ch_freeze_map V_eq_dec x in
  let fr := ch_front_ctx V_eq_dec x in
  let bk := ch_back_ctx V_eq_dec x in
  Build_query S (ch_ed_schema S)
    [(chq_front,
      Build_q_block (map (fun p => (fst p, ch_sort_from (snd p))) fr)
        (ch_freeze_eqs V_eq_dec m (dedup_by eqb (ed_awh x))));
     (chq_back,
      Build_q_block (map (fun p => (fst p, ch_sort_from (snd p))) bk)
        (ch_freeze_eqs V_eq_dec m (dedup_by eqb (ed_awh x ++ ed_ewh x))))]
    []
    [(chq_unit,
      Build_q_fk
        (flat_map (fun p => match snd p with
                            | s_en _ => [(fst p, t_gen (fst p))]
                            | s_ty _ => []
                            end) fr)
        (flat_map (fun p => match snd p with
                            | s_ty _ => [(fst p, t_sk (fst p))]
                            | s_en _ => []
                            end) fr))].

(* getQ: Query.makeQuery on that query. rr is the value of
   query_remove_redundancy the EDs were built with (None: not set, so
   the default true); rfuel bounds redundancy removal. *)
Definition ch_get_q {V Ty En Sym Fk Att Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat)
    (S : schema V Ty En Sym Fk Att Obj) (x : ed V Ty En Sym Fk Att Obj)
    : (query V Ty En Sym Fk Att ch_en ch_fk Empty_set Obj
       + qr_error ch_fk Empty_set)%type :=
  q_make_query V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
    ch_en_eq_dec ch_fk_eq_dec Spec.rel_sigma_eds.empty_set_eq_dec
    (q_redundancy_option rr) rfuel
    (ch_ed_query V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
       S x).

(* ------------------------------------------------------------------ *)
(* An instance as the chase reads it: its presentation, its tables, its *)
(* type algebra, and its decider's question function (CQL: I, with      *)
(* I.algebra() and I.dp()).                                             *)
(* ------------------------------------------------------------------ *)

Record ch_inst (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type := mk_ch_inst {
  chi_pres   : inst_pres V Ty En Sym Fk Att Gen Sk Obj;
  chi_tables : sat_tables V Ty En Sym Fk Att Gen Sk Obj;
  chi_talg   : talg V Ty Sym Sk Att Obj;
  chi_q      : question_fn V Ty En Sym Fk Att Gen Sk Obj
}.

Arguments ch_inst V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments mk_ch_inst {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _.
Arguments chi_pres {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chi_tables {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chi_talg {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chi_q {V Ty En Sym Fk Att Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* Triggers.                                                            *)
(* ------------------------------------------------------------------ *)

(* A trigger: the ED's index (0-based, CQL: i - 1), the ED's query (CQL
   step calls getQ again; getQ is cached per schema, so it is this
   query), and the unmet front row. *)
Record ch_trigger (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
  mk_ch_trigger {
  chtr_ed    : nat;
  chtr_query : query V Ty En Sym Fk Att ch_en ch_fk Empty_set Obj;
  chtr_row   : eval_row V Ty ch_en Sym Fk Att Gen Sk Obj
}.

Arguments ch_trigger V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments mk_ch_trigger {V Ty En Sym Fk Att Gen Sk Obj} _ _ _.
Arguments chtr_ed {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chtr_query {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chtr_row {V Ty En Sym Fk Att Gen Sk Obj} _.

(* Why two rows could not be compared.
     chr_shape      Row.rowEquals reaches Util.anomaly: the variable
                    names differ, or the second row ends first
     chr_sides      fn reaches Util.anomaly: one cell is a row of I and
                    the other a value
     chr_undecided  I.dp().eq did not decide l = r *)
Inductive ch_row_fail (V Ty Sym Fk Att Gen Sk Obj : Type) : Type :=
| chr_shape
| chr_sides
| chr_undecided (l r : term V Ty Sym Fk Att Gen Sk Obj) (why : decide_reason).

Arguments chr_shape {V Ty Sym Fk Att Gen Sk Obj}.
Arguments chr_sides {V Ty Sym Fk Att Gen Sk Obj}.
Arguments chr_undecided {V Ty Sym Fk Att Gen Sk Obj} l r why.

(* Why the triggers of ED number i could not be found.
     cht_query    the ED query could not be made (makeQuery)
     cht_eval     evaluating it on I stopped (EvalInstance), or fk(UNIT, a)
                  stopped
     cht_no_rows  the evaluation has no row list for FRONT or BACK
     cht_row      a row comparison failed *)
Inductive ch_trig_stop (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| cht_query (i : nat) (e : qr_error ch_fk Empty_set)
| cht_eval (i : nat)
    (w : eval_stop V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj)
| cht_no_rows (i : nat)
| cht_row (i : nat) (f : ch_row_fail V Ty Sym Fk Att Gen Sk Obj).

Arguments ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments cht_query {V Ty En Sym Fk Att Gen Sk Obj} i e.
Arguments cht_eval {V Ty En Sym Fk Att Gen Sk Obj} i w.
Arguments cht_no_rows {V Ty En Sym Fk Att Gen Sk Obj} i.
Arguments cht_row {V Ty En Sym Fk Att Gen Sk Obj} i f.

(* frontIsEmpty: some forall variable of entity sort ranges over an
   entity with no rows in I. *)
Definition ch_front_is_empty {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec  : forall x y : V,  {x = y} + {x <> y})
    (En_eq_dec : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (x : ed V Ty En Sym Fk Att Obj) : bool :=
  existsb (fun p => match snd p with
                    | s_en e => Nat.eqb (sat_size En_eq_dec T e) 0
                    | s_ty _ => false
                    end) (ch_front_ctx V_eq_dec x).

(* Row.rowEquals(fn, e) on the cells of `this` (a) and of e, most
   recent first, with fn: rows of I compared by id, values with the
   question function q (CQL: eq(null,...)). *)
Fixpoint ch_cells_eq {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (q : term V Ty Sym Fk Att Gen Sk Obj ->
         term V Ty Sym Fk Att Gen Sk Obj -> decide_answer)
    (a e : list (V * eval_cell V Ty Sym Fk Att Gen Sk Obj))
    : (bool + ch_row_fail V Ty Sym Fk Att Gen Sk Obj)%type :=
  match a, e with
  | [], [] => inl true
  | [], _ :: _ => inl false
  | _ :: _, [] => inr chr_shape
  | (v, x) :: a', (w, y) :: e' =>
      if V_eq_dec v w then
        match x, y with
        | inl n, inl m =>
            if Nat.eqb n m then ch_cells_eq V_eq_dec q a' e' else inl false
        | inr s, inr t =>
            match q s t with
            | d_equal => ch_cells_eq V_eq_dec q a' e'
            | d_not_equal => inl false
            | d_undecided why => inr (chr_undecided s t why)
            end
        | _, _ => inr chr_sides
        end
      else inr chr_shape
  end.

(* Row.rowEquals: different entities are not equal; otherwise the
   cells, values asked in the empty context. *)
Definition ch_row_eq {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (a e : eval_row V Ty ch_en Sym Fk Att Gen Sk Obj)
    : (bool + ch_row_fail V Ty Sym Fk Att Gen Sk Obj)%type :=
  if ch_en_eq_dec (er_en a) (er_en e) then
    ch_cells_eq V_eq_dec (fun l r => q [] l r) (er_cells a) (er_cells e)
  else inl false.

(* Is the front row e met: is there a back row a, in order, with
   fk(UNIT, a) row-equal to e? The first failure in that order is
   reported. *)
Fixpoint ch_met {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (i : nat) (Q : query V Ty En Sym Fk Att ch_en ch_fk Empty_set Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (e : eval_row V Ty ch_en Sym Fk Att Gen Sk Obj)
    (backs : list (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj))
    : (bool + ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match backs with
  | [] => inl false
  | a :: bs =>
      match eval_fk V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj
              V_eq_dec Fk_eq_dec Att_eq_dec ch_en_eq_dec ch_fk_eq_dec
              Sk_eq_dec Q T A chq_unit a with
      | ev_stop w => inr (cht_eval i w)
      | ev_ok aa =>
          match ch_row_eq V_eq_dec q aa e with
          | inr f => inr (cht_row i f)
          | inl true => inl true
          | inl false =>
              ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q e bs
          end
      end
  end.

(* The unmet front rows, in order (CQL adds them to a LinkedList). *)
Fixpoint ch_unmet {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (i : nat) (Q : query V Ty En Sym Fk Att ch_en ch_fk Empty_set Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (fronts backs : list (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj))
    : (list (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj)
       + ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match fronts with
  | [] => inl []
  | e :: es =>
      match ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q e backs with
      | inr w => inr w
      | inl true =>
          ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q es backs
      | inl false =>
          match ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q
                  es backs with
          | inr w => inr w
          | inl r => inl (e :: r)
          end
      end
  end.

(* The triggers of ED number i. *)
Definition ch_ed_triggers {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (S : schema V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj)
    (i : nat) (x : ed V Ty En Sym Fk Att Obj)
    : (list (ch_trigger V Ty En Sym Fk Att Gen Sk Obj)
       + ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  if ch_front_is_empty V_eq_dec En_eq_dec (chi_tables I) x then inl [] else
  match ch_get_q V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec
          rr rfuel S x with
  | inr e => inr (cht_query i e)
  | inl Q =>
      match eval_inst V Ty Sym En Fk Att ch_en ch_fk Empty_set Gen Sk Obj
              V_eq_dec En_eq_dec Fk_eq_dec Att_eq_dec ch_en_eq_dec
              ch_fk_eq_dec Spec.rel_sigma_eds.empty_set_eq_dec Gen_eq_dec
              Sk_eq_dec Q (chi_tables I) (chi_talg I) (chi_q I) with
      | ev_stop w => inr (cht_eval i w)
      | ev_ok o =>
          match assoc_lookup ch_en_eq_dec chq_front (evo_ens o),
                assoc_lookup ch_en_eq_dec chq_back (evo_ens o) with
          | Some (_, fr), Some (_, bk) =>
              match ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q
                      (chi_tables I) (chi_talg I) (chi_q I) fr bk with
              | inr w => inr w
              | inl es => inl (map (fun e => mk_ch_trigger i Q e) es)
              end
          | _, _ => inr (cht_no_rows i)
          end
      end
  end.

Fixpoint ch_triggers_from {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (S : schema V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj)
    (i : nat) (l : list (ed V Ty En Sym Fk Att Obj))
    : (list (ch_trigger V Ty En Sym Fk Att Gen Sk Obj)
       + ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match l with
  | [] => inl []
  | x :: l' =>
      match ch_ed_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel S I i x with
      | inr w => inr w
      | inl ts =>
          match ch_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel
                  S I (Datatypes.S i) l' with
          | inr w => inr w
          | inl ts' => inl (ts ++ ts')
          end
      end
  end.

(* Constraints.triggers(I): all EDs in order, numbered from 0. *)
Definition ch_triggers {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat)
    (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj)
    : (list (ch_trigger V Ty En Sym Fk Att Gen Sk Obj)
       + ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  ch_triggers_from V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel (cs_schema C) I 0
    (cs_eds C).

(* ------------------------------------------------------------------ *)
(* Names made by a round.                                               *)
(* ------------------------------------------------------------------ *)

(* The pushout's nodes and edges (Constraints.THREE, TWO). *)
Inductive ch_node : Type := chn_A | chn_B | chn_C.
Inductive ch_edge : Type := che_A | che_B.

Definition ch_node_eq_dec (x y : ch_node) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

Definition ch_edge_eq_dec (x y : ch_edge) : {x = y} + {x <> y}.
Proof. decide equality. Defined.

(* One type for every generator a chase can meet (Java uses raw types):
     chg_in g      a generator g of the input instance
     chg_new k v   the generator v of the front or back block of
                   trigger number k of the round (CQL: Pair(t, v))
     chg_node n x  the name x in node n of a previous round's pushout
                   (CQL: Pair(n, x))
   The same for labelled nulls. *)
Inductive ch_gen (Gen V : Type) : Type :=
| chg_in (g : Gen)
| chg_new (k : nat) (v : V)
| chg_node (n : ch_node) (x : ch_gen Gen V).

Inductive ch_sk (Sk V : Type) : Type :=
| chk_in (s : Sk)
| chk_new (k : nat) (v : V)
| chk_node (n : ch_node) (x : ch_sk Sk V).

Arguments chg_in {Gen V} g.
Arguments chg_new {Gen V} k v.
Arguments chg_node {Gen V} n x.
Arguments chk_in {Sk V} s.
Arguments chk_new {Sk V} k v.
Arguments chk_node {Sk V} n x.

Definition ch_gen_eq_dec {Gen V : Type}
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    : forall x y : ch_gen Gen V, {x = y} + {x <> y}.
Proof.
  decide equality;
    first [apply Gen_eq_dec | apply V_eq_dec | apply Nat.eq_dec
          | apply ch_node_eq_dec].
Defined.

Definition ch_sk_eq_dec {Sk V : Type}
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    : forall x y : ch_sk Sk V, {x = y} + {x <> y}.
Proof.
  decide equality;
    first [apply Sk_eq_dec | apply V_eq_dec | apply Nat.eq_dec
          | apply ch_node_eq_dec].
Defined.

(* The generators and labelled nulls of an instance made by a round:
   (pushout node, name). *)
Definition ch_g (Gen V : Type) : Type := (ch_node * ch_gen Gen V)%type.
Definition ch_s (Sk V : Type) : Type := (ch_node * ch_sk Sk V)%type.

Definition ch_g_eq_dec {Gen V : Type}
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    : forall x y : ch_g Gen V, {x = y} + {x <> y} :=
  colim_pair_eq_dec ch_node_eq_dec (ch_gen_eq_dec Gen_eq_dec V_eq_dec).

Definition ch_s_eq_dec {Sk V : Type}
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    : forall x y : ch_s Sk V, {x = y} + {x <> y} :=
  colim_pair_eq_dec ch_node_eq_dec (ch_sk_eq_dec Sk_eq_dec V_eq_dec).

(* The names of a round's instance seen as names of the next round
   (uncurried chg_node / chk_node). *)
Definition ch_g_up {Gen V : Type} (p : ch_g Gen V) : ch_gen Gen V :=
  chg_node (fst p) (snd p).
Definition ch_s_up {Sk V : Type} (p : ch_s Sk V) : ch_sk Sk V :=
  chk_node (fst p) (snd p).

(* Renaming generators and labelled nulls (CQL: mapGen / mapGenSk). *)
Definition ch_rename {V Ty Sym Fk Att G1 S1 G2 S2 Obj : Type}
    (fg : G1 -> G2) (fs : S1 -> S2) (t : term V Ty Sym Fk Att G1 S1 Obj)
    : term V Ty Sym Fk Att G2 S2 Obj :=
  term_fold (fun x => t_var x) (fun o ty => t_obj o ty)
    (fun f a => t_sym f a) (fun k a => t_fk k a) (fun a b => t_att a b)
    (fun g => t_gen (fg g)) (fun s => t_sk (fs s)) t.

Definition ch_rename_pres {V Ty En Sym Fk Att G1 S1 G2 S2 Obj : Type}
    (fg : G1 -> G2) (fs : S1 -> S2)
    (P : inst_pres V Ty En Sym Fk Att G1 S1 Obj)
    : inst_pres V Ty En Sym Fk Att G2 S2 Obj :=
  Build_inst_pres (inst_sch P)
    (map (fun p => (fg (fst p), snd p)) (inst_gens P))
    (map (fun p => (fs (fst p), snd p)) (inst_sks P))
    (map (fun e => Build_inst_eq (ch_rename fg fs (ieq_lhs e))
                                 (ch_rename fg fs (ieq_rhs e)))
         (inst_eqs P)).

(* ------------------------------------------------------------------ *)
(* Duplicate triggers. CQL keys nodesA, nodesE and the maps by the      *)
(* trigger (Row.equals, Chc.equals, Term.equals), so equal triggers are *)
(* one node; the first one counts.                                      *)
(* ------------------------------------------------------------------ *)

Fixpoint ch_cells_eqb {V Ty Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (a b : list (V * eval_cell V Ty Sym Fk Att Gen Sk Obj)) : bool :=
  match a, b with
  | [], [] => true
  | (v, x) :: a', (w, y) :: b' =>
      (if V_eq_dec v w then true else false) &&
      match x, y with
      | inl n, inl m => Nat.eqb n m
      | inr s, inr t =>
          term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec s t
      | _, _ => false
      end &&
      ch_cells_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec a' b'
  | _, _ => false
  end.

Definition ch_trigger_eqb {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (s t : ch_trigger V Ty En Sym Fk Att Gen Sk Obj) : bool :=
  Nat.eqb (chtr_ed s) (chtr_ed t) &&
  (if ch_en_eq_dec (er_en (chtr_row s)) (er_en (chtr_row t)) then true
   else false) &&
  ch_cells_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec (er_cells (chtr_row s)) (er_cells (chtr_row t)).

(* ------------------------------------------------------------------ *)
(* One round: Constraints.step after the triggers.                      *)
(* ------------------------------------------------------------------ *)

(* What one trigger, at position k, contributes: the front and back
   instances of its ED (Q.ens(FRONT), Q.ens(BACK), frozen: the source
   and target of AE = Q.fks(UNIT)), and the entries of xxx, aaa (one
   per generator v of AE's source) and yyy, bbb (one per labelled null
   v), keyed by chg_new k v / chk_new k v. *)
Record ch_parts (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type := mk_ch_parts {
  chp_pos   : nat;
  chp_front : inst_pres V Ty En Sym Fk Att V V Obj;
  chp_back  : inst_pres V Ty En Sym Fk Att V V Obj;
  chp_xxx   : list (ch_gen Gen V *
                    term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj);
  chp_aaa   : list (ch_gen Gen V *
                    term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj);
  chp_yyy   : list (ch_sk Sk V *
                    term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj);
  chp_bbb   : list (ch_sk Sk V *
                    term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj)
}.

Arguments ch_parts V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments mk_ch_parts {V Ty En Sym Fk Att Gen Sk Obj} _ _ _ _ _ _ _.
Arguments chp_pos {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chp_front {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chp_back {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chp_xxx {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chp_aaa {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chp_yyy {V Ty En Sym Fk Att Gen Sk Obj} _.
Arguments chp_bbb {V Ty En Sym Fk Att Gen Sk Obj} _.

(* Why a round could not finish (k: the trigger's position).
     chx_fk_missing      AE could not be read from the ED query
     chx_no_gen_image    AE has no image for the generator v
     chx_no_sk_image     AE has no image for the labelled null v
     chx_no_cell         the trigger's row has no cell for v
                         (Row.get: Util.anomaly)
     chx_cell_not_row    the cell of the generator v is a value
     chx_cell_not_value  the cell of the labelled null v is a row
     chx_no_repr         row x of I has no representative (repr)
     chx_front           the coproduct A0 of the fronts did not give an
                         instance; the colimit's result, unchanged
     chx_back            the same for the coproduct E0 of the backs
     chx_pushout         the same for the pushout *)
Inductive ch_round_stop (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| chx_fk_missing (k : nat) (m : q_missing ch_en ch_fk)
| chx_no_gen_image (k : nat) (v : V)
| chx_no_sk_image (k : nat) (v : V)
| chx_no_cell (k : nat) (v : V)
| chx_cell_not_row (k : nat) (v : V)
| chx_cell_not_value (k : nat) (v : V)
| chx_no_repr (k : nat) (x : nat)
| chx_front (r : colim_result V Ty En Sym Fk Att V V Obj nat Empty_set)
| chx_back (r : colim_result V Ty En Sym Fk Att V V Obj nat Empty_set)
| chx_pushout (r : colim_result V Ty En Sym Fk Att (ch_gen Gen V) (ch_sk Sk V)
                   Obj ch_node ch_edge).

Arguments ch_round_stop V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments chx_fk_missing {V Ty En Sym Fk Att Gen Sk Obj} k m.
Arguments chx_no_gen_image {V Ty En Sym Fk Att Gen Sk Obj} k v.
Arguments chx_no_sk_image {V Ty En Sym Fk Att Gen Sk Obj} k v.
Arguments chx_no_cell {V Ty En Sym Fk Att Gen Sk Obj} k v.
Arguments chx_cell_not_row {V Ty En Sym Fk Att Gen Sk Obj} k v.
Arguments chx_cell_not_value {V Ty En Sym Fk Att Gen Sk Obj} k v.
Arguments chx_no_repr {V Ty En Sym Fk Att Gen Sk Obj} k x.
Arguments chx_front {V Ty En Sym Fk Att Gen Sk Obj} r.
Arguments chx_back {V Ty En Sym Fk Att Gen Sk Obj} r.
Arguments chx_pushout {V Ty En Sym Fk Att Gen Sk Obj} r.

(* The generators v of AE's source, in order: xxx(k, v) = AE(v) renamed
   (k,.), aaa(k, v) = repr of the row in the trigger's cell of v. *)
Fixpoint ch_gen_parts {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) (k : nat)
    (AE : transform V Ty En Sym Fk Att V V V V Obj)
    (cells : list (V * eval_cell V Ty Sym Fk Att G S Obj))
    (gs : list (V * En))
    : (list (ch_gen Gen V *
             term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj)
       * list (ch_gen Gen V *
               term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj)
       + ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match gs with
  | [] => inl ([], [])
  | (v, _) :: gs' =>
      match tf_gen_img V_eq_dec AE v with
      | None => inr (chx_no_gen_image k v)
      | Some xx =>
          match assoc_lookup V_eq_dec v cells with
          | None => inr (chx_no_cell k v)
          | Some (inr _) => inr (chx_cell_not_row k v)
          | Some (inl n) =>
              match sat_repr T n with
              | None => inr (chx_no_repr k n)
              | Some r =>
                  match ch_gen_parts V_eq_dec inj_g inj_s T k AE cells gs' with
                  | inr w => inr w
                  | inl (xs, as') =>
                      inl ((chg_new k v, ch_rename (chg_new k) (chk_new k) xx)
                             :: xs,
                           (chg_new k v, ch_rename inj_g inj_s r) :: as')
                  end
              end
          end
      end
  end.

(* The labelled nulls v of AE's source, in order: yyy(k, v) = AE(v)
   renamed (k,.), bbb(k, v) = the value in the trigger's cell of v. *)
Fixpoint ch_sk_parts {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V) (k : nat)
    (AE : transform V Ty En Sym Fk Att V V V V Obj)
    (cells : list (V * eval_cell V Ty Sym Fk Att G S Obj))
    (ss : list (V * Ty))
    : (list (ch_sk Sk V *
             term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj)
       * list (ch_sk Sk V *
               term V Ty Sym Fk Att (ch_gen Gen V) (ch_sk Sk V) Obj)
       + ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match ss with
  | [] => inl ([], [])
  | (v, _) :: ss' =>
      match tf_sk_img V_eq_dec AE v with
      | None => inr (chx_no_sk_image k v)
      | Some yy =>
          match assoc_lookup V_eq_dec v cells with
          | None => inr (chx_no_cell k v)
          | Some (inl _) => inr (chx_cell_not_value k v)
          | Some (inr t) =>
              match ch_sk_parts V_eq_dec inj_g inj_s k AE cells ss' with
              | inr w => inr w
              | inl (ys, bs) =>
                  inl ((chk_new k v, ch_rename (chg_new k) (chk_new k) yy) :: ys,
                       (chk_new k v, ch_rename inj_g inj_s t) :: bs)
              end
          end
      end
  end.

Definition ch_trigger_parts {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) (k : nat)
    (t : ch_trigger V Ty En Sym Fk Att G S Obj)
    : (ch_parts V Ty En Sym Fk Att Gen Sk Obj
       + ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match q_fk_transform ch_en_eq_dec ch_fk_eq_dec (chtr_query t) chq_unit with
  | inr m => inr (chx_fk_missing k m)
  | inl AE =>
      let cells := er_cells (chtr_row t) in
      match ch_gen_parts V_eq_dec inj_g inj_s T k AE cells
              (inst_gens (tf_src AE)) with
      | inr w => inr w
      | inl (xs, as') =>
          match ch_sk_parts V_eq_dec inj_g inj_s k AE cells
                  (inst_sks (tf_src AE)) with
          | inr w => inr w
          | inl (ys, bs) =>
              inl (mk_ch_parts k (tf_src AE) (tf_dst AE) xs as' ys bs)
          end
      end
  end.

Fixpoint ch_all_parts {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (T : sat_tables V Ty En Sym Fk Att G S Obj) (k : nat)
    (ts : list (ch_trigger V Ty En Sym Fk Att G S Obj))
    : (list (ch_parts V Ty En Sym Fk Att Gen Sk Obj)
       + ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  match ts with
  | [] => inl []
  | t :: ts' =>
      match ch_trigger_parts V_eq_dec inj_g inj_s T k t with
      | inr w => inr w
      | inl p =>
          match ch_all_parts V_eq_dec inj_g inj_s T (Datatypes.S k) ts' with
          | inr w => inr w
          | inl ps => inl (p :: ps)
          end
      end
  end.

(* A coproduct: one node per trigger position, no edges (CQL: shape =
   new DMG<>(T, empty), edges Collections.emptyMap()). *)
Definition ch_coproduct {V Ty En Sym Fk Att Obj : Type}
    (ps : list (nat * inst_pres V Ty En Sym Fk Att V V Obj))
    : diagram V Ty En Sym Fk Att V V Obj nat Empty_set :=
  Build_diagram (map fst ps) [] ps [].

(* The pushout of j: A -> B and k: A -> C (Constraints.pushout). *)
Definition ch_pushout_diagram {V Ty En Sym Fk Att G S Obj : Type}
    (A B C : inst_pres V Ty En Sym Fk Att G S Obj)
    (j k : transform V Ty En Sym Fk Att G S G S Obj)
    : diagram V Ty En Sym Fk Att G S Obj ch_node ch_edge :=
  Build_diagram [chn_A; chn_B; chn_C]
    [(che_A, (chn_A, chn_B)); (che_B, (chn_A, chn_C))]
    [(chn_A, A); (chn_B, B); (chn_C, C)]
    [(che_A, j); (che_B, k)].

(* The round. I has generators G and labelled nulls S, seen in the
   pushout through inj_g, inj_s. ts: the triggers of I.
     o      diverge_warn / diverge_limit for every colimit
     d_co   the decider of the coproducts A0, E0
     d_po   the decider of the pushout, and of the result's questions
     fuel   the step limit of every colimit (saturation)
   The answer: the pushout as an instance, and get(C), the inclusion of
   I into it (gen g |-> (C, inj_g g), null s |-> (C, inj_s s)). *)
Definition ch_round {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
    (S_eq_dec   : forall x y : S,   {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj)
    (ts : list (ch_trigger V Ty En Sym Fk Att G S Obj))
    : (ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
       * transform V Ty En Sym Fk Att G S (ch_g Gen V) (ch_s Sk V) Obj
       + ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)%type :=
  let ts' := dedup_by (ch_trigger_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                         Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec) ts in
  let gdec := ch_gen_eq_dec Gen_eq_dec V_eq_dec in
  let sdec := ch_sk_eq_dec Sk_eq_dec V_eq_dec in
  let up_g := fun p : nat * V => @chg_new Gen V (fst p) (snd p) in
  let up_s := fun p : nat * V => @chk_new Sk V (fst p) (snd p) in
  match ch_all_parts V_eq_dec inj_g inj_s (chi_tables I) 0 ts' with
  | inr w => inr w
  | inl ps =>
      match colimit Nat.eq_dec Spec.rel_sigma_eds.empty_set_eq_dec V_eq_dec
              V_eq_dec V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Obj_eq_dec o d_co fuel (cs_schema C)
              (ch_coproduct (map (fun p => (chp_pos p, chp_front p)) ps)) with
      | cl_ok oa =>
          match colimit Nat.eq_dec Spec.rel_sigma_eds.empty_set_eq_dec
                  V_eq_dec V_eq_dec V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
                  Fk_eq_dec Att_eq_dec Obj_eq_dec o d_co fuel (cs_schema C)
                  (ch_coproduct (map (fun p => (chp_pos p, chp_back p)) ps))
          with
          | cl_ok oe =>
              let A0 := ch_rename_pres up_g up_s (cl_out_pres oa) in
              let E0 := ch_rename_pres up_g up_s (cl_out_pres oe) in
              let I' := ch_rename_pres inj_g inj_s (chi_pres I) in
              let A0E0 := Build_transform A0 E0 (flat_map chp_xxx ps)
                            (flat_map chp_yyy ps) in
              let A0I := Build_transform A0 I' (flat_map chp_aaa ps)
                           (flat_map chp_bbb ps) in
              match colimit ch_node_eq_dec ch_edge_eq_dec gdec sdec V_eq_dec
                      Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                      Obj_eq_dec o d_po fuel (cs_schema C)
                      (ch_pushout_diagram A0 E0 I' A0E0 A0I) with
              | cl_ok op =>
                  let P := cl_out_pres op in
                  inl (mk_ch_inst P (cl_out_tables op) (cl_out_talg op)
                         (ask (d_po fuel (inst_collage P))),
                       Build_transform (chi_pres I) P
                         (map (fun p => (fst p, t_gen (chn_C, inj_g (fst p))))
                              (inst_gens (chi_pres I)))
                         (map (fun p => (fst p, t_sk (chn_C, inj_s (fst p))))
                              (inst_sks (chi_pres I))))
              | r => inr (chx_pushout r)
              end
          | r => inr (chx_back r)
          end
      | r => inr (chx_front r)
      end
  end.

(* ------------------------------------------------------------------ *)
(* Constraints.step: no answer (CQL: null) exactly when there are no    *)
(* triggers.                                                            *)
(* ------------------------------------------------------------------ *)

Inductive ch_step_out (V Ty En Sym Fk Att Gen Sk Obj G S : Type) : Type :=
| chs_none
| chs_trig_stop (w : ch_trig_stop V Ty En Sym Fk Att G S Obj)
| chs_round_stop (w : ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)
| chs_next (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
           (u : transform V Ty En Sym Fk Att G S (ch_g Gen V) (ch_s Sk V) Obj).

Arguments ch_step_out V Ty En Sym Fk Att Gen Sk Obj G S : clear implicits.
Arguments chs_none {V Ty En Sym Fk Att Gen Sk Obj G S}.
Arguments chs_trig_stop {V Ty En Sym Fk Att Gen Sk Obj G S} w.
Arguments chs_round_stop {V Ty En Sym Fk Att Gen Sk Obj G S} w.
Arguments chs_next {V Ty En Sym Fk Att Gen Sk Obj G S} J u.

Definition ch_step {V Ty En Sym Fk Att Gen Sk Obj G S : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
    (S_eq_dec   : forall x y : S,   {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj)
    : ch_step_out V Ty En Sym Fk Att Gen Sk Obj G S :=
  match ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rr rfuel C I with
  | inr w => chs_trig_stop w
  | inl [] => chs_none
  | inl ts =>
      match ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
              Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
              inj_g inj_s o d_co d_po fuel C I ts with
      | inr w => chs_round_stop w
      | inl (J, u) => chs_next J u
      end
  end.

(* ------------------------------------------------------------------ *)
(* Composing the round transforms (ComposeTransform). The images of t's *)
(* declared generators and nulls, with u applied (tc_gens, tc_sks of    *)
(* base_transform_id_comp.v), from t's source to u's target.            *)
(* ------------------------------------------------------------------ *)

Definition ch_compose {V Ty En Sym Fk Att G1 S1 G2 S2 G3 S3 Obj : Type}
    (G1_eq_dec : forall x y : G1, {x = y} + {x <> y})
    (S1_eq_dec : forall x y : S1, {x = y} + {x <> y})
    (G2_eq_dec : forall x y : G2, {x = y} + {x <> y})
    (S2_eq_dec : forall x y : S2, {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att G1 S1 G2 S2 Obj)
    (u : transform V Ty En Sym Fk Att G2 S2 G3 S3 Obj)
    : (transform V Ty En Sym Fk Att G1 S1 G3 S3 Obj
       + tc_error G1 S1 G2 S2)%type :=
  match tc_gens G1_eq_dec G2_eq_dec S2_eq_dec t u (inst_gens (tf_src t)) with
  | inr e => inr e
  | inl gs =>
      match tc_sks S1_eq_dec G2_eq_dec S2_eq_dec t u (inst_sks (tf_src t)) with
      | inr e => inr e
      | inl ss => inl (Build_transform (tf_src t) (tf_dst u) gs ss)
      end
  end.

(* ------------------------------------------------------------------ *)
(* The chase with a round bound.                                        *)
(* ------------------------------------------------------------------ *)

(* The outcome of the chase of I with at most n rounds.
     cho_refused_type_var i v  ED number i has the type-sorted variable
                              v: outside this piece's border, nothing
                              was run
     cho_input_satisfied J t  I has no triggers: J = I, t = identity
                              (CQL returns (I, IdentityTransform))
     cho_done r J t           after r >= 1 rounds no triggers are left:
                              the chased instance J and the composite
                              transform t: I -> J
     cho_not_finished         n rounds have run and triggers remain
                              (the bound is ours; CQL would go on)
     cho_stop_input w         the triggers of I could not be found
     cho_stop_triggers r w    the triggers after round r could not be
                              found
     cho_stop_round r w       round r did not finish
     cho_stop_compose1 e      composing the identity with round 1's
                              transform failed
     cho_stop_compose r e     composing with round r's transform
                              failed (r >= 2) *)
Inductive ch_outcome (V Ty En Sym Fk Att Gen Sk Obj : Type) : Type :=
| cho_refused_type_var (i : nat) (v : V)
| cho_input_satisfied (J : ch_inst V Ty En Sym Fk Att Gen Sk Obj)
                      (t : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj)
| cho_done (r : nat)
           (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
           (t : transform V Ty En Sym Fk Att Gen Sk (ch_g Gen V) (ch_s Sk V)
                  Obj)
| cho_not_finished
| cho_stop_input (w : ch_trig_stop V Ty En Sym Fk Att Gen Sk Obj)
| cho_stop_triggers (r : nat)
    (w : ch_trig_stop V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
| cho_stop_round (r : nat) (w : ch_round_stop V Ty En Sym Fk Att Gen Sk Obj)
| cho_stop_compose1 (e : tc_error Gen Sk Gen Sk)
| cho_stop_compose (r : nat)
    (e : tc_error Gen Sk (ch_g Gen V) (ch_s Sk V)).

Arguments ch_outcome V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments cho_refused_type_var {V Ty En Sym Fk Att Gen Sk Obj} i v.
Arguments cho_input_satisfied {V Ty En Sym Fk Att Gen Sk Obj} J t.
Arguments cho_done {V Ty En Sym Fk Att Gen Sk Obj} r J t.
Arguments cho_not_finished {V Ty En Sym Fk Att Gen Sk Obj}.
Arguments cho_stop_input {V Ty En Sym Fk Att Gen Sk Obj} w.
Arguments cho_stop_triggers {V Ty En Sym Fk Att Gen Sk Obj} r w.
Arguments cho_stop_round {V Ty En Sym Fk Att Gen Sk Obj} r w.
Arguments cho_stop_compose1 {V Ty En Sym Fk Att Gen Sk Obj} e.
Arguments cho_stop_compose {V Ty En Sym Fk Att Gen Sk Obj} r e.

(* The loop after round r >= 1, with n rounds still allowed; J is the
   instance after round r and t: I -> J the composite so far. *)
Fixpoint ch_loop {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (n r : nat)
    (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
    (t : transform V Ty En Sym Fk Att Gen Sk (ch_g Gen V) (ch_s Sk V) Obj)
    {struct n} : ch_outcome V Ty En Sym Fk Att Gen Sk Obj :=
  let gd := ch_g_eq_dec Gen_eq_dec V_eq_dec in
  let sd := ch_s_eq_dec Sk_eq_dec V_eq_dec in
  match ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec gd sd Obj_eq_dec rr rfuel C J with
  | inr w => cho_stop_triggers r w
  | inl [] => cho_done r J t
  | inl ts =>
      match n with
      | O => cho_not_finished
      | Datatypes.S n' =>
          match ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec gd sd
                  ch_g_up ch_s_up o d_co d_po fuel C J ts with
          | inr w => cho_stop_round (Datatypes.S r) w
          | inl (J', u) =>
              match ch_compose Gen_eq_dec Sk_eq_dec gd sd t u with
              | inr e => cho_stop_compose (Datatypes.S r) e
              | inl t' =>
                  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co
                    d_po fuel C n' (Datatypes.S r) J' t'
              end
          end
      end
  end.

(* Constraints.chase(I), with at most n rounds, after the border check.
   This is the piece's top-level function. Inputs, in order: the nine
   decidable equalities; rr, rfuel (ED queries); o, d_co, d_po, fuel
   (colimits); the constraints C; the round bound n; the instance I. *)
Definition ch_chase {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (n : nat)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj)
    : ch_outcome V Ty En Sym Fk Att Gen Sk Obj :=
  match ch_first_type_var C with
  | Some (i, v) => cho_refused_type_var i v
  | None =>
  match ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel C I with
  | inr w => cho_stop_input w
  | inl [] => cho_input_satisfied I (tf_id (chi_pres I))
  | inl ts =>
      match n with
      | O => cho_not_finished
      | Datatypes.S n' =>
          match ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec Gen_eq_dec
                  Sk_eq_dec (@chg_in Gen V) (@chk_in Sk V) o d_co d_po fuel C
                  I ts with
          | inr w => cho_stop_round 1 w
          | inl (J, u) =>
              match ch_compose Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec
                      (tf_id (chi_pres I)) u with
              | inr e => cho_stop_compose1 e
              | inl t =>
                  ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co
                    d_po fuel C n' 1 J t
              end
          end
      end
  end
  end.

(* ================================================================== *)
(* The statements (named propositions, proved elsewhere).              *)
(* ================================================================== *)

(* step answers "no step" (CQL: null) exactly when there are no
   triggers. *)
Definition ch_step_none_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj G S : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
    (S_eq_dec   : forall x y : S,   {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj),
    ch_step V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s rr rfuel
      o d_co d_po fuel C I = chs_none
    <-> ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec G_eq_dec S_eq_dec Obj_eq_dec rr rfuel C I = inl [].

(* The border: the chase refuses with (i, v) exactly when ED number i
   is the first with a type-sorted variable, v the first such variable
   of it (forall variables first). *)
Definition ch_chase_refuses_type_var : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (n : nat)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) (i : nat) (v : V),
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I
      = cho_refused_type_var i v
    <-> ch_first_type_var C = Some (i, v).

(* Within the border, the input comes back unchanged with the identity
   exactly when the input has no triggers (CQL: (I, Identity)). *)
Definition ch_chase_input_satisfied_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (n : nat)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj),
    ch_first_type_var C = None ->
    (ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I
     = cho_input_satisfied I (tf_id (chi_pres I))
     <-> ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
           Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel C I = inl []).

(* A finished run is satisfied (CQL: the loop exits only when step is
   null): the result has no triggers, it took between 1 and n rounds,
   and its transform goes from the input to the result. *)
Definition ch_chase_done_satisfied : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (n : nat)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj) (r : nat)
    (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
    (t : transform V Ty En Sym Fk Att Gen Sk (ch_g Gen V) (ch_s Sk V) Obj),
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I
      = cho_done r J t ->
    ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      (ch_g_eq_dec Gen_eq_dec V_eq_dec) (ch_s_eq_dec Sk_eq_dec V_eq_dec)
      Obj_eq_dec rr rfuel C J = inl []
    /\ 1 <= r /\ r <= n
    /\ tf_src t = chi_pres I /\ tf_dst t = chi_pres J.

(* With bound 0, within the border, the run is not finished exactly
   when the input has a trigger. *)
Definition ch_chase_zero_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj),
    ch_first_type_var C = None ->
    (ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C 0 I
     = cho_not_finished
     <-> exists tr ts,
           ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
             Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel C I
           = inl (tr :: ts)).

(* After round r, with no rounds left, the loop is not finished exactly
   when the current instance has a trigger. *)
Definition ch_loop_zero_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (r : nat)
    (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
    (t : transform V Ty En Sym Fk Att Gen Sk (ch_g Gen V) (ch_s Sk V) Obj),
    ch_loop V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C 0 r J t
      = cho_not_finished
    <-> exists tr ts,
          ch_triggers V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
            Att_eq_dec (ch_g_eq_dec Gen_eq_dec V_eq_dec)
            (ch_s_eq_dec Sk_eq_dec V_eq_dec) Obj_eq_dec rr rfuel C J
          = inl (tr :: ts).

(* The bound only cuts the run short: any answer other than "not
   finished" stays the same with a larger bound. *)
Definition ch_chase_bound_stable : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (rr : option bool) (rfuel : nat) (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj) (n : nat)
    (I : ch_inst V Ty En Sym Fk Att Gen Sk Obj),
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I
      <> cho_not_finished ->
    ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C
      (Datatypes.S n) I
    = ch_chase V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec rr rfuel o d_co d_po fuel C n I.

(* A round that stops at a colimit passes on that colimit's result, and
   that result is not an instance. *)
Definition ch_round_stop_not_ok : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj G S : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
    (S_eq_dec   : forall x y : S,   {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj)
    (ts : list (ch_trigger V Ty En Sym Fk Att G S Obj)),
    let R := ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
               Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec
               inj_g inj_s o d_co d_po fuel C I ts in
    (forall r, R = inr (chx_front r) -> forall x, r <> cl_ok x) /\
    (forall r, R = inr (chx_back r) -> forall x, r <> cl_ok x) /\
    (forall r, R = inr (chx_pushout r) -> forall x, r <> cl_ok x).

(* A finished round's transform is get(C): from the round's input to
   its result, each listed generator g sent to (C, inj_g g), each
   listed labelled null s to (C, inj_s s). *)
Definition ch_round_inclusion : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj G S : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (G_eq_dec   : forall x y : G,   {x = y} + {x <> y})
    (S_eq_dec   : forall x y : S,   {x = y} + {x <> y})
    (inj_g : G -> ch_gen Gen V) (inj_s : S -> ch_sk Sk V)
    (o : diverge_opts)
    (d_co : decider V Ty En Sym Fk Att (nat * V) (nat * V) Obj
              (collage V Ty En Sym Fk Att (nat * V) (nat * V) Obj))
    (d_po : decider V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj
              (collage V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj))
    (fuel : nat) (C : constraints V Ty En Sym Fk Att Obj)
    (I : ch_inst V Ty En Sym Fk Att G S Obj)
    (ts : list (ch_trigger V Ty En Sym Fk Att G S Obj))
    (J : ch_inst V Ty En Sym Fk Att (ch_g Gen V) (ch_s Sk V) Obj)
    (u : transform V Ty En Sym Fk Att G S (ch_g Gen V) (ch_s Sk V) Obj),
    ch_round V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec G_eq_dec S_eq_dec inj_g inj_s o d_co
      d_po fuel C I ts = inl (J, u) ->
    tf_src u = chi_pres I /\ tf_dst u = chi_pres J /\
    (forall g e, In (g, e) (inst_gens (chi_pres I)) ->
       tf_gen_img G_eq_dec u g = Some (t_gen (chn_C, inj_g g))) /\
    (forall s ty, In (s, ty) (inst_sks (chi_pres I)) ->
       tf_sk_img S_eq_dec u s = Some (t_sk (chn_C, inj_s s))).

(* The triggers of one ED are exactly its unmet front rows. *)
Definition ch_unmet_exact : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (i : nat) (Q : query V Ty En Sym Fk Att ch_en ch_fk Empty_set Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
    (fronts backs es : list (eval_row V Ty ch_en Sym Fk Att Gen Sk Obj)),
    ch_unmet V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q fronts backs
      = inl es ->
    forall e, In e es <->
      (In e fronts /\
       ch_met V_eq_dec Fk_eq_dec Att_eq_dec Sk_eq_dec i Q T A q e backs
       = inl false).
