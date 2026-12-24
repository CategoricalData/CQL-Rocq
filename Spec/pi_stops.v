(* Piece pi-stops: Pi says so when it runs out of steps.
   Pi itself is computed by pi_inst (pi_inst.v), with one step limit
   `fuel` shared by every saturation (of I, and of y(t) for each entity
   t of T), every decider, and the listing of the values of the types.
   This file says what pi_inst reports when it cannot finish:
     - running out of the step limit is never reported as an answer:
       if a larger step limit could change the outcome, the run stopped
       with a reason that says the step limit ran out
       (pi_says_so_when_out_of_steps); an answer, once given, is the
       answer for every larger step limit (pi_more_fuel_same_answer);
     - an answer that lists the values of the types lists them all: one
       more round of applying the typeside's functions adds nothing
       (pi_ok_values_closed);
     - being unable to list the values of a type is never an answer:
       when values were listed, every external type of I's typeside has
       a class whose values can be listed (pi_ok_types_listable).
   The two statements about larger step limits are made for deciders
   that themselves keep their answers with more steps
   (decider_keeps_decided, decider_says_so).
   Not here: the computation itself (pi-inst); refusing I on the wrong
   schema (pi-check).*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_saturate
  Spec.pi_repr Spec.base_talg Spec.base_transform_check Spec.base_term_type
  Spec.base_sig Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.pi_inst.

(* ------------------------------------------------------------------ *)
(* Does a reason say that the step limit ran out?                      *)
(* ------------------------------------------------------------------ *)

(* A decider's reason: dr_out_of_steps is "the step limit ran out";
   dr_cannot is any other reason. *)
Definition reason_out_of_steps (why : Spec.base_decide.decide_reason) : bool :=
  match why with
  | Spec.base_decide.dr_out_of_steps => true
  | Spec.base_decide.dr_cannot _ => false
  end.

(* An answer is settled unless it is "did not decide, the step limit
   ran out". "Equal", "not equal" and "did not decide" for any other
   reason are settled. *)
Definition answer_settled (a : Spec.base_decide.decide_answer) : bool :=
  match a with
  | Spec.base_decide.d_undecided why => negb (reason_out_of_steps why)
  | Spec.base_decide.d_equal | Spec.base_decide.d_not_equal => true
  end.

(* Saturation stopped because the step limit ran out: its own count ran
   out, or its decider ran out while being built or while answering. *)
Definition sat_stop_out_of_steps {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (w : Spec.base_saturate.sat_stop V Ty En Sym Fk Att Gen Sk Obj) : bool :=
  match w with
  | Spec.base_saturate.ss_out_of_steps => true
  | Spec.base_saturate.ss_refused why => reason_out_of_steps why
  | Spec.base_saturate.ss_undecided _ _ why => reason_out_of_steps why
  | Spec.base_saturate.ss_variable _ => false
  | Spec.base_saturate.ss_no_row _ _ => false
  end.

(* y(t) has no tables because its saturation ran out of steps. *)
Definition repr_stop_out_of_steps {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (w : Spec.pi_repr.repr_stop V Ty En Sym Fk Att Gen Sk Obj) : bool :=
  match w with
  | Spec.pi_repr.rs_sat s => sat_stop_out_of_steps s
  | Spec.pi_repr.rs_not_entity _ => false
  end.

(* The type algebra stopped because a saturation ran out of steps. *)
Definition talg_stop_out_of_steps {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (w : Spec.base_talg.talg_stop V Ty En Sym Fk Att Gen Sk Obj) : bool :=
  match w with
  | Spec.base_talg.ta_sat s => sat_stop_out_of_steps s
  | _ => false
  end.

(* The check of a candidate complained that its decider ran out of
   steps. *)
Definition tfc_error_out_of_steps
    {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (e : Spec.base_transform_check.tfc_error
           V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) : bool :=
  match e with
  | Spec.base_transform_check.tce_undecided _ _ _ why => reason_out_of_steps why
  | _ => false
  end.

(* Pi stopped because the step limit ran out, somewhere: saturating I or
   y(t), building or asking a decider (fixing a null, listing values,
   following a foreign key, checking a candidate), or listing values
   round after round. Every other reason is false. *)
Definition pi_stop_out_of_steps
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}
    (w : Spec.pi_inst.pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls)
    : bool :=
  match w with
  | Spec.pi_inst.pis_inst_sat s => sat_stop_out_of_steps s
  | Spec.pi_inst.pis_repr _ s => repr_stop_out_of_steps s
  | Spec.pi_inst.pis_talg _ s => talg_stop_out_of_steps s
  | Spec.pi_inst.pis_fix_undecided _ _ _ why => reason_out_of_steps why
  | Spec.pi_inst.pis_list_undecided _ _ why => reason_out_of_steps why
  | Spec.pi_inst.pis_list_out_of_steps => true
  | Spec.pi_inst.pis_fk_undecided _ _ why => reason_out_of_steps why
  | Spec.pi_inst.pis_check _ e => tfc_error_out_of_steps e
  | _ => false
  end.

(* ------------------------------------------------------------------ *)
(* Deciders that keep their answers with more steps.                   *)
(* ------------------------------------------------------------------ *)

(* With more steps, a decider that was built is still built, and every
   question it decided ("equal" or "not equal") gets the same answer. *)
Definition decider_keeps_decided {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj Th) : Prop :=
  forall (n m : nat) (th : Th)
         (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj),
    n <= m ->
    d n th = Spec.base_decide.built_ok q ->
    exists q' : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj,
      d m th = Spec.base_decide.built_ok q' /\
      forall (c : Spec.base_decide.dp_ctx V Ty En)
             (l r : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
        Spec.base_decide.answer_decided (q c l r) = true ->
        q' c l r = q c l r.

(* The decider itself says so when it runs out of steps: with more
   steps, a refusal for a reason other than "the step limit ran out" is
   the same refusal, a decider that was built is still built, and every
   settled answer is the same. *)
Definition decider_says_so {V Ty En Sym Fk Att Gen Sk Obj Th : Type}
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj Th) : Prop :=
  forall (n m : nat) (th : Th),
    n <= m ->
    (forall why : Spec.base_decide.decide_reason,
       d n th = Spec.base_decide.built_refused why ->
       reason_out_of_steps why = false ->
       d m th = Spec.base_decide.built_refused why) /\
    (forall q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj,
       d n th = Spec.base_decide.built_ok q ->
       exists q' : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj,
         d m th = Spec.base_decide.built_ok q' /\
         forall (c : Spec.base_decide.dp_ctx V Ty En)
                (l r : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
           answer_settled (q c l r) = true ->
           q' c l r = q c l r).

(* ------------------------------------------------------------------ *)
(* The statements.                                                     *)
(* ------------------------------------------------------------------ *)

(* An answer is not an artefact of the step limit: if Pi answers with
   step limit n, it gives the same answer with every step limit m >= n
   (for deciders that keep their decided answers). *)
Definition pi_more_fuel_same_answer : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (n m size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    decider_keeps_decided dI ->
    decider_keeps_decided dY ->
    n <= m ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY n size M IP
    = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY m size M IP
    = Spec.pi_inst.pi_ok o.

(* Pi says so when it runs out of steps: if Pi stops with step limit n
   for a reason that does not say the step limit ran out, it stops for
   the same reason with every step limit m >= n (for deciders that say
   so). Together with pi_more_fuel_same_answer: whenever a larger step
   limit gives a different outcome, the outcome with the smaller one
   was a stop whose reason says the step limit ran out. *)
Definition pi_says_so_when_out_of_steps : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (n m size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (w : Spec.pi_inst.pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls),
    decider_says_so dI ->
    decider_says_so dY ->
    n <= m ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY n size M IP
    = Spec.pi_inst.pi_fail w ->
    pi_stop_out_of_steps w = false ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY m size M IP
    = Spec.pi_inst.pi_fail w.

(* An answer never carries a list of values cut off by the step limit:
   when Pi answers with listed values vs, one more round (every function
   symbol of I's typeside applied to the listed values, asked of the
   same decider) adds nothing and leaves vs as it is. *)
Definition pi_ok_values_closed : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    Spec.pi_inst.pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
      Ty_eq_dec
      (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
      (Spec.base_saturate.first_keys Sym_eq_dec
         (Spec.base_sig.sig_syms
            (Spec.base_typeside.ts_sig
               (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP)))))
      vs false
    = Spec.pi_inst.pi_ok (vs, false).

(* Being unable to list the values of a type is never an answer: when
   Pi answers with listed values, every type of I's typeside that is an
   external type has a class whose values can be listed (CQL: otherwise
   "Cannot enumerate"). *)
Definition pi_ok_types_listable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)))
         (ty : Ty) (c : Cls),
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    In ty (Spec.pi_inst.pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj IP) ->
    Spec.base_saturate.key_lookup Ty_eq_dec ty java_tys = Some c ->
    exists os : list Obj, cls_enum c = Some os.
