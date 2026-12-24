(* Piece base-mapping-eqs: a mapping must respect the source equations.
   For each equation  forall (x: en). lhs = rhs  of the source schema,
   in order: translate lhs, then rhs, along the mapping
   (Spec.base_translate); take the image en2 of en; ask the target
   schema's decider whether the two translated sides are equal in the
   context (x: en2). The first equation the decider does not answer
   "equal" makes the check refuse. The check is skipped entirely when
   CQL's switch doNotCheckEquations is on; for a mapping literal that
   switch is the option dont_validate_unsafe (default false), read from
   the mapping's own options block laid over the program's.
   Also here: the condition "the mapping respects the source equations",
   stated without computing anything, for any relation on translated
   pairs; and CQL's refusal text, given printers for terms.
   Not here: the shape check of a mapping (base-mapping-check, which CQL
   runs first), translation itself (base-translate), any concrete
   decider or the choice among them (the base-decide pieces), what "provable"
   means (base-decide-sound), the check that an option name is allowed
   for an expression, and how terms are printed.
   Sources: CQL `Mapping.validate`,
   the `Mapping` constructor, `MapExpRaw.eval0`, `CqlOptions`,
   `CqlEnv`, `Schema`, `DP`, `CqlProver`, `KBtoDP`, `MappingTest`;
   paper Defs. `def:APr`, `def:alg_equations`, `sch_mapping`; Lean
   `KHom.Resp`, `PresHom`.*)

From Stdlib Require Import List String Ascii.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_decide Spec.base_decide_free
  Spec.base_collage.

(* ------------------------------------------------------------------ *)
(* The switch, for a mapping literal: the option dont_validate_unsafe. *)
(* ------------------------------------------------------------------ *)

(* An options block: (key, value) pairs as written, in order, both
   strings.  CQL: List<Pair<String, String>>, turned into a
   Map<String, String> by Util.toMapSafely. *)
Definition opt_block : Type := list (string * string).

(* The option's name.  CQL: CqlOption.dont_validate_unsafe. *)
Definition dont_validate_unsafe_key : string := "dont_validate_unsafe"%string.

(* Its default.  CQL: getDefault, case dont_validate_unsafe -> false. *)
Definition dont_validate_unsafe_default : bool := false.

(* One character to lower case, A-Z only (see statement.md: only the
   words "true" and "false" are compared after lowering). *)
Definition ascii_lower (c : ascii) : ascii :=
  let n := nat_of_ascii c in
  if andb (Nat.leb 65 n) (Nat.leb n 90) then ascii_of_nat (n + 32) else c.

Fixpoint string_lower (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c s' => String (ascii_lower c) (string_lower s')
  end.

(* A value read as a boolean.  CQL: CqlOption.getBoolean: lower-cased,
   "true" gives true, "false" gives false, anything else is refused
   ("neither true nor false"). None is that refusal. *)
Definition opt_bool (v : string) : option bool :=
  let s := string_lower v in
  if String.eqb s "true"%string then Some true
  else if String.eqb s "false"%string then Some false
  else None.

(* The value written for a key in a block: the first entry. Once the
   block has passed two_bindings below, every entry of a key has that
   same value, so this is the value of CQL's map. *)
Fixpoint opt_lookup (k : string) (b : opt_block) : option string :=
  match b with
  | [] => None
  | (k', v) :: b' => if String.eqb k k' then Some v else opt_lookup k b'
  end.

(* A key given two distinct values in one block.  CQL: toMapSafely puts
   the entries in order with putSafely, which refuses an entry whose key
   already has a different value: "Two distinct bindings for k: v and
   old". The same value twice is accepted. The answer is the first such
   entry met: (key, its value v, the value old the key already had). *)
Fixpoint two_bindings_from (seen b : opt_block)
  : option (string * string * string) :=
  match b with
  | [] => None
  | (k, v) :: b' =>
      match opt_lookup k seen with
      | Some old =>
          if String.eqb v old then two_bindings_from seen b'
          else Some (k, v, old)
      | None => two_bindings_from (seen ++ [(k, v)]) b'
      end
  end.

Definition two_bindings (b : opt_block) : option (string * string * string) :=
  two_bindings_from [] b.

(* Which block a complaint is about. *)
Inductive opt_where : Type :=
| ow_program    (* the program's top-level options block *)
| ow_mapping.   (* the mapping literal's own options block *)

(* Why the switch could not be read. *)
Inductive opt_error : Type :=
| oe_two_bindings (w : opt_where) (key v old : string)
    (* in block w, key is given v after it was given old, with v <> old
       (CQL: "Two distinct bindings for key: v and old") *)
| oe_not_bool (w : opt_where) (key value : string).
    (* in block w, the value given for key is neither true nor false, in
       any case of letters (CQL: "In {...}, neither true nor false:
...") *)

Inductive opt_result : Type :=
| opt_ok (b : bool)
| opt_err (e : opt_error).

(* The switch of a mapping literal, in the order CQL meets the faults:
     1. the mapping's block is made a map when the literal is parsed
        (MapExpRaw constructor, toMapSafely): two distinct bindings of a
        key are refused;
     2. the program's block is made a map when the program is read
        (Program constructor, toMapSafely), and
     3. each of its options is read then (new CqlOptions(map,
        initialOptions), getFromMap): a value of dont_validate_unsafe
        that is not a boolean is refused, whether or not the mapping's
        block names the option;
     4. when the mapping is evaluated, new CqlOptions(options,
        env.defaults) reads the mapping's own value of the option the
        same way, and getOrDefault gives: the mapping's value if its
        block names the option, else the program's, else the default
        false.
   Only the option dont_validate_unsafe has its value read here; the
   values of other options are not this piece. *)
Definition read_switch_value (w : opt_where) (v : string) : opt_result :=
  match opt_bool v with
  | Some b => opt_ok b
  | None => opt_err (oe_not_bool w dont_validate_unsafe_key v)
  end.

Definition map_literal_dont_validate (prog_opts map_opts : opt_block)
  : opt_result :=
  match two_bindings map_opts with
  | Some (k, v, old) => opt_err (oe_two_bindings ow_mapping k v old)
  | None =>
  match two_bindings prog_opts with
  | Some (k, v, old) => opt_err (oe_two_bindings ow_program k v old)
  | None =>
  let prog_val :=
    match opt_lookup dont_validate_unsafe_key prog_opts with
    | Some v => read_switch_value ow_program v
    | None => opt_ok dont_validate_unsafe_default
    end in
  match prog_val with
  | opt_err e => opt_err e
  | opt_ok pb =>
      match opt_lookup dont_validate_unsafe_key map_opts with
      | Some v => read_switch_value ow_mapping v
      | None => opt_ok pb
      end
  end
  end
  end.

(* Equality on Empty_set, the type of generators and labelled nulls of
   a schema term: there is nothing to compare. *)
Definition empty_set_eq_dec (x y : Empty_set) : {x = y} + {x <> y} :=
  match x with end.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Section MappingEqs.

  (* What a mapping is built from (see base_mapping.v). *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  (* For comparing two target terms (the decider's first step, below). *)
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation Map  := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation seq  := (sch_eq V Ty En1 Sym Fk1 Att1 Obj).
  Local Abbreviation tm1  := (sch_term V Ty Sym Fk1 Att1 Obj).
  Local Abbreviation tm2  := (sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation ctx2 := (dp_ctx V Ty En2).
  (* A decider of the target schema, built (or refused): questions are
     about target schema terms (no generators, no labelled nulls). *)
  Local Abbreviation dst_dp :=
    (built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj).
  Local Abbreviation theory2 :=
    (kb_theory V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj).

  (* Translate a source schema term along M.  CQL: trans(eq.second). *)
  Definition trans_sch (M : Map) (t : tm1) :=
    map_trans_term (Gen := Empty_set) (Sk := Empty_set)
      V_eq_dec Fk1_eq_dec Att1_eq_dec M t.

  (* The context of the translated equation: the same variable, with
     the image of its entity.  CQL: Collections.singletonMap(eq.first.first,
     Chc.inRight(ens.get(eq.first.second))). *)
  Definition eq_ctx2 (e : seq) (en2 : En2) : ctx2 :=
    [(sch_eq_var e, inr en2)].

  (* The target schema's decider, as CQL holds it (dst.dp): a decider
     built, with a step limit, on the theory of the target schema's
     collage, typeside equations included (Schema.collage, toKB). The
     check below takes the built decider itself, as CQL's validate
     reads the field. *)
  Definition target_dp
      (d : decider V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj theory2)
      (fuel : nat) (M : Map) : dst_dp :=
    d fuel (col_to_kb
              (@sch_collage V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj
                 (map_dst M))).

  (* Asking the target's decider, as validate does through dst.dp: the
     shared first step of CQL's wrapper (KBtoDP.eq, `if
     (lhs.equals(rhs)) return true;`) answers "equal" when the two
     sides are the same term, and only otherwise is the decider itself
     asked. Spec.base_decide's same_term_first on `ask dp`. *)
  Definition dst_ask (dp : dst_dp) : ctx2 -> tm2 -> tm2 -> decide_answer :=
    same_term_first V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      empty_set_eq_dec empty_set_eq_dec Obj_eq_dec (ask dp).

  (* Which side of an equation. *)
  Inductive eq_side : Type := side_lhs | side_rhs.

  (* Why a mapping is refused by this check. Each names the source
     equation concerned. *)
  Inductive eqs_error : Type :=
  | ee_trans (e : seq) (side : eq_side) (err : trans_error Fk1 Att1)
      (* that side of e cannot be translated: a foreign key or attribute
         in it has no image (CQL: trans fails with an exception) *)
  | ee_no_en_image (e : seq)
      (* the entity of e's variable has no image (CQL: ens.get gives
         null, and Chc.inRight refuses it) *)
  | ee_not_provable (e : seq) (lhs2 rhs2 : tm2)
      (* e translates to lhs2 = rhs2 and the target's decider answers
         "not equal" (CQL: "Source schema equation... which is not
         provable in the target schema....") *)
  | ee_undecided (e : seq) (lhs2 rhs2 : tm2) (why : decide_reason).
      (* e translates to lhs2 = rhs2 and the target's decider did not
         decide, or was refused when built (CQL: an exception from the
         decider, or from building the target schema) *)

  (* The answer of the check. *)
  Inductive eqs_check_result : Type :=
  | eqs_ok
      (* every source equation was checked and holds in the target *)
  | eqs_skipped
      (* doNotCheckEquations was on: nothing was checked *)
  | eqs_bad (err : eqs_error).

  (* One equation.  CQL: the body of the loop in Mapping.validate. *)
  Definition check_one_eq (dp : dst_dp) (M : Map) (e : seq)
    : option eqs_error :=
    match trans_sch M (sch_eq_lhs e) with
    | tr_err err => Some (ee_trans e side_lhs err)
    | tr_ok l2 =>
        match trans_sch M (sch_eq_rhs e) with
        | tr_err err => Some (ee_trans e side_rhs err)
        | tr_ok r2 =>
            match map_en_img En1_eq_dec M (sch_eq_en e) with
            | None => Some (ee_no_en_image e)
            | Some en2 =>
                match dst_ask dp (eq_ctx2 e en2) l2 r2 with
                | d_equal => None
                | d_not_equal => Some (ee_not_provable e l2 r2)
                | d_undecided why => Some (ee_undecided e l2 r2 why)
                end
            end
        end
    end.

  (* The first fault along the equations, in order. *)
  Fixpoint first_eq_error (dp : dst_dp) (M : Map) (l : list seq)
    : option eqs_error :=
    match l with
    | [] => None
    | e :: l' =>
        match check_one_eq dp M e with
        | Some err => Some err
        | None => first_eq_error dp M l'
        end
    end.

  (* The check.  CQL: the end of Mapping.validate(doNotCheckEquations),
     with dp = dst.dp and the equations src.eqs. *)
  Definition map_eqs_check (dont_check : bool) (dp : dst_dp) (M : Map)
    : eqs_check_result :=
    if dont_check then eqs_skipped
    else
      match first_eq_error dp M (sch_eqs (map_src M)) with
      | None => eqs_ok
      | Some err => eqs_bad err
      end.

  (* The check for a mapping literal: the switch read from the options
     first (a bad value is refused), then the check. *)
  Inductive literal_eqs_result : Type :=
  | lit_opt_err (e : opt_error)
  | lit_checked (r : eqs_check_result).

  Definition map_literal_eqs_check (prog_opts map_opts : opt_block)
      (dp : dst_dp) (M : Map) : literal_eqs_result :=
    match map_literal_dont_validate prog_opts map_opts with
    | opt_err e => lit_opt_err e
    | opt_ok b => lit_checked (map_eqs_check b dp M)
    end.

  (* ---------------------------------------------------------------- *)
  (* The condition, stated without computing anything.                 *)
  (* ---------------------------------------------------------------- *)

  (* The source equation e, translated along M, is in the relation R:
     its entity has an image en2, both sides translate, and R relates
     the two translations in the context (x: en2). *)
  Definition eq_respected (R : ctx2 -> tm2 -> tm2 -> Prop) (M : Map)
      (e : seq) : Prop :=
    exists en2 l2 r2,
      map_en_img En1_eq_dec M (sch_eq_en e) = Some en2
      /\ trans_sch M (sch_eq_lhs e) = tr_ok l2
      /\ trans_sch M (sch_eq_rhs e) = tr_ok r2
      /\ R (eq_ctx2 e en2) l2 r2.

  (* M respects the source equations under R: every source equation is
     respected. With R the provable equality of the target theory this
     is the paper's condition F(t) ~=_{E'} F(t') for each equation
     t = t' (def:APr, Lean KHom.Resp); with R "the target's decider
     answers equal" it is CQL's. *)
  Definition map_respects_eqs (R : ctx2 -> tm2 -> tm2 -> Prop) (M : Map)
    : Prop :=
    forall e, In e (sch_eqs (map_src M)) -> eq_respected R M e.

  (* "The target's decider, reached as validate reaches it, answers
     equal", as a relation. *)
  Definition dp_says_equal (dp : dst_dp) : ctx2 -> tm2 -> tm2 -> Prop :=
    fun c l r => dst_ask dp c l r = d_equal.

  (* When a complaint is true of the mapping M and the decider dp. *)
  Definition eqs_error_holds (dp : dst_dp) (M : Map) (err : eqs_error)
    : Prop :=
    match err with
    | ee_trans e side te =>
        In e (sch_eqs (map_src M))
        /\ trans_sch M (match side with
                        | side_lhs => sch_eq_lhs e
                        | side_rhs => sch_eq_rhs e
                        end) = tr_err te
    | ee_no_en_image e =>
        In e (sch_eqs (map_src M))
        /\ map_en_img En1_eq_dec M (sch_eq_en e) = None
    | ee_not_provable e l2 r2 =>
        In e (sch_eqs (map_src M))
        /\ trans_sch M (sch_eq_lhs e) = tr_ok l2
        /\ trans_sch M (sch_eq_rhs e) = tr_ok r2
        /\ exists en2, map_en_img En1_eq_dec M (sch_eq_en e) = Some en2
                       /\ dst_ask dp (eq_ctx2 e en2) l2 r2 = d_not_equal
    | ee_undecided e l2 r2 why =>
        In e (sch_eqs (map_src M))
        /\ trans_sch M (sch_eq_lhs e) = tr_ok l2
        /\ trans_sch M (sch_eq_rhs e) = tr_ok r2
        /\ exists en2, map_en_img En1_eq_dec M (sch_eq_en e) = Some en2
                       /\ dst_ask dp (eq_ctx2 e en2) l2 r2 = d_undecided why
    end.

  (* ---------------------------------------------------------------- *)
  (* CQL's refusal text, given printers for terms (how CQL prints a    *)
  (* term is not this piece).                                          *)
  (* ---------------------------------------------------------------- *)

  Variable show1 : tm1 -> string.
  Variable show2 : tm2 -> string.

  (* CQL: Mapping.validate's message for an equation that is not
     provable. *)
  Definition not_provable_msg (e : seq) (l2 r2 : tm2) : string :=
    append "Source schema equation "
    (append (show1 (sch_eq_lhs e))
    (append " = "
    (append (show1 (sch_eq_rhs e))
    (append " translates to "
    (append (show2 l2)
    (append " = "
    (append (show2 r2)
     ", which is not provable in the target schema.  To proceed, consider removing it from the source or adding more equations to the target."%string))))))).

End MappingEqs.

Arguments trans_sch {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _ _ _.
Arguments eq_ctx2 {V Ty Sym En1 Fk1 Att1 En2 Obj} _ _.
Arguments target_dp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} _ _ _.
Arguments dst_ask {V Ty Sym En2 Fk2 Att2 Obj} _ _ _ _ _ _ _ _ _ _.
Arguments ee_trans {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _ _ _.
Arguments ee_no_en_image {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _.
Arguments ee_not_provable {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _ _ _.
Arguments ee_undecided {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _ _ _ _.
Arguments eqs_ok {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj}.
Arguments eqs_skipped {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj}.
Arguments eqs_bad {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _.
Arguments check_one_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _ _ _ _ _ _ _.
Arguments first_eq_error {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _ _ _ _ _ _ _.
Arguments map_eqs_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _ _ _ _ _ _ _.
Arguments lit_opt_err {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _.
Arguments lit_checked {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _.
Arguments map_literal_eqs_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _ _ _ _ _ _ _ _.
Arguments eq_respected {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _ _.
Arguments map_respects_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _.
Arguments dp_says_equal {V Ty Sym En2 Fk2 Att2 Obj} _ _ _ _ _ _ _ _ _ _.
Arguments eqs_error_holds {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
  _ _ _ _ _ _ _ _ _ _ _ _.
Arguments not_provable_msg {V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj} _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_mapping_eqs.v). Statements only.      *)
(* ------------------------------------------------------------------ *)

(* With the switch on, nothing is checked. *)
Definition map_eqs_check_skip : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec true dp M
    = eqs_skipped.

(* With the switch off, the check answers "ok" exactly when every source
   equation, translated, is answered "equal" by the target's decider
   (reached as validate reaches it, dst_ask). *)
Definition map_eqs_check_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec false dp M
    = eqs_ok
    <-> map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
          (dp_says_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            Obj_eq_dec dp) M.

(* Every complaint is true, and is about the first source equation that
   is not answered "equal": all equations before it are respected. *)
Definition map_eqs_check_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (err : eqs_error V Ty Sym En1 Fk1 Att1 Fk2 Att2 Obj),
    map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec false dp M
    = eqs_bad err ->
    eqs_error_holds V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dp M err
    /\ exists before after e,
         sch_eqs (map_src M) = before ++ e :: after
         /\ (forall e', In e' before ->
               eq_respected V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                 (dp_says_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            Obj_eq_dec dp) M e')
         /\ match err with
            | ee_trans e0 _ _ | ee_no_en_image e0
            | ee_not_provable e0 _ _ | ee_undecided e0 _ _ _ => e0 = e
            end.

(* The check refuses with "not provable" only when the decider answered
   "not equal": a decider that did not decide never yields that
   complaint, and two sides that are the same term never do either. *)
Definition map_eqs_not_provable_only_if_not_equal : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj)
         (l2 r2 : sch_term V Ty Sym Fk2 Att2 Obj),
    map_eqs_check V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec false dp M
    = eqs_bad (ee_not_provable e l2 r2) ->
    l2 <> r2
    /\ exists en2,
         map_en_img En1_eq_dec M (sch_eq_en e) = Some en2
         /\ ask dp [(sch_eq_var e, inr en2)] l2 r2 = d_not_equal.

(* A source equation whose two sides translate to the same term is
   respected, whatever the decider is, even one refused when built. *)
Definition map_eqs_same_term_respected : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dp : built V Ty En2 Sym Fk2 Att2 Empty_set Empty_set Obj)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (e : sch_eq V Ty En1 Sym Fk1 Att1 Obj)
         (en2 : En2) (t2 : sch_term V Ty Sym Fk2 Att2 Obj),
    map_en_img En1_eq_dec M (sch_eq_en e) = Some en2 ->
    trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_lhs e) = tr_ok t2 ->
    trans_sch V_eq_dec Fk1_eq_dec Att1_eq_dec M (sch_eq_rhs e) = tr_ok t2 ->
    eq_respected V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec (dp_says_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            Obj_eq_dec dp) M e.

(* Reading a block: no complaint exactly when no key is given two
   different values (keys_agree of Spec.base_term_type). *)
Definition two_bindings_none_iff : Prop :=
  forall b : opt_block, two_bindings b = None <-> keys_agree b.

(* A key given two different values, in either block, is refused. *)
Definition map_literal_dont_validate_two_bindings : Prop :=
  forall prog_opts map_opts : opt_block,
    (two_bindings map_opts <> None \/ two_bindings prog_opts <> None) ->
    exists e, map_literal_dont_validate prog_opts map_opts = opt_err e.

(* The program's value of the option, when present, must be a boolean,
   even when the mapping's block names the option. *)
Definition map_literal_dont_validate_prog_bad : Prop :=
  forall (prog_opts map_opts : opt_block) (v : string),
    opt_lookup dont_validate_unsafe_key prog_opts = Some v ->
    opt_bool v = None ->
    exists e, map_literal_dont_validate prog_opts map_opts = opt_err e.

(* With both blocks read without complaint and neither naming the
   option, the switch is false. *)
Definition map_literal_dont_validate_default : Prop :=
  forall prog_opts map_opts : opt_block,
    two_bindings map_opts = None ->
    two_bindings prog_opts = None ->
    opt_lookup dont_validate_unsafe_key map_opts = None ->
    opt_lookup dont_validate_unsafe_key prog_opts = None ->
    map_literal_dont_validate prog_opts map_opts = opt_ok false.

(* With both blocks read without complaint and the program's value (if
   any) a boolean, the mapping's own value decides when it names the
   option. *)
Definition map_literal_dont_validate_own_first : Prop :=
  forall (prog_opts map_opts : opt_block) (v : string),
    two_bindings map_opts = None ->
    two_bindings prog_opts = None ->
    (forall pv, opt_lookup dont_validate_unsafe_key prog_opts = Some pv ->
       opt_bool pv <> None) ->
    opt_lookup dont_validate_unsafe_key map_opts = Some v ->
    map_literal_dont_validate prog_opts map_opts
    = read_switch_value ow_mapping v.
