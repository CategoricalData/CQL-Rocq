(* Piece base-inst-model-sound: a well-formed instance's saturated tables
   and type algebra are a model of its theory; provable equations hold
   (with declared literals).

   The model of an instance presentation I on a schema S, once
   saturation has built its tables T (base_saturate.v) and talg_of its
   type algebra A (base_talg.v):
     - an entity en is read as the rows of en in T (sat_en);
     - a type ty is read as the closed terms of A that have sort ty,
       two of them being one value when they are provably equal in A;
       both read in ONE theory, ims_talg_theory S A ms: the typeside's
       equations, A's equations, and a fixed list ms of declared
       external values (nothing added per term);
     - a generator is read as its row (sat_gen), a foreign key as the
       map of rows T gives (sat_fk), an attribute at a row as the
       generator of A for that row and attribute (talg_att_value), a
       labelled null as its generator of A (talg_sk_value), an external
       value as itself, a typeside symbol as the term it builds.
   A term with variables is read under a valuation rho, giving each
   variable a value (ims_eval). Nothing fails silently: a value the
   tables or A do not hold gives None.

   Two statements, for any list js of external values declared in the
   instance's theory (pi_inst.v's pi_dec_collage) and any list ms the
   model's type side declares that holds js and every external value
   of I's collage equations (ims_declares_enough):
     - inst_model_is_model  (paper Def. def:algebra and Prop.
       algs_on_presented_theory; Lean Structure and IsModel): every
       term with a sort in a declared context has a value of that sort
       under every valuation of the context, and equal valuations give
       equal values; every equation of the theory holds;
     - inst_model_sound     (Lean Provable.interp_eq): every equation
       provable in the theory holds.
   Claimed only for a well-formed schema (sch_wf) and a well-formed
   instance presentation on it (inst_wf), when the entity-side decider
   is built and answers rightly, saturation finishes and talg_of
   finishes. Nothing is claimed about runs that stop.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg.
(* Loaded without Import: their names are used qualified only. *)
From CqlCoq Require Spec.base_schema Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_term_type Spec.base_schema_check
  Spec.base_instance_check Spec.pi_inst Spec.pi_universal.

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
(* The type side: the type algebra read as a presentation.             *)
(* ------------------------------------------------------------------ *)

(* The type algebra A over the typeside of S, as an instance
   presentation: over the schema with S's typeside and no entities,
   foreign keys, attributes or schema equations; no generators; A's
   generators as its labelled nulls, with their types; A's equations as
   its equations. Its collage holds the typeside's symbols and
   equations, A's generators and A's equations. (The same presentation
   as eval_id_law.v's eil_talg_pres, written out here.) *)
Definition ims_talg_pres {V Ty En Sym Fk Att Sk Obj : Type}
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    : inst_pres V Ty Empty_set Sym Empty_set Empty_set Empty_set
        (talg_gen Sk Att) Obj :=
  Build_inst_pres
    (Spec.base_schema.Build_schema (Spec.base_schema.sch_ts S) [] [] [] [])
    []
    (talg_sks A)
    (map (fun p => Build_inst_eq (fst p) (snd p)) (talg_eqs A)).

(* The one theory the model's type side is read in: the theory of
   ims_talg_pres S A (the typeside's equations and A's equations) with
   the external values ms declared (pi_inst.v's pi_dec_collage: an
   equation o = o for each). Both "u is a value of sort ty" and "u and
   w are one value" are read in this theory, with this ms, and nothing
   is added per term. *)
Definition ims_talg_theory {V Ty En Sym Fk Att Sk Obj : Type}
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty))
    : Spec.base_decide_free.kb_theory V Ty Empty_set Sym Empty_set Empty_set
        Empty_set (talg_gen Sk Att) Obj :=
  Spec.base_saturate_correct.col_theory
    (Spec.pi_inst.pi_dec_collage (ims_talg_pres S A) ms).

(* The sort of a closed term u of A: its sort, in the empty context, in
   ims_talg_theory S A ms. *)
Definition ims_talg_sort {V Ty En Sym Fk Att Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty))
    (u : talg_term V Ty Sym Sk Att Obj) : option (Ty + Empty_set) :=
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec
    (ims_talg_theory S A ms) [] u.

(* Two closed terms u, w of A are equal in A: provably equal, in the
   empty context, in ims_talg_theory S A ms (from the typeside's
   equations, A's equations and the equations o = o of the values ms). *)
Definition ims_talg_provable {V Ty En Sym Fk Att Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty))
    (u w : talg_term V Ty Sym Sk Att Obj) : Prop :=
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
    Obj_eq_dec Spec.base_talg.empty_set_eq_dec
    (ims_talg_theory S A ms) [] u w.

(* ------------------------------------------------------------------ *)
(* Declared literals.                                                  *)
(* ------------------------------------------------------------------ *)

(* The external values of I's collage equations (typeside, schema and
   instance equations; left side then right side, in order), with their
   types: exactly those the theory of I's collage gives a sort to
   (base_collage.v's kb_obj_entries reads the same list). *)
Definition ims_col_values {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) : list (Obj * Ty) :=
  flat_map (fun e => term_objs (ceq_lhs e) ++ term_objs (ceq_rhs e))
    (col_eqs (inst_collage I)).

(* The model's list ms of declared values is enough for the instance's
   theory with js declared: every value js declares and every external
   value of I's collage equations (every value that has a sort in
   ims_theory I js) is in ms. ms may hold more: a declared value is one
   more element of its type's carrier. *)
Definition ims_declares_enough {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js ms : list (Obj * Ty)) : Prop :=
  incl (js ++ ims_col_values I) ms.

(* ------------------------------------------------------------------ *)
(* The model: values, carriers, equality, evaluation.                  *)
(* ------------------------------------------------------------------ *)

(* A value of the model: a row (inl x) at an entity sort, a closed term
   of the type algebra (inr u) at a type sort. *)
Definition ims_value (V Ty Sym Sk Att Obj : Type) : Type :=
  (nat + talg_term V Ty Sym Sk Att Obj)%type.

(* Two values v, v' are one value of the model at sort s:
     entity en  both are the row x, and x is a row of en in T;
     type ty    both are closed terms of A of sort ty and provably
                equal in A, both read in ims_talg_theory S A ms.
   Any other pairing is not a value of s. ims_same s v v is "v is a
   value of sort s". At a type the relation is read in one theory, so it
   is symmetric and transitive (provable's pv_symm, pv_trans). *)
Definition ims_same {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty))
    (s : Ty + En) (v v' : ims_value V Ty Sym Sk Att Obj) : Prop :=
  match s, v, v' with
  | inr en, inl x, inl y => In x (sat_en En_eq_dec T en) /\ x = y
  | inl ty, inr u, inr w =>
      ims_talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
        Obj_eq_dec S A ms u = Some (inl ty)
      /\ ims_talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
           Obj_eq_dec S A ms w = Some (inl ty)
      /\ ims_talg_provable V_eq_dec Ty_eq_dec Sym_eq_dec Att_eq_dec
           Sk_eq_dec Obj_eq_dec S A ms u w
  | _, _, _ => False
  end.

(* The value of a term t of the instance under the valuation rho, read
   in the tables T and the type algebra A:
     t_var x      rho x
     t_gen g      the row of g (sat_gen)
     t_fk k u     the row k sends u's row to (sat_fk)
     t_att a u    the generator of A for u's row and a (talg_att_value)
     t_sk s       the generator of A for s (talg_sk_value)
     t_obj o ty   the external value itself
     t_sym f us   the term f applied to the values of us, left to right.
   None when a step has no value: a row or generator the tables or A do
   not hold, a row where a term of A is needed or the other way
   round. *)
Fixpoint ims_eval {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (rho : V -> ims_value V Ty Sym Sk Att Obj)
    (t : term V Ty Sym Fk Att Gen Sk Obj) {struct t}
    : option (ims_value V Ty Sym Sk Att Obj) :=
  match t with
  | t_var x => Some (rho x)
  | t_gen g =>
      match sat_gen Fk_eq_dec Gen_eq_dec T g with
      | Some x => Some (inl x)
      | None => None
      end
  | t_fk k u =>
      match ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A rho u with
      | Some (inl x) =>
          match sat_fk Fk_eq_dec T k x with
          | Some y => Some (inl y)
          | None => None
          end
      | _ => None
      end
  | t_att a u =>
      match ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A rho u with
      | Some (inl x) =>
          match talg_att_value Att_eq_dec Sk_eq_dec A x a with
          | Some w => Some (inr w)
          | None => None
          end
      | _ => None
      end
  | t_sk s =>
      match talg_sk_value Att_eq_dec Sk_eq_dec A s with
      | Some w => Some (inr w)
      | None => None
      end
  | t_obj o ty => Some (inr (t_obj o ty))
  | t_sym f args =>
      let fix go (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
          : option (list (talg_term V Ty Sym Sk Att Obj)) :=
        match ts with
        | [] => Some []
        | u :: us =>
            match ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A rho u
            with
            | Some (inr w) =>
                match go us with
                | Some ws => Some (w :: ws)
                | None => None
                end
            | _ => None
            end
        end in
      match go args with
      | Some ws => Some (inr (t_sym f ws))
      | None => None
      end
  end.

(* The theory the instance's judgments are read in: the theory of I's
   collage with the external values js declared (pi_inst.v's
   pi_dec_collage; js = [] is I's collage itself). *)
Definition ims_theory {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj) (js : list (Obj * Ty))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage I js).

(* l under rho and r under rho' both have a value, and the two values
   are one value of the model at sort s (ims_same, the model's type side
   declaring ms). *)
Definition ims_holds {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (ms : list (Obj * Ty)) (s : Ty + En)
    (rho rho' : V -> ims_value V Ty Sym Sk Att Obj)
    (l r : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  exists v v' : ims_value V Ty Sym Sk Att Obj,
    ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A rho l = Some v /\
    ims_eval Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec T A rho' r = Some v' /\
    ims_same V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec (inst_sch I) T A ms s v v'.

(* rho and rho' are valuations of the context c that agree in the
   model: every variable c gives a sort s in the instance's theory
   ims_theory I js (its first entry, as sort_of reads it) gets one value
   of s from both, in the model whose type side declares ms. *)
Definition ims_vals_same {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (A : talg V Ty Sym Sk Att Obj)
    (js ms : list (Obj * Ty)) (c : dp_ctx V Ty En)
    (rho rho' : V -> ims_value V Ty Sym Sk Att Obj) : Prop :=
  forall (x : V) (s : Ty + En),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (ims_theory I js) c (t_var x) = Some s ->
    ims_same V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Att_eq_dec Sk_eq_dec
      Obj_eq_dec (inst_sch I) T A ms s (rho x) (rho' x).

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_inst_model_sound.v). Statements only. *)
(* ------------------------------------------------------------------ *)

(* The tables and the type algebra (its type side declaring ms) are a
   model of the instance's theory (with js declared):
     (1) a structure: every term t of sort s in a declared context c
         has a value of sort s under every valuation of c, and two
         valuations that agree in the model give one value;
     (2) a model: for every equation c |- l = r of the theory whose two
         sides have one sort s in its declared context, l and r have
         one value under every valuation of c (read under two
         valuations that agree in the model). *)
Definition inst_model_is_model : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (js ms : list (Obj * Ty)),
    Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch I) ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    sat_en_collage (inst_sch I) (inst_collage I) = run_ok Z ->
    d fuel Z = built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok T ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) (inst_collage I) T
      = ta_ok A ->
    ims_declares_enough I js ms ->
    let th := ims_theory I js in
    (* (1) every sorted term has a value of its sort, respecting
       equality of valuations *)
    (forall (c : dp_ctx V Ty En) (t : term V Ty Sym Fk Att Gen Sk Obj)
            (s : Ty + En) (rho rho' : V -> ims_value V Ty Sym Sk Att Obj),
        Spec.base_decide_sound.ctx_declared th c ->
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          th c t = Some s ->
        ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I T A js ms c rho rho' ->
        ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I T A ms s rho rho' t t) /\
    (* (2) every equation of the theory holds *)
    (forall (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj)
            (s : Ty + En) (rho rho' : V -> ims_value V Ty Sym Sk Att Obj),
        In (c, l, r) (Spec.base_decide_free.kb_eqs th) ->
        Spec.base_decide_sound.ctx_declared th c ->
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          th c l = Some s ->
        Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          th c r = Some s ->
        ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I T A js ms c rho rho' ->
        ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
          Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
          I T A ms s rho rho' l r).

(* Soundness: every equation provable in the instance's theory (with js
   declared), c |- l = r with l of sort s, holds in the model (its type
   side declaring ms): l and r
   have one value of sort s under every valuation of c (read under two
   valuations that agree in the model). *)
Definition inst_model_sound : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (A : talg V Ty Sym Sk Att Obj)
         (js ms : list (Obj * Ty))
         (c : dp_ctx V Ty En) (l r : term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En) (rho rho' : V -> ims_value V Ty Sym Sk Att Obj),
    Spec.base_schema_check.sch_wf java_tys obj_test (inst_sch I) ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    sat_en_collage (inst_sch I) (inst_collage I) = run_ok Z ->
    d fuel Z = built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I = run_ok T ->
    talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) (inst_collage I) T
      = ta_ok A ->
    ims_declares_enough I js ms ->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (ims_theory I js) c l r ->
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (ims_theory I js) c l = Some s ->
    ims_vals_same V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      I T A js ms c rho rho' ->
    ims_holds V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
      Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      I T A ms s rho rho' l r.
