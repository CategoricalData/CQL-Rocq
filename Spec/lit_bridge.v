(* Piece lit-bridge: a literal carries its sort.

   Three readings of "an external value (literal) is declared" are in
   use in the pieces:
     - Spec.sigma_pointwise.with_lits th L: the entries o: [] -> ty
       appended to the symbol table of th, no equation added; read
       through lit_sort / lit_provable, which ask for SOME finite list
       L of accepted values;
     - Spec.pi_inst.pi_declare C L: the equations [] |- o = o appended
       to the collage C (so Collage.toKB lists o: [] -> ty at the
       front of the symbol table); read through Spec.pi_universal's
       pu_th_with / pu_eq_with / pu_sort_with, which declare a given js
       and the accepted values of the judged terms;
     - Spec.map_respects_lits.col_th_lits / col_eq_lits: pi_declare
       with exactly the accepted values of the judged terms.
   This file states how they relate, and that lit_provable is an
   equivalence on well-sorted terms and a congruence:
     B1  the theory of pi_declare C L and with_lits (col_to_kb C) L give
         every term the same sort and prove the same equations, in any
         context (also through pi_dec_collage);
     B2  for an instance P: lit_provable / lit_sort over P's collage,
         with lit_ok of P's schema, against pu_eq_with / pu_sort_with;
         and lit_ok is the test pu_obj_accepted;
     B2' over any collage C: col_eq_lits against lit_provable;
     B3  lit_provable is reflexive on terms with a sort, symmetric,
         transitive, keeps both sides well sorted, and is closed under
         typeside symbols, attributes and foreign keys.
   Directions that are false (for instance lit_provable with no
   declared list to pu_eq_with with a fixed list) are not stated.

   Named propositions only, no proofs (they go in
   Proofs/lit_bridge.v).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_decide_free Spec.base_decide_sound
  Spec.base_typeside Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate_correct Spec.base_schema_check
  Spec.sigma_pointwise Spec.pi_inst Spec.pi_universal
  Spec.map_respects_lits.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The accepted-value test as a predicate.                             *)
(* ------------------------------------------------------------------ *)

(* (o, ty) passes Spec.pi_universal.pu_obj_accepted at the declared
   types `sorts`: ty is in sorts, the first java_tys entry for ty gives
   a class c, and obj_test c o = obj_ok. The boolean test read as a
   predicate, the form lit_provable's argument lok takes. *)
Definition lb_accepted {Ty Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (sorts : list Ty) (p : Obj * Ty) : Prop :=
  Spec.pi_universal.pu_obj_accepted java_tys obj_test Ty_eq_dec sorts p
  = true.

(* ------------------------------------------------------------------ *)
(* B1: pi_declare and with_lits.                                       *)
(* ------------------------------------------------------------------ *)

(* Declaring L by equations o = o (pi_declare) or by symbol-table
   entries (with_lits) gives every term, in every context, the same
   sort or none. *)
Definition lit_bridge_declare_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (L : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L))
      c t
    = Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L)
        c t.

(* The two readings prove the same equations, in every context: the
   added equations o = o are already instances of reflexivity once o
   has its sort. *)
Definition lit_bridge_declare_provable : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (L : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare C L))
      c t u
    <->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits (Spec.base_collage.col_to_kb C) L)
      c t u.

(* The same through pi_dec_collage (which is the instance's collage
   itself when js = []): sorts agree. *)
Definition lit_bridge_dec_collage_sort : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage IP js))
      c t
    = Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        (Spec.sigma_pointwise.with_lits
           (Spec.base_saturate_correct.col_theory
              (Spec.base_collage.inst_collage IP)) js)
        c t.

(* Through pi_dec_collage: the same equations are provable. *)
Definition lit_bridge_dec_collage_provable : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.pi_inst.pi_dec_collage IP js))
      c t u
    <->
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.sigma_pointwise.with_lits
         (Spec.base_saturate_correct.col_theory
            (Spec.base_collage.inst_collage IP)) js)
      c t u.

(* ------------------------------------------------------------------ *)
(* B2: an instance's judgments.                                        *)
(* ------------------------------------------------------------------ *)

(* sigma_pointwise's accepted-value predicate lit_ok (the sort rule
   hs_obj against the schema's declarations) is pu_obj_accepted at the
   typeside's types. *)
Definition lit_bridge_lit_ok_iff : Prop :=
  forall (V Ty En Sym Fk Att Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (S : Spec.base_schema.schema V Ty En Sym Fk Att Obj)
         (p : Obj * Ty),
    Spec.sigma_pointwise.lit_ok java_tys obj_test S p
    <->
    lb_accepted java_tys obj_test Ty_eq_dec
      (Spec.base_sig.sig_sorts
         (Spec.base_typeside.ts_sig (Spec.base_schema.sch_ts S))) p.

(* u = v is provable in P (empty context) with some finite list of
   accepted values declared (lit_provable over P's collage, values
   accepted by lit_ok of P's schema) exactly when pu_eq_with holds for
   some list js of accepted values. *)
Definition lit_bridge_pu_eq : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory
         (Spec.base_collage.inst_collage P))
      (Spec.sigma_pointwise.lit_ok java_tys obj_test
         (Spec.base_instance.inst_sch P))
      [] u v
    <->
    exists js : list (Obj * Ty),
      Forall (Spec.sigma_pointwise.lit_ok java_tys obj_test
                (Spec.base_instance.inst_sch P)) js /\
      Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
        Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En_eq_dec P js u v.

(* For any list js of accepted values: u has sort s in P (empty
   context) with some finite list of accepted values declared exactly
   when pu_sort_with with js gives u the sort s. (A sort depends only on
   the values that occur in u, and pu_sort_with declares all accepted
   ones.) *)
Definition lit_bridge_pu_sort : Prop :=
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
         (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty))
         (u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    Forall (Spec.sigma_pointwise.lit_ok java_tys obj_test
              (Spec.base_instance.inst_sch P)) js ->
    (Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
       (Spec.base_saturate_correct.col_theory
          (Spec.base_collage.inst_collage P))
       (Spec.sigma_pointwise.lit_ok java_tys obj_test
          (Spec.base_instance.inst_sch P))
       [] u s
     <->
     Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       En_eq_dec P js u = Some s).

(* ------------------------------------------------------------------ *)
(* B2': col_eq_lits over any collage.                                  *)
(* ------------------------------------------------------------------ *)

(* col_eq_lits C c u v gives lit_provable over C's theory, values
   accepted at C's types. *)
Definition lit_bridge_col_eq : Prop :=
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
         (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.map_respects_lits.col_eq_lits java_tys obj_test V_eq_dec
      Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec En_eq_dec C c u v ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb C)
      (lb_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig C)))
      c u v.

(* lit_provable over C's theory (values accepted at C's types) holds
   exactly when col_eq_lits holds over C with some finite list L of
   accepted values declared first. *)
Definition lit_bridge_col_eq_iff : Prop :=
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
         (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (u v : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb C)
      (lb_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig C)))
      c u v
    <->
    exists L : list (Obj * Ty),
      Forall (lb_accepted java_tys obj_test Ty_eq_dec
                (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig C))) L /\
      Spec.map_respects_lits.col_eq_lits java_tys obj_test V_eq_dec
        Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
        Obj_eq_dec En_eq_dec (Spec.pi_inst.pi_declare C L) c u v.

(* ------------------------------------------------------------------ *)
(* B3: lit_provable is an equivalence on sorted terms, a congruence.   *)
(* For any theory th and any predicate lok on values.                  *)
(* ------------------------------------------------------------------ *)

(* Reflexivity on a term that has a sort (with some list of values lok
   accepts declared), in a context over th. *)
Definition lit_provable_refl : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    Spec.base_decide_sound.ctx_declared th c ->
    Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c t s ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c t t.

(* Symmetry. *)
Definition lit_provable_sym : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c t u ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c u t.

(* Transitivity: the two lists of declared values may differ. *)
Definition lit_provable_trans : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t u w : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c t u ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c u w ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c t w.

(* Both sides of a lit_provable equation are well sorted: the context
   is over th, and the two terms have one sort. *)
Definition lit_provable_well_sorted : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (t u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c t u ->
    Spec.base_decide_sound.ctx_declared th c /\
    exists s : Ty + En,
      Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th lok c t s /\
      Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
        Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
        th lok c u s.

(* Congruence for a typeside symbol f of any arity: argument lists
   provably equal position by position give f(ts) = f(us), when the
   context is over th and f(ts) has a sort. (f(us) then has the same
   sort: its arguments have the sorts of those of ts.) *)
Definition lit_provable_cong_sym : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (f : Sym)
         (ts us : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj))
         (s : Ty + En),
    Spec.base_decide_sound.ctx_declared th c ->
    Forall2 (Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec
               Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec
               Obj_eq_dec En_eq_dec th lok c) ts us ->
    Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c (@Spec.base_term.t_sym V Ty Sym Fk Att Gen Sk Obj f ts) s ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c
      (@Spec.base_term.t_sym V Ty Sym Fk Att Gen Sk Obj f ts)
      (@Spec.base_term.t_sym V Ty Sym Fk Att Gen Sk Obj f us).

(* Congruence for an attribute a, when a(u) has a sort. *)
Definition lit_provable_cong_att : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (a : Att)
         (u u' : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c u u' ->
    Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c (@Spec.base_term.t_att V Ty Sym Fk Att Gen Sk Obj a u) s ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c
      (@Spec.base_term.t_att V Ty Sym Fk Att Gen Sk Obj a u)
      (@Spec.base_term.t_att V Ty Sym Fk Att Gen Sk Obj a u').

(* Congruence for a foreign key k, when k(u) has a sort. *)
Definition lit_provable_cong_fk : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (th : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj)
         (lok : Obj * Ty -> Prop)
         (c : Spec.base_decide.dp_ctx V Ty En)
         (k : Fk)
         (u u' : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Ty + En),
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c u u' ->
    Spec.sigma_pointwise.lit_sort V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c (@Spec.base_term.t_fk V Ty Sym Fk Att Gen Sk Obj k u) s ->
    Spec.sigma_pointwise.lit_provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      th lok c
      (@Spec.base_term.t_fk V Ty Sym Fk Att Gen Sk Obj k u)
      (@Spec.base_term.t_fk V Ty Sym Fk Att Gen Sk Obj k u').
