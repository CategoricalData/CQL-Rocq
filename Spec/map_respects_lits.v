(* Piece map-respects-lits: a schema mapping respects the equations of
   its source schema, with typeside literals declared.

   For each equation  forall (x: en). lhs = rhs  of the source schema:
   the entity en has an image en2, lhs and rhs translate along the
   mapping to l2 and r2, and  x: en2 |- l2 = r2  is provable in the
   theory of the target schema's collage, with the accepted external
   values (literals) of l2 and r2 declared.

   "Declared" follows CQL's schema decider: KBtoDP.eq first answers
   equal on two identical sides, and dealWithNew adds every literal of
   the question that the theory's symbol table lacks, as a constant of
   its own type (option prover_allow_fresh_constants, default true).
   Here each such literal o of type ty is added to the collage as the
   equation  o = o  with empty context (Spec.pi_inst.pi_declare), which
   gives it the symbol-table entry  o: [] -> ty  (Collage.toKB's
   toKbObj; Spec.base_collage.kb_obj_entries). "Accepted" is the test
   of the sort rule hs_obj (Spec.pi_universal.pu_obj_accepted):
   the type is a type of the collage, the first java_tys entry for it
   gives a class c, and obj_test c o = obj_ok.

   Here:
     - col_th_lits: the theory of any collage with the accepted
       literals of given terms declared;
     - col_eq_lits: two terms provably equal in a given context in that
       theory, with the literals of the two terms declared;
     - map_respects_lits: the mapping condition, map_respects_eqs of
       Spec.base_mapping_eqs with col_eq_lits over the target schema's
       collage;
     - two named propositions (no proofs here): plain provability in a
       collage's theory implies col_eq_lits, and the literal-free
       mapping condition implies map_respects_lits.
   Not here: the shape check of a mapping, translation, the deciders,
   js.reduce (CQL's evaluation of external functions), the switch
   dont_validate_unsafe.
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.base_sig Spec.base_term_type Spec.base_collage
  Spec.base_decide Spec.base_decide_free Spec.base_decide_sound
  Spec.base_mapping Spec.base_mapping_eqs Spec.pi_inst Spec.pi_universal.

(* ------------------------------------------------------------------ *)
(* Over any collage.                                                   *)
(* ------------------------------------------------------------------ *)

(* The theory a judgment about the terms ts is read in: the theory of
   the collage C (Collage.toKB) after C's equations are followed by
   o = o for every accepted external value o of ts (each with its type,
   left to right, as Spec.base_collage.term_objs lists them). A value is
   accepted at the types of C (sig_sorts of C's signature, which for a
   schema collage are the typeside's types). *)
Definition col_th_lits {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_collage.col_to_kb
    (Spec.pi_inst.pi_declare C
       (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec
          (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig C)) ts)).

(* c |- u ~= v (paper Def. 4.16, Spec.base_decide_sound.provable) in
   the theory of C with the accepted external values of u and v
   declared. *)
Definition col_eq_lits {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (u v : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (col_th_lits java_tys obj_test Ty_eq_dec C [u; v]) c u v.

(* ------------------------------------------------------------------ *)
(* The mapping condition.                                              *)
(* ------------------------------------------------------------------ *)

(* M respects the equations of its source schema, with literals
   declared: every equation  forall (x: en). l = r  of map_src M has an
   entity image en2, l and r translate along M to l2 and r2, and
   col_eq_lits holds for l2, r2 in the context [(x, inr en2)] over the
   collage of map_dst M (typeside and schema equations; no generators,
   no labelled nulls). CQL: Mapping.validate's loop over src.eqs, with
   dst.dp.eq on singletonMap(var, inRight(ens.get(en))), lhs, rhs. *)
Definition map_respects_lits
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
    (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    : Prop :=
  Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec
    (col_eq_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       Fk2_eq_dec Att2_eq_dec
       Spec.base_mapping_eqs.empty_set_eq_dec
       Spec.base_mapping_eqs.empty_set_eq_dec
       Obj_eq_dec En2_eq_dec
       (Spec.base_collage.sch_collage (Gen := Empty_set) (Sk := Empty_set)
          (Spec.base_mapping.map_dst M)))
    M.

(* ------------------------------------------------------------------ *)
(* Bridges (named propositions; proofs in Proofs).                 *)
(* ------------------------------------------------------------------ *)

(* Over any collage: what is provable in the collage's own theory is
   provable with literals declared. *)
Definition col_eq_lits_of_plain : Prop :=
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
         (u v : term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_collage.col_to_kb C) c u v ->
    col_eq_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      C c u v.

(* The literal-free mapping condition (map_respects_eqs with provable
   over the theory of the target schema's collage, as the existing
   mapping hypotheses state it) implies map_respects_lits. *)
Definition map_respects_lits_of_plain : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Obj),
    Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec
      (fun c l2 r2 =>
         Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Spec.base_mapping_eqs.empty_set_eq_dec
           Obj_eq_dec En2_eq_dec
           (Spec.base_collage.col_to_kb
              (Spec.base_collage.sch_collage (Spec.base_mapping.map_dst M)))
           c l2 r2)
      M ->
    map_respects_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M.
