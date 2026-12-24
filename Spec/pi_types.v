(* Piece pi-types: Pi keeps the data values unchanged.
   Paper, Remark `PiDeltapreservetypes` (7-migration.tex lines 177-183):
   for a schema mapping F: S -> T, (Pi_F I)_t iso I_t; the proof of
   Prop. `Pidef` checks (Ran_F I)(tau) iso I(tau) for every type tau.
   Lean: `pi_restrict_iso`, Pi F >>> restrictAlg T iso restrictAlg S.
   CQL: Pi is eval of a co-query; EvalAlgebra.talg0 returns
   I.algebra().talg(), the result's labelled nulls are that TAlg's sks,
   and an attribute value is I.algebra().intoY of a term of I.

   Here Pi_M(I) is pi_inst's answer (pi_inst.v). That answer holds no
   type algebra of its own: its attribute values (po_atts) and the
   values its free nulls range over (po_values) are terms of I. So the
   type side of Pi_M(I) is I's by construction, as in CQL; what is left
   to state is that no value of Pi_M(I) lies outside I's type algebra.
   With I's tables IT (saturation finished) and I's type algebra A
   (base-talg's talg_of on IT), each such value, read into A by
   base-talg's trans_x (CQL: intoY / transX), gives a term of A of the
   right type: base-term-type's sort check (CQL: Term.type), against
   I's typeside, the external types, no variables, no entity-side
   declarations and A's generators as the only labelled nulls, gives it
   the type of the attribute (or the type it was listed at). So the
   term has no variables, uses only the typeside's function symbols
   with the right arities and argument types, external values only of
   declared types that pass the class test, and labelled nulls only
   among A's generators: Pi_M(I) adds no labelled null and no value to
   I's type algebra.

   Two statements:
     pi_types          every attribute value of every row of Pi_M(I),
                       when I is over M's source schema, I's typeside
                       is well formed (base-typeside-check's ts_wf)
                       and the decider dY for the y(t) answers
                       rightly;
     pi_types_listed   every value listed for the free nulls to range
                       over (when values were listed).
   Not here: the definition of Pi (pi-inst); naturality in I (needs Pi
   on transforms, pi-trans); Delta's half of the remark (delta-types);
   which value of A each row gets (the law is about the type algebra,
   not about the rows).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_collage
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_saturate
  Spec.base_talg Spec.base_term_type Spec.pi_inst.
From CqlCoq Require Spec.base_sig Spec.base_typeside Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_typeside_check.

(* ------------------------------------------------------------------ *)
(* Definition.                                                         *)
(* ------------------------------------------------------------------ *)

(* The labelled nulls occurring in a term of a type algebra, left to
   right, with repeats. A type-algebra term has no generators of the
   instance (their type is Empty_set), so the generator case is empty. *)
Definition pi_types_nulls {V Ty Sym Sk Att Obj : Type}
    (t : Spec.base_talg.talg_term V Ty Sym Sk Att Obj)
    : list (Spec.base_talg.talg_gen Sk Att) :=
  Spec.base_term.term_fold
    (fun _ => [])
    (fun _ _ => [])
    (fun _ ls => List.concat ls)
    (fun _ l => l)
    (fun _ l => l)
    (fun e : Empty_set => match e with end)
    (fun s => [s])
    t.

(* The declarations a term of I's type algebra A is sort-checked
   against (base-term-type's term_decls): the signature of the typeside
   ts (types and function symbols), the external types java_tys (type
   |-> class), no entities, attributes, foreign keys or generators (a
   type-algebra term has none: their types are Empty_set), and A's
   generators, each with its type, as the labelled nulls. *)
Definition pi_types_decls {V Ty Sym Sk Att Obj Cls : Type}
    (ts : Spec.base_typeside.typeside V Ty Sym Obj)
    (java_tys : list (Ty * Cls))
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
    : Spec.base_term_type.term_decls Ty Empty_set Sym Empty_set Empty_set
        Empty_set (Spec.base_talg.talg_gen Sk Att) Cls :=
  Spec.base_term_type.Build_term_decls
    (Spec.base_typeside.ts_sig ts) java_tys [] [] [] []
    (Spec.base_talg.talg_sks A).

(* The sort of a term of A: base-term-type's term_type with both
   contexts empty (so a variable is refused), against pi_types_decls.
   type_ok (s_ty ty) says: the term is a term of A of type ty. *)
Definition pi_types_sort {V Ty Sym Sk Att Obj Cls : Type}
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (ts : Spec.base_typeside.typeside V Ty Sym Obj)
    (java_tys : list (Ty * Cls))
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj)
    (w : Spec.base_talg.talg_term V Ty Sym Sk Att Obj)
    : Spec.base_term_type.type_result V Ty Empty_set Sym Empty_set Empty_set
        Empty_set (Spec.base_talg.talg_gen Sk Att) Obj Cls :=
  Spec.base_term_type.term_type obj_test (pi_types_decls ts java_tys A) [] []
    V_eq_dec Ty_eq_dec Spec.base_talg.empty_set_eq_dec Sym_eq_dec
    Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
    Spec.base_talg.empty_set_eq_dec
    (Spec.base_talg.talg_gen_eq_dec Att_eq_dec Sk_eq_dec) w.

(* A decider over collages answers rightly (base-decide-sound's
   answers_right, in the form the base-saturate-correct and
   sigma-types-iff state it): for every step limit and every collage Z,
   once built, its question function says "equal" only for terms
   provably equal from the equations of Z's theory (col_theory Z), and
   "not equal" only for terms not provably equal. A refusal to build
   claims nothing. *)
Definition pi_types_decider_right {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
    (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    : Prop :=
  forall (fuel : nat)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj),
    d fuel Z = Spec.base_decide.built_ok q ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory Z) q.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_types.v). Statements only.              *)
(* Each quantifies over: the thirteen type names, the external types,  *)
(* their test and their listing, the twelve equality tests, I's        *)
(* decider dI, the decider dY for the y(t), the step limit, the size   *)
(* bound of the search for the nulls, the mapping M, the presentation  *)
(* IP of I, I's tables IT, I's type algebra A and Pi's answer o.       *)
(* ------------------------------------------------------------------ *)

(* The law, for attribute values. When
     - I is over M's source schema (inst_sch IP = map_src M),
     - I's typeside (sch_ts (inst_sch IP)) is well formed
       (base-typeside-check's ts_wf, with the same external types
       java_tys and class test obj_test that Pi is given: its types and
       symbols form a signature, and each of its equations is well
       formed),
     - the decider dY for the y(t) answers rightly
       (pi_types_decider_right, with y(t)'s generator type unit and its
       labelled-null type Empty_set),
     - saturating I with dI and the step limit fuel finished with IT,
     - I's type algebra built from IT is A (base-talg's talg_of on I's
       schema and collage),
     - Pi_M(I) finished with the answer o,
   then for every row key of o, every attribute value (att, v) of that
   row, and every type ty that T gives att at the row's entity
   (atts_from, the list pi-inst's attribute table walks), v read into
   I's type algebra (trans_x on IT) gives a term w which
     - is a term of A of type ty (pi_types_sort: no variables, only the
       typeside's symbols at their arities and argument types, external
       values only of declared types passing the class test, labelled
       nulls only among A's generators, at their types), and
     - has every labelled null among A's generators. *)
Definition pi_types : Prop :=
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
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (key : En2 * nat)
         (vals : list (Att2 * Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (att : Att2) (ty : Ty)
         (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP)) ->
    pi_types_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec En2_eq_dec dY ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch IP) (Spec.base_collage.inst_collage IP) IT
      = Spec.base_talg.ta_ok A ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    In (key, vals) (Spec.pi_inst.po_atts o) ->
    In (att, v) vals ->
    In (att, ty) (Spec.base_talg.atts_from En2_eq_dec Att2_eq_dec
                    (Spec.base_mapping.map_dst M) (fst key)) ->
    exists w,
      Spec.base_talg.trans_x Fk1_eq_dec Gen_eq_dec IT v
        = Spec.base_talg.ta_ok w
      /\ pi_types_sort obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
           Sk_eq_dec
           (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP))
           java_tys A w
         = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
      /\ (forall g, In g (pi_types_nulls w) ->
                    In g (map fst (Spec.base_talg.talg_sks A))).

(* The law, for the values the free nulls range over. Under the
   hypotheses of pi_types other than the first three (I over M's source
   schema, I's typeside well formed, dY answering rightly): the listed values are built from I's
   typeside, I's tables and the external types alone (dY decides only
   whether they are listed). When values were listed (po_values o = Some vs), every
   value u listed at a type ty, read into I's type algebra (trans_x on
   IT), gives a term w of A of type ty (pi_types_sort), and every
   labelled null of w is a generator of A. *)
Definition pi_types_listed : Prop :=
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
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att1 Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (vs : list (Ty * list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj)))
         (ty : Ty)
         (us : list (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj))
         (u : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch IP) (Spec.base_collage.inst_collage IP) IT
      = Spec.base_talg.ta_ok A ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    Spec.pi_inst.po_values o = Some vs ->
    In (ty, us) vs ->
    In u us ->
    exists w,
      Spec.base_talg.trans_x Fk1_eq_dec Gen_eq_dec IT u
        = Spec.base_talg.ta_ok w
      /\ pi_types_sort obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec
           Sk_eq_dec
           (Spec.base_schema.sch_ts (Spec.base_instance.inst_sch IP))
           java_tys A w
         = Spec.base_term_type.type_ok (Spec.base_term_type.s_ty ty)
      /\ (forall g, In g (pi_types_nulls w) ->
                    In g (map fst (Spec.base_talg.talg_sks A))).
