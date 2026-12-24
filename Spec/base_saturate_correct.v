(* Piece base-saturate-correct: saturation is correct.
   When saturation of an instance presentation finishes (base_saturate's
   saturate_inst returns tables), and the decider it built from the
   entity-side collage answers rightly, the tables are the entity side of
   the instance the presentation presents:
     - every row's representative is an entity-sorted term of the row's
       entity, and row ids are not repeated;
     - every entity-sorted term in the instance's context (generators,
       and foreign keys applied to them) is, under the presentation's
       equations, equal to the representative of the row the tables
       evaluate it to;
     - two different rows are never equal under those equations;
     - each foreign key sends a row to the row of fk(representative),
       and each generator's row is the row of that generator.
   "Equal under the presentation's equations" is the paper's relation
   ~=_{E u E'} (Def. 4.16, Def. 4.32, Def. 6.13), here base_decide_sound's
   `provable` on the theory of the instance's whole collage (typeside,
   schema and instance equations, base_collage's inst_collage and
   col_to_kb), in the empty context: the generators are constants.
   The decider saturation uses was built from fewer equations (CQL's
   `zzz`, base_saturate's sat_en_collage); that entity-sorted equality is
   the same under both sets is stated here too, as its own proposition.
   Not here: the computation (base_saturate.v), the soundness of any
   decider (base_decide_sound.v, used as a hypothesis), the type side and
   attribute values (base_talg.v), runs that do not finish, and CQL's
   second InitialAlgebra constructor.
   Sources: paper 6-instances.tex
   Def. 6.13 and Remark 6.15, 4-presentations.tex Defs. 4.16, 4.26, 4.32,
   10-impl.tex "Saturation and Query Evaluation"; Lean AlgPresentation,
   quotAlg_sort_equiv, SchemaPres.instSem; CQL InitialAlgebra.java,
   Algebra.nf, Instance.eqs.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_decide_free Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_decide_sound.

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

Section SaturateCorrect.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation ipres := (inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* The presented instance, at entity sorts.                          *)
  (* ---------------------------------------------------------------- *)

  (* The theory of a collage: its sorts, symbol table and equations
     (CQL Collage.toKB). *)
  Definition col_theory (C : col) : kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
    col_to_kb C.

  (* t ~=_{E u E'} u for the presentation I (paper Def. 4.32, Def. 6.13;
     Lean quotAlg_sort_equiv): provable from all of the instance's
     collage equations (typeside, schema, instance), in the empty
     context. The generators are constants of the collage, so a term
     "in context Gamma" is a ground term here, and the instance's
     equations are used without substituting into them. *)
  Definition pres_provable (I : ipres) (t u : tm) : Prop :=
    provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
             Sk_eq_dec Obj_eq_dec En_eq_dec
             (col_theory (inst_collage I)) [] t u.

  (* t is a term of entity en in the instance's context: its sort,
     against the instance collage's symbol table and in the empty
     context, is the entity en. *)
  Definition pres_en_term (I : ipres) (en : En) (t : tm) : Prop :=
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
            Sk_eq_dec Obj_eq_dec En_eq_dec
            (col_theory (inst_collage I)) [] t = Some (inr en).

  (* ---------------------------------------------------------------- *)
  (* Reading a term in the tables.  CQL: Algebra.nf.                   *)
  (* ---------------------------------------------------------------- *)

  (* The row a term of the entity side lands in, read from the tables:
     a generator's row (CQL gen), a foreign key's row of its argument's
     row (CQL fk). None for any other term (CQL throws "Anomaly"), and
     when the tables have no entry. *)
  Fixpoint sat_nf (T : tables) (t : tm) : option nat :=
    match t with
    | t_gen g => sat_gen Fk_eq_dec Gen_eq_dec T g
    | t_fk k u =>
        match sat_nf T u with
        | Some x => sat_fk Fk_eq_dec T k x
        | None => None
        end
    | _ => None
    end.

  (* ---------------------------------------------------------------- *)
  (* What it means that tables are the entity side of the presented    *)
  (* instance.                                                         *)
  (* ---------------------------------------------------------------- *)

  Definition sat_presents (I : ipres) (T : tables) : Prop :=
    (* row ids are not repeated *)
    NoDup (map fst (sat_rows T)) /\
    (* each representative is a term of its row's entity *)
    (forall (x : nat) (en : En) (r : tm),
        In (x, (en, r)) (sat_rows T) -> pres_en_term I en r) /\
    (* every term of an entity is equal to the representative of the
       row the tables evaluate it to, a row of that entity *)
    (forall (en : En) (t : tm),
        pres_en_term I en t ->
        exists (x : nat) (r : tm),
          sat_nf T t = Some x /\ In (x, (en, r)) (sat_rows T) /\
          pres_provable I t r) /\
    (* two rows whose representatives are equal are one row *)
    (forall (x y : nat) (en en' : En) (r r' : tm),
        In (x, (en, r)) (sat_rows T) -> In (y, (en', r')) (sat_rows T) ->
        pres_provable I r r' -> x = y) /\
    (* foreign keys act as the tables say *)
    (forall (x : nat) (en e2 : En) (r : tm) (k : Fk),
        In (x, (en, r)) (sat_rows T) ->
        pres_en_term I e2 (t_fk k r) ->
        exists (y : nat) (r' : tm),
          sat_fk Fk_eq_dec T k x = Some y /\ In (y, (e2, r')) (sat_rows T) /\
          pres_provable I (t_fk k r) r') /\
    (* generators are where the tables say *)
    (forall (g : Gen) (en : En),
        pres_en_term I en (t_gen g) ->
        exists (x : nat) (r : tm),
          sat_gen Fk_eq_dec Gen_eq_dec T g = Some x /\
          In (x, (en, r)) (sat_rows T) /\
          pres_provable I (t_gen g) r).

End SaturateCorrect.

Arguments col_theory {V Ty En Sym Fk Att Gen Sk Obj} C.
Arguments pres_provable {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec I t u.
Arguments pres_en_term {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec I en t.
Arguments sat_nf {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec Gen_eq_dec T t.
Arguments sat_presents {V Ty En Sym Fk Att Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec En_eq_dec I T.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/base_saturate_correct.v). Statements only. *)
(* ------------------------------------------------------------------ *)

(* The entity-side collage loses nothing at entity sorts: for a term of
   an entity, being provably equal to another term in the empty context
   is the same under the equations the entity-side decider is built
   from (CQL's `zzz`) as under all the equations of the instance's
   collage. *)
Definition sat_en_conservative : Prop :=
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
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (en : En) (t u : term V Ty Sym Fk Att Gen Sk Obj),
    sat_en_collage (inst_sch I) (inst_collage I)
      = Spec.base_saturate.run_ok Z ->
    pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec En_eq_dec I en t ->
    (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
              Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory Z) [] t u
     <-> pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec I t u).

(* Saturation is correct: when it finishes, and the decider built from
   the entity-side collage answers rightly for that collage's theory,
   the tables are the entity side of the presented instance. *)
Definition saturate_correct : Prop :=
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
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (Z : collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj),
    sat_en_collage (inst_sch I) (inst_collage I)
      = Spec.base_saturate.run_ok Z ->
    d fuel Z = built_ok q ->
    answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (col_theory Z) q ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel I
      = Spec.base_saturate.run_ok T ->
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec En_eq_dec I T.
