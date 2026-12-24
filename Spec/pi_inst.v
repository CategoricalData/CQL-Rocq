(* Piece pi-inst: Pi on instances.
   Given a mapping M from a schema S to a schema T and an instance I on
   S (a presentation), compute Pi_M(I) on T by the paper's formula:
   the rows of Pi_M(I) at an entity t of T are the transforms
       Delta_M(y(t)) -> I,
   y(t) the representable instance of t (pi_repr.v), Delta_M(y(t)) its
   Delta (delta_inst.v), a transform as in base_transform.v, valid when
   it respects the equations of its source (base_transform_check.v).
   A foreign key fk: t -> t' of T acts by precomposition with
   Delta_M(y(fk)): Delta_M(y(t')) -> Delta_M(y(t)), where y(fk) sends
   the generator of y(t') to fk applied to the generator of y(t).
   An attribute att: t -> ty of T, at a row alpha, is alpha's image of
   the labelled null "generator.att" of Delta_M(y(t)).
   How the set of transforms is found (no source says how, nor when it
   is finite):
     - I is saturated first (base_saturate.v); its rows are finite once
       saturation finishes, and saturation stops with "out of steps"
       when its step limit runs out;
     - a transform is determined, up to provable equality in I, by the
       row of I each generator of Delta_M(y(t)) goes to and by the
       images of the labelled nulls; every assignment of rows to
       generators is tried (finitely many);
     - the image of each labelled null of Delta_M(y(t)) is found, null by
       null, by a search over terms with no nulls (up to the bound size,
       which stands for CQL's toCoQuery_max_term_size), asking y(t)'s
       decider whether the null equals the term (pi_plan, pi_fix_search,
       pi_apply_all); the image is then the image of that term. A null
       the search does not fix is made free. A free null ranges over the values of its type in I, listed
       as CQL's Instance.makeModel lists them: the values of each
       external type (when its class can be listed, and each listed
       value passes the class test; otherwise a refusal), then I's
       labelled nulls and attribute values, then, round after round,
       every typeside function applied to values already listed, a
       value kept only when I's decider says it is not equal to one
       already listed. The external values are declared to I's decider
       (an equation  o = o  each, added to I's collage), so that it can
       answer about values I never mentions. The rounds are bounded by
       the step limit and stop with "out of steps" when it runs out.
       The values are listed only when some null is free;
     - each candidate (an assignment of rows to the generators and a
       choice of listed values for the free nulls) is checked with I's
       decider; "not provable" drops it, any other complaint (the
       decider did not decide, a type error) stops the whole answer.
   Every lookup that can fail gives an error value. The saturations,
   the deciders and the listing of values carry the one step limit;
   everything else goes down finite lists.
   Not here: refusing I on the wrong schema (pi-check); the stop
   conditions of CQL's co-query route (pi-stops); Pi on transforms
   (pi-trans); the type algebra of Pi_M(I) (pi-types); that the answer
   is right adjoint to Delta (pi-universal); the co-query route
   (pi-coquery); unit and counit (pi-unit-counit); a presentation of
   Pi_M(I) (no source gives one).*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_term_type Spec.pi_repr Spec.delta_inst.
From CqlCoq Require Spec.base_sig Spec.base_typeside.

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
(* The generator of y(t).                                              *)
(* ------------------------------------------------------------------ *)

(* y(t) has one generator; its name is tt. It has no labelled nulls of
   its own: their type is Empty_set. *)
Definition pi_unit_eq_dec (x y : unit) : {x = y} + {x <> y} :=
  match x as a, y as b return {a = b} + {a <> b} with
  | tt, tt => left eq_refl
  end.

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type names as in the Section below: S's entities, foreign keys and
   attributes En1 Fk1 Att1; T's En2 Fk2 Att2; I's generators and
   labelled nulls Gen Sk; Cls the external classes of the check.
   The generators of Delta_M(y(t)) are delta_row En1; its labelled nulls
   are talg_gen Empty_set Att2.

     pis_inst_sat w        saturating I stopped (out of steps included)
     pis_inst_no_repr x    row x of I has no representative
     pis_repr t w          y(t) has no tables (pi_repr.v's reason; out
                           of steps included)
     pis_talg t w          the type algebra of y(t) stopped
     pis_delta t w         Delta_M(y(t)) stopped (delta_inst.v's reason)
     pis_fix_undecided t g s why    the search for the image of the
                           null g of Delta_M(y(t)): its decider did not
                           decide whether g equals the term s
     pis_null_no_type t g  the free null g has no type in Delta_M(y(t))
     pis_null_unchosen t g the free null g was given no value
     pis_null_image t g m  the image of g could not be built (the image
                           m is missing)
     pis_cannot_list ty c  the external type ty, of class c, has no list
                           of its values (CQL: "Cannot enumerate")
     pis_bad_value ty c o v     the class c of the external type ty
                           lists o, which the class test does not
                           accept (v its verdict)
     pis_list_no_type ty   ty is not a type of I's typeside, where a
                           list of values was looked for
     pis_list_undecided u v why   listing values: the decider did not
                           decide whether u and v are equal
     pis_list_out_of_steps listing values: the step limit ran out
                           before a round added nothing new
     pis_fk_undecided t fk why    the decider did not decide whether a
                           null value of a precomposed row equals that
                           of a row of the target
     pis_check t err       the check of a candidate complained other
                           than "not provable" (the decider did not
                           decide, a type error, a missing image)
     pis_types_only t      the check skipped its second pass
     pis_no_gen_row t      the generator of y(t) has no row
     pis_no_y_repr t x     row x of y(t) has no representative
     pis_fk_no_entity t fk t'   fk leads to t', where no rows were
                                computed
     pis_fk_no_row t fk x  in y(t), the representative of row x of y(t')
                           with fk(generator) for its generator has no
                           row
     pis_fk_no_image t fk r     a row of t has no image for generator r
     pis_fk_no_null_image t fk g    a row of t has no image for the
                                null that the free null g of the
                                target is sent to
     pis_fk_no_match t fk j     the precomposition of row j of t is no
                                row of t'
     pis_att_no_value t att j   row j of t has no image for the null
                                generator.att *)
Inductive pi_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
  : Type :=
| pis_inst_sat (w : sat_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
| pis_inst_no_repr (x : nat)
| pis_repr (t : En2) (w : repr_stop V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
| pis_talg (t : En2) (w : talg_stop V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)
| pis_delta (t : En2)
    (w : delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set Obj)
| pis_fix_undecided (t : En2) (g : talg_gen Empty_set Att2)
    (s : term V Ty Sym Fk1 Att1 (delta_row En1) (talg_gen Empty_set Att2) Obj)
    (why : decide_reason)
| pis_null_no_type (t : En2) (g : talg_gen Empty_set Att2)
| pis_null_unchosen (t : En2) (g : talg_gen Empty_set Att2)
| pis_null_image (t : En2) (g : talg_gen Empty_set Att2)
    (m : tf_missing (delta_row En1) (talg_gen Empty_set Att2))
| pis_cannot_list (ty : Ty) (c : Cls)
| pis_bad_value (ty : Ty) (c : Cls) (o : Obj) (v : obj_verdict)
| pis_list_no_type (ty : Ty)
| pis_list_undecided (u v : term V Ty Sym Fk1 Att1 Gen Sk Obj)
    (why : decide_reason)
| pis_list_out_of_steps
| pis_fk_undecided (t : En2) (fk : Fk2) (why : decide_reason)
| pis_check (t : En2)
    (err : tfc_error V Ty En1 Sym Fk1 Att1 (delta_row En1)
                     (talg_gen Empty_set Att2) Gen Sk Obj Cls)
| pis_types_only (t : En2)
| pis_no_gen_row (t : En2)
| pis_no_y_repr (t : En2) (x : nat)
| pis_fk_no_entity (t : En2) (fk : Fk2) (t' : En2)
| pis_fk_no_row (t : En2) (fk : Fk2) (x : nat)
| pis_fk_no_image (t : En2) (fk : Fk2) (r : delta_row En1)
| pis_fk_no_null_image (t : En2) (fk : Fk2) (g : talg_gen Empty_set Att2)
| pis_fk_no_match (t : En2) (fk : Fk2) (j : nat)
| pis_att_no_value (t : En2) (att : Att2) (j : nat).

(* An answer, or why there is none. *)
Inductive pi_run (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A : Type)
  : Type :=
| pi_ok (a : A)
| pi_fail (why : pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls).

Arguments pis_inst_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} w.
Arguments pis_inst_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} x.
Arguments pis_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t w.
Arguments pis_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t w.
Arguments pis_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t w.
Arguments pis_fix_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t g s why.
Arguments pis_null_no_type {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t g.
Arguments pis_null_unchosen {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t g.
Arguments pis_null_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t g m.
Arguments pis_cannot_list {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} ty c.
Arguments pis_bad_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} ty c o v.
Arguments pis_list_no_type {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} ty.
Arguments pis_list_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} u v why.
Arguments pis_list_out_of_steps {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls}.
Arguments pis_fk_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t fk why.
Arguments pis_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t err.
Arguments pis_types_only {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t.
Arguments pis_no_gen_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t.
Arguments pis_no_y_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t x.
Arguments pis_fk_no_entity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t fk t'.
Arguments pis_fk_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t fk x.
Arguments pis_fk_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t fk r.
Arguments pis_fk_no_null_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t fk g.
Arguments pis_fk_no_match {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t fk j.
Arguments pis_att_no_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls} t att j.
Arguments pi_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A} a.
Arguments pi_fail {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* One row of Pi_M(I) at an entity t: a transform Delta_M(y(t)) -> I.
     pe_assign  generator of Delta_M(y(t)) |-> the row of I it goes to
                (in the order of Delta_M(y(t))'s generators)
     pe_nulls   free labelled null of Delta_M(y(t)) |-> the position
                (from 0) of its value in the list of values of its type
                (in the order the nulls were made free)
     pe_tf      the transform itself: source Delta_M(y(t)), target I,
                generator images the representatives of those rows,
                free-null images the chosen listed values, the other
                labelled-null images read off the equations *)
Record pi_elem (V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj : Type) : Type :=
  mk_pi_elem {
  pe_assign : list (delta_row En1 * nat);
  pe_nulls : list (talg_gen Empty_set Att2 * nat);
  pe_tf : transform V Ty En1 Sym Fk1 Att1 (delta_row En1)
                    (talg_gen Empty_set Att2) Gen Sk Obj
}.

Arguments mk_pi_elem {V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj} _ _ _.
Arguments pe_assign {V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj} _.
Arguments pe_nulls {V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj} _.
Arguments pe_tf {V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj} _.

(* Everything computed at one entity t of T.
     pp_en     t
     pp_ytab   the tables of y(t)
     pp_delta  Delta_M(y(t)) (its presentation is the source of every
               row's transform)
     pp_plan   labelled null of Delta_M(y(t)) |-> Some u, u the term
               (over Delta_M(y(t))) whose image is its image, or None,
               the null is free; in the order found
     pp_elems  the rows of Pi_M(I) at t; row (t, j) is the j-th, from 0 *)
Record pi_part (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
  mk_pi_part {
  pp_en : En2;
  pp_ytab : sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj;
  pp_delta : delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj;
  pp_plan : list (talg_gen Empty_set Att2
                  * option (term V Ty Sym Fk1 Att1 (delta_row En1)
                                 (talg_gen Empty_set Att2) Obj));
  pp_elems : list (pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
}.

Arguments mk_pi_part {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _.
Arguments pp_en {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments pp_ytab {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments pp_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments pp_plan {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments pp_elems {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

(* Pi_M(I) as tables.
     po_parts  one part per entity of T, in the order of T's entities
     po_fks    row (t, j) |-> (foreign key of T out of t |-> row), the
               foreign keys in the order fks_from gives them
     po_atts   row (t, j) |-> (attribute of T out of t |-> its value, a
               term of I), in the order atts_from gives them
     po_values None when no null was free (nothing was listed); Some l
               when values were listed: type of I's typeside |-> its
               listed values, terms of I
     po_declared  the external values declared to I's decider, each with
               its type ([] when nothing was listed) *)
Record pi_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type) : Type :=
  mk_pi_out {
  po_parts : list (pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj);
  po_fks : list ((En2 * nat) * list (Fk2 * (En2 * nat)));
  po_atts : list ((En2 * nat) * list (Att2 * term V Ty Sym Fk1 Att1 Gen Sk Obj));
  po_values : option (list (Ty * list (term V Ty Sym Fk1 Att1 Gen Sk Obj)));
  po_declared : list (Obj * Ty)
}.

Arguments mk_pi_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _.
Arguments po_parts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments po_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments po_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments po_values {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments po_declared {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* I's collage with external values declared.                          *)
(* ------------------------------------------------------------------ *)

(* A collage lists no external values of its own: a decider built from
   it knows an external value only through the equations it occurs in.
   pi_declare C js adds, for each external value o of type ty in js,
   the equation  o = o  with empty context, after C's equations. The
   equation holds in every model, so the equations between terms that
   C proves are unchanged; o becomes a term the decider can be asked
   about. *)
Definition pi_declare {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (C : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_collage.Build_collage (Spec.base_collage.col_sig C)
    (Spec.base_collage.col_ens C) (Spec.base_collage.col_atts C)
    (Spec.base_collage.col_fks C) (Spec.base_collage.col_gens C)
    (Spec.base_collage.col_sks C)
    (Spec.base_collage.col_eqs C
     ++ map (fun p : Obj * Ty =>
               Spec.base_collage.Build_col_eq []
                 (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p))) js).

(* The collage I's decider is built on, after saturation: I's collage
   when no external value was declared, else I's collage with them
   declared. *)
Definition pi_dec_collage {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty))
    : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj :=
  match js with
  | [] => Spec.base_collage.inst_collage IP
  | _ :: _ => pi_declare (Spec.base_collage.inst_collage IP) js
  end.

(* ------------------------------------------------------------------ *)
(* Pi.                                                                 *)
(* ------------------------------------------------------------------ *)

Section Pi.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (M's source and
     I's schema); En2, Fk2, Att2 those of T; Gen, Sk the generators and
     labelled nulls of I; Cls the external classes. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.

  (* The external types and the test of an external value, passed to
     the check of each candidate (base_transform_check.v). *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  (* The values of an external class, as CQL's TypeSide.enumerate gives
     them: Some l, l every value of the class (an enum's constants;
     true, false; the unit value; no value), or None, the class cannot
     be listed (CQL: "Cannot enumerate"). *)
  Variable cls_enum : Cls -> option (list Obj).

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A).
  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation presI := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation colI := (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation decI := (decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj colI).
  Local Abbreviation dpI := (built V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tabI := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation colY := (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation decY :=
    (decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj colY).
  Local Abbreviation tmY := (term V Ty Sym Fk2 Att2 unit Empty_set Obj).
  Local Abbreviation row := (delta_row En1).
  Local Abbreviation ygen := (talg_gen Empty_set Att2).
  Local Abbreviation presD := (inst_pres V Ty En1 Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation TF := (transform V Ty En1 Sym Fk1 Att1 row ygen Gen Sk Obj).
  Local Abbreviation elem := (pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
  Local Abbreviation part := (pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation out := (pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation valsT := (list (Ty * list tmI)).
  Local Abbreviation planT := (list (ygen * option tmD)).
  Local Abbreviation choiceT := (list (ygen * (nat * tmI))).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition pi_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | pi_ok a => f a
    | pi_fail w => pi_fail w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint pi_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => pi_ok []
    | a :: l' =>
        match f a with
        | pi_fail w => pi_fail w
        | pi_ok b =>
            match pi_map f l' with
            | pi_fail w => pi_fail w
            | pi_ok bs => pi_ok (b :: bs)
            end
        end
    end.

  (* Each element with its position, counting from n. *)
  Fixpoint pi_number {A : Type} (n : nat) (l : list A) : list (nat * A) :=
    match l with
    | [] => []
    | a :: l' => (n, a) :: pi_number (S n) l'
    end.

  (* Equality of the generators and of the labelled nulls of
     Delta_M(y(t)). *)
  Definition pi_row_eq_dec := delta_row_eq_dec En1_eq_dec.
  Definition pi_ygen_eq_dec := talg_gen_eq_dec Att2_eq_dec empty_set_eq_dec.

  (* Are two assignments the same list? *)
  Fixpoint pi_assign_eqb (a b : list (row * nat)) : bool :=
    match a, b with
    | [], [] => true
    | (r, i) :: a', (s, j) :: b' =>
        if pi_row_eq_dec r s then
          if Nat.eq_dec i j then pi_assign_eqb a' b' else false
        else false
    | _, _ => false
    end.

  (* ---------------------------------------------------------------- *)
  (* Candidates: every assignment of a row of I to each generator.     *)
  (* ---------------------------------------------------------------- *)

  (* For the generators gs of Delta_M(y(t)) (each with its entity of S),
     every list assigning to each generator, in order, a row of I at its
     entity. The first generator varies slowest; rows in I's order. *)
  Fixpoint pi_choices (IT : tabI) (gs : list (row * En1))
      : list (list (row * nat)) :=
    match gs with
    | [] => [[]]
    | (r, en) :: gs' =>
        let rest := pi_choices IT gs' in
        flat_map (fun i => map (fun l => (r, i) :: l) rest)
                 (sat_en En1_eq_dec IT en)
    end.

  (* The generator images of an assignment: the representative of each
     row. *)
  Definition pi_gen_imgs (IT : tabI) (a : list (row * nat))
      : run (list (row * tmI)) :=
    pi_map (fun p => match sat_repr IT (snd p) with
                     | Some u => pi_ok (fst p, u)
                     | None => pi_fail (pis_inst_no_repr (snd p))
                     end) a.

  (* ---------------------------------------------------------------- *)
  (* The labelled nulls: fixed by a term, or free. CQL: the bounded    *)
  (* term search of QueryExpFromCoQuery.eval0 (toCoQuery), with one    *)
  (* step of it applyAllSymbolsNotSk.                                  *)
  (* ---------------------------------------------------------------- *)

  (* The sort of a term of D: a type (inl) or an entity of S (inr). *)
  Local Abbreviation sortD := (Ty + En1)%type.
  (* A question over D: the decider of Delta_M(y(t)). *)
  Local Abbreviation qD := (question_fn V Ty En1 Sym Fk1 Att1 row ygen Obj).

  Definition pi_sort_eqb (a b : sortD) : bool :=
    match a, b with
    | inl x, inl y => if Ty_eq_dec x y then true else false
    | inr x, inr y => if En1_eq_dec x y then true else false
    | _, _ => false
    end.

  (* Are two terms of D the same term (written the same way)? *)
  Definition pi_tmD_eqb (u w : tmD) : bool :=
    term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      pi_row_eq_dec pi_ygen_eq_dec Obj_eq_dec u w.

  (* Is the term u among the terms of l? *)
  Definition pi_tm_mem (u : tmD) (l : list (tmD * sortD)) : bool :=
    existsb (fun p => pi_tmD_eqb u (fst p)) l.

  (* Every list taking, for each type of tys in order, a term of l of
     that type; the first position varies slowest, terms in l's order.
     For no types, the one empty list. (CQL's helper, which builds the
     argument lists of a function symbol from the terms found.) *)
  Fixpoint pi_args (l : list (tmD * sortD)) (tys : list Ty)
      : list (list tmD) :=
    match tys with
    | [] => [[]]
    | ty :: tys' =>
        let rest := pi_args l tys' in
        flat_map (fun p => if pi_sort_eqb (snd p) (inl ty)
                           then map (fun r => fst p :: r) rest else []) l
    end.

  (* One step of the search (CQL: applyAllSymbolsNotSk(J, set)): every
     generator of D; then each foreign key of D's schema applied to each
     term of l at its source entity; then each attribute likewise; then
     each function symbol of the typeside applied to every list of terms
     of l of its argument types. Each term comes with its sort. No
     labelled null is used. *)
  Definition pi_apply_all (D : presD) (l : list (tmD * sortD))
      : list (tmD * sortD) :=
    let sc := inst_sch D in
    map (fun p => (t_gen (fst p), inr (snd p))) (inst_gens D)
    ++ flat_map
         (fun k =>
            let '(fk, (src, dst)) := k in
            flat_map (fun p => if pi_sort_eqb (snd p) (inr src)
                               then [(t_fk fk (fst p), inr dst)] else []) l)
         (first_keys Fk1_eq_dec (sch_fks sc))
    ++ flat_map
         (fun k =>
            let '(att, (src, ty)) := k in
            flat_map (fun p => if pi_sort_eqb (snd p) (inr src)
                               then [(t_att att (fst p), inl ty)] else []) l)
         (first_keys Att1_eq_dec (sch_atts sc))
    ++ flat_map
         (fun k =>
            let '(f, (args, ty)) := k in
            map (fun us => (t_sym f us, inl ty)) (pi_args l args))
         (first_keys Sym_eq_dec
            (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts sc)))).

  (* The terms of ts that are not in l nor earlier in ts, in order. *)
  Fixpoint pi_new (l : list (tmD * sortD)) (ts : list (tmD * sortD))
      : list (tmD * sortD) :=
    match ts with
    | [] => []
    | p :: ts' =>
        if pi_tm_mem (fst p) l then pi_new l ts'
        else p :: pi_new (l ++ [p]) ts'
    end.

  (* Ask q, in order, whether the null g equals a term of ts of the
     null's type ty (CQL: J.type(Sk p) equals J.type(s), then
     J.dp().eq(null, Sk p, s)). The first term proved equal is the
     answer; None when every one is not equal; a question q does not
     decide stops the run. *)
  Fixpoint pi_fix_ask (t : En2) (q : qD) (g : ygen) (ty : Ty)
      (ts : list (tmD * sortD)) : run (option tmD) :=
    match ts with
    | [] => pi_ok None
    | (s, so) :: ts' =>
        if pi_sort_eqb so (inl ty) then
          match q [] (t_sk g) s with
          | d_equal => pi_ok (Some s)
          | d_not_equal => pi_fix_ask t q g ty ts'
          | d_undecided why => pi_fail (pis_fix_undecided t g s why)
          end
        else pi_fix_ask t q g ty ts'
    end.

  (* The search for the null g of type ty, with n levels left and l the
     terms built so far (CQL's set). Each level builds one step from l
     and asks about the terms not asked before; the terms of l were all
     asked at earlier levels. *)
  Fixpoint pi_fix_search (t : En2) (q : qD) (D : presD) (g : ygen)
      (ty : Ty) (n : nat) (l : list (tmD * sortD)) : run (option tmD) :=
    match n with
    | O => pi_ok None
    | S n' =>
        let nw := pi_new l (pi_apply_all D l) in
        pi_bind (pi_fix_ask t q g ty nw) (fun r =>
          match r with
          | Some s => pi_ok (Some s)
          | None => pi_fix_search t q D g ty n' (l ++ nw)
          end)
    end.

  (* The plan of D: for each labelled null of D, in order, (g, Some s)
     when the search with size levels finds s, the null being fixed to
     s; (g, None) when it finds nothing, the null being free. *)
  Definition pi_plan (t : En2) (q : qD) (size : nat) (D : presD)
      : run planT :=
    pi_map (fun p => pi_bind (pi_fix_search t q D (fst p) (snd p) size [])
                             (fun r => pi_ok (fst p, r)))
           (inst_sks D).

  (* The free nulls of a plan, in order. *)
  Definition pi_free (pl : planT) : list ygen :=
    map fst (filter (fun p => match snd p with None => true | Some _ => false end) pl).

  (* ---------------------------------------------------------------- *)
  (* The values of each type of I (CQL: Instance.makeModel).          *)
  (* ---------------------------------------------------------------- *)

  (* The listed values of type ty. *)
  Definition pi_vals_get (ty : Ty) (vs : valsT) : run (list tmI) :=
    match key_lookup Ty_eq_dec ty vs with
    | Some l => pi_ok l
    | None => pi_fail (pis_list_no_type ty)
    end.

  (* Replace the listed values of type ty by l. *)
  Definition pi_vals_set (ty : Ty) (l : list tmI) (vs : valsT) : valsT :=
    map (fun p => if Ty_eq_dec (fst p) ty then (fst p, l) else p) vs.

  (* Does the decider say u equals a value of l? CQL:
     dp().eq(null, cand, other) for each other value. *)
  Fixpoint pi_seen (dp : dpI) (u : tmI) (l : list tmI) : run bool :=
    match l with
    | [] => pi_ok false
    | v :: l' =>
        match ask dp [] u v with
        | d_equal => pi_ok true
        | d_not_equal => pi_seen dp u l'
        | d_undecided why => pi_fail (pis_list_undecided u v why)
        end
    end.

  (* Add each of us, in order, to the end of l unless it equals a value
     already there; the bool says whether anything was added. *)
  Fixpoint pi_add_all (dp : dpI) (us : list tmI) (l : list tmI)
      (changed : bool) : run (list tmI * bool) :=
    match us with
    | [] => pi_ok (l, changed)
    | u :: us' =>
        pi_bind (pi_seen dp u l) (fun seen =>
          if seen then pi_add_all dp us' l changed
          else pi_add_all dp us' (l ++ [u]) true)
    end.

  (* Add us to the values of type ty. *)
  Definition pi_add_to (dp : dpI) (ty : Ty) (us : list tmI) (vs : valsT)
      : run (valsT * bool) :=
    pi_bind (pi_vals_get ty vs) (fun l =>
    pi_bind (pi_add_all dp us l false) (fun lc =>
    pi_ok (pi_vals_set ty (fst lc) vs, snd lc))).

  (* Each value os of class c passes the class test, or the first that
     does not is refused. *)
  Fixpoint pi_test_values (ty : Ty) (c : Cls) (os : list Obj)
      : run (list Obj) :=
    match os with
    | [] => pi_ok []
    | o :: os' =>
        match obj_test c o with
        | Spec.base_term_type.obj_ok =>
            pi_bind (pi_test_values ty c os') (fun rest => pi_ok (o :: rest))
        | v => pi_fail (pis_bad_value ty c o v)
        end
    end.

  (* The values of ty as an external type: none when ty is not external;
     the values of its class when the class can be listed and each value
     passes the class test; a refusal otherwise. CQL:
     TypeSide.enumerate on js.java_tys.get(ty). *)
  Definition pi_java_values (ty : Ty) : run (list Obj) :=
    match key_lookup Ty_eq_dec ty java_tys with
    | None => pi_ok []
    | Some c =>
        match cls_enum c with
        | Some os => pi_test_values ty c os
        | None => pi_fail (pis_cannot_list ty c)
        end
    end.

  (* The external values of the types tys, type by type, each with its
     type. *)
  Definition pi_java_all (tys : list Ty) : run (list (Obj * Ty)) :=
    pi_bind (pi_map (fun ty =>
               pi_bind (pi_java_values ty) (fun os =>
               pi_ok (map (fun o => (o, ty)) os))) tys)
      (fun ls => pi_ok (List.concat ls)).

  (* First, the external values js, in order, each at its type. *)
  Fixpoint pi_add_java (dp : dpI) (js : list (Obj * Ty)) (vs : valsT)
      : run valsT :=
    match js with
    | [] => pi_ok vs
    | (o, ty) :: js' =>
        pi_bind (pi_add_to dp ty [t_obj o ty] vs) (fun vc =>
        pi_add_java dp js' (fst vc))
    end.

  (* A generator of I's type algebra as a term of I. CQL: reprT. A
     labelled null is itself; the value x.att of attribute att at row x
     is att applied to the representative of x. *)
  Definition pi_talg_value (IT : tabI) (g : talg_gen Sk Att1) : run tmI :=
    match g with
    | inl s => pi_ok (t_sk s)
    | inr (x, a) =>
        match sat_repr IT x with
        | Some u => pi_ok (t_att a u)
        | None => pi_fail (pis_inst_no_repr x)
        end
    end.

  (* The generators of I's type algebra, each with its type: every
     labelled null of I's collage (each once, at its first entry), then,
     for every entity en of S in order, every row x of en in I and every
     attribute att leaving en, the generator x.att. CQL: the keys of
     algebra().talg().sks, with their types. *)
  Definition pi_talg_gens (IP : presI) (IT : tabI)
      : list (talg_gen Sk Att1 * Ty) :=
    map (fun p => (inl (fst p), snd p))
        (first_keys Sk_eq_dec (col_sks (inst_collage IP)))
    ++ flat_map
         (fun en =>
            flat_map
              (fun x => map (fun p => (inr (x, fst p), snd p))
                            (atts_from En1_eq_dec Att1_eq_dec (inst_sch IP) en))
              (sat_en En1_eq_dec IT en))
         (sch_ens (inst_sch IP)).

  (* Second, each generator of I's type algebra, at its type. *)
  Fixpoint pi_add_gens (dp : dpI) (IT : tabI)
      (gs : list (talg_gen Sk Att1 * Ty)) (vs : valsT) : run valsT :=
    match gs with
    | [] => pi_ok vs
    | (g, ty) :: gs' =>
        pi_bind (pi_talg_value IT g) (fun u =>
        pi_bind (pi_add_to dp ty [u] vs) (fun vc =>
        pi_add_gens dp IT gs' (fst vc)))
    end.

  (* Every list taking one value from each list, in order; the first
     list varies slowest. *)
  Fixpoint pi_prod (ls : list (list tmI)) : list (list tmI) :=
    match ls with
    | [] => [[]]
    | l :: ls' =>
        let rest := pi_prod ls' in
        flat_map (fun u => map (fun r => u :: r) rest) l
    end.

  (* One round: for each function symbol in order, every application of
     it to values already listed (those listed when the symbol's turn
     comes) is added to its result type. The bool: was anything added. *)
  Fixpoint pi_round (dp : dpI) (syms : list (Sym * (list Ty * Ty)))
      (vs : valsT) (changed : bool) : run (valsT * bool) :=
    match syms with
    | [] => pi_ok (vs, changed)
    | (f, (args, ty)) :: syms' =>
        pi_bind (pi_map (fun a => pi_vals_get a vs) args) (fun ls =>
        pi_bind (pi_add_to dp ty (map (fun us => t_sym f us) (pi_prod ls)) vs)
          (fun vc =>
        pi_round dp syms' (fst vc) (orb changed (snd vc))))
    end.

  (* Rounds until one adds nothing, at most n of them; when n runs out
     first, "out of steps". CQL: the for (;;) loop of makeModel, which
     has no bound. *)
  Fixpoint pi_rounds (dp : dpI) (syms : list (Sym * (list Ty * Ty)))
      (n : nat) (vs : valsT) : run valsT :=
    match n with
    | O => pi_fail pis_list_out_of_steps
    | S n' =>
        pi_bind (pi_round dp syms vs false) (fun vc =>
          if snd vc then pi_rounds dp syms n' (fst vc) else pi_ok (fst vc))
    end.

  (* The types of I's typeside. *)
  Definition pi_tys (IP : presI) : list Ty :=
    Spec.base_sig.sig_sorts (Spec.base_typeside.ts_sig (sch_ts (inst_sch IP))).

  (* The values of every type of I's typeside: the external values js,
     then the generators of I's type algebra, then the closure under the
     function symbols, with step limit fuel. dp is I's decider with js
     declared. *)
  Definition pi_values (fuel : nat) (IP : presI) (IT : tabI) (dp : dpI)
      (js : list (Obj * Ty)) : run valsT :=
    let sg := Spec.base_typeside.ts_sig (sch_ts (inst_sch IP)) in
    let tys := pi_tys IP in
    pi_bind (pi_add_java dp js (map (fun ty => (ty, [])) tys)) (fun vs1 =>
    pi_bind (pi_add_gens dp IT (pi_talg_gens IP IT) vs1) (fun vs2 =>
    pi_rounds dp (first_keys Sym_eq_dec (Spec.base_sig.sig_syms sg)) fuel vs2)).

  (* Every choice of a listed value for each free null fs of D, with the
     value's position; the first null varies slowest, values in list
     order. *)
  Fixpoint pi_null_choices (t : En2) (D : presD) (vs : valsT) (fs : list ygen)
      : run (list choiceT) :=
    match fs with
    | [] => pi_ok [[]]
    | g :: fs' =>
        match key_lookup pi_ygen_eq_dec g (inst_sks D) with
        | None => pi_fail (pis_null_no_type t g)
        | Some ty =>
            pi_bind (pi_vals_get ty vs) (fun l =>
            pi_bind (pi_null_choices t D vs fs') (fun rest =>
            pi_ok (flat_map (fun iv => map (fun c => (g, iv) :: c) rest)
                            (pi_number 0 l))))
        end
    end.

  (* The null images of a candidate: follow the plan; a free null gets
     its chosen value, any other null the image of its term under the
     transform built so far. *)
  Fixpoint pi_apply_plan (t : En2) (D : presD) (IP : presI)
      (gens : list (row * tmI)) (ch : choiceT) (pl : planT)
      (acc : list (ygen * tmI)) : run (list (ygen * tmI)) :=
    match pl with
    | [] => pi_ok acc
    | (g, None) :: pl' =>
        match key_lookup pi_ygen_eq_dec g ch with
        | Some iv => pi_apply_plan t D IP gens ch pl' (acc ++ [(g, snd iv)])
        | None => pi_fail (pis_null_unchosen t g)
        end
    | (g, Some u) :: pl' =>
        match tf_apply pi_row_eq_dec pi_ygen_eq_dec
                (Build_transform D IP gens acc) u with
        | inl v => pi_apply_plan t D IP gens ch pl' (acc ++ [(g, v)])
        | inr m => pi_fail (pis_null_image t g m)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Keeping the candidates that are transforms.                       *)
  (* ---------------------------------------------------------------- *)

  (* The check of base_transform_check.v with its second pass on
     (dont_validate = false) and I's decider dp. tfc_ok: keep;
     "not provable": drop; anything else: stop. *)
  Definition pi_keep (t : En2) (dp : dpI) (T : TF) : run bool :=
    match tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec pi_row_eq_dec pi_ygen_eq_dec
            Gen_eq_dec Sk_eq_dec false dp T with
    | tfc_ok => pi_ok true
    | tfc_bad (tce_not_provable _ _ _) => pi_ok false
    | tfc_bad err => pi_fail (pis_check t err)
    | tfc_types_only => pi_fail (pis_types_only t)
    end.

  (* The candidate transform of an assignment a and a choice ch. *)
  Definition pi_candidate (t : En2) (D : presD) (IP : presI) (IT : tabI)
      (pl : planT) (a : list (row * nat)) (ch : choiceT) : run TF :=
    pi_bind (pi_gen_imgs IT a) (fun gens =>
    pi_bind (pi_apply_plan t D IP gens ch pl []) (fun sks =>
    pi_ok (Build_transform D IP gens sks))).

  (* The rows of Pi_M(I) at t, from the candidates cs, in order. *)
  Fixpoint pi_elems (t : En2) (dp : dpI) (D : presD) (IP : presI) (IT : tabI)
      (pl : planT) (cs : list (list (row * nat) * choiceT))
      : run (list elem) :=
    match cs with
    | [] => pi_ok []
    | (a, ch) :: cs' =>
        pi_bind (pi_candidate t D IP IT pl a ch) (fun T =>
        pi_bind (pi_keep t dp T) (fun keep =>
        pi_bind (pi_elems t dp D IP IT pl cs') (fun rest =>
        pi_ok (if keep
               then mk_pi_elem a (map (fun p => (fst p, fst (snd p))) ch) T
                    :: rest
               else rest))))
    end.

  (* ---------------------------------------------------------------- *)
  (* One entity of T.                                                  *)
  (* ---------------------------------------------------------------- *)

  Local Abbreviation prepT :=
    (sat_tables V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
     * (delta_out V Ty Sym En1 Fk1 Att1 Empty_set Att2 Obj * planT))%type.

  (* What entity t gives before I is looked at: the tables of y(t) (one
     generator tt of entity t, over T; decider dY, step limit fuel),
     Delta_M of y(t) (through its type algebra), and the plan for its
     nulls: each is searched for among the terms of at most size levels,
     asked of Delta_M(y(t))'s decider (delta_question: translate to T,
     then ask y(t)'s decider dY). *)
  Definition pi_prep (dY : decY) (fuel size : nat) (M : mp) (t : En2) : run prepT :=
    let Y := @repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj (map_dst M) tt t in
    match repr_tables En2_eq_dec Fk2_eq_dec pi_unit_eq_dec dY fuel
            (map_dst M) tt t with
    | rr_stop w => pi_fail (pis_repr t w)
    | rr_ok YT =>
        match talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec
                Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec
                (map_dst M) (inst_collage Y) YT with
        | ta_stop w => pi_fail (pis_talg t w)
        | ta_ok YA =>
            match delta_inst _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec M YT YA with
            | dl_stop w => pi_fail (pis_delta t w)
            | dl_ok DO =>
                let D := dlo_pres DO in
                let bY := dY fuel (inst_collage Y) in
                let qJ := delta_question _ _ _ _ _ _ _ _ _ _ _ _
                            V_eq_dec Fk1_eq_dec Att1_eq_dec M YT (ask bY) in
                pi_bind (pi_plan t qJ size D) (fun pl => pi_ok (YT, (DO, pl)))
            end
        end
    end.

  (* The rows at entity t: every assignment of rows of I to the
     generators of Delta_M(y(t)) (slowest) with every choice of listed
     values vs for its free nulls, kept when the check accepts it. *)
  Definition pi_part_of (IP : presI) (IT : tabI) (dp : dpI) (vs : valsT)
      (tp : En2 * prepT) : run part :=
    let t := fst tp in
    let YT := fst (snd tp) in
    let DO := fst (snd (snd tp)) in
    let pl := snd (snd (snd tp)) in
    let D := dlo_pres DO in
    pi_bind (pi_null_choices t D vs (pi_free pl)) (fun ncs =>
    pi_bind (pi_elems t dp D IP IT pl
               (flat_map (fun a => map (fun ch => (a, ch)) ncs)
                         (pi_choices IT (inst_gens D)))) (fun es =>
    pi_ok (mk_pi_part t YT DO pl es))).

  (* Is some null of some entity free? *)
  Definition pi_any_free (pres : list (En2 * prepT)) : bool :=
    existsb (fun tp => match pi_free (snd (snd (snd tp))) with
                       | [] => false
                       | _ :: _ => true
                       end) pres.

  (* ---------------------------------------------------------------- *)
  (* Foreign keys: precomposition with Delta_M(y(fk)).                 *)
  (* ---------------------------------------------------------------- *)

  (* y(fk) on an entity term of y(t'): its generator becomes
     fk(generator of y(t)). Entity terms of y(t') are foreign keys over
     the generator; any other part is left as it is. *)
  Fixpoint pi_shift (fk : Fk2) (u : tmY) : tmY :=
    match u with
    | t_gen g => t_fk fk (t_gen g)
    | t_fk k a => t_fk k (pi_shift fk a)
    | _ => u
    end.

  (* The row x of y(t) (part P) that y(fk) sends row x' of y(t') (part
     P') to: the row of x''s representative with fk(generator) for its
     generator. *)
  Definition pi_fk_row (P P' : part) (fk : Fk2) (x' : nat) : run nat :=
    match sat_repr (pp_ytab P') x' with
    | None => pi_fail (pis_no_y_repr (pp_en P') x')
    | Some rep =>
        match talg_nf Fk2_eq_dec pi_unit_eq_dec (pp_ytab P) (pi_shift fk rep) with
        | None => pi_fail (pis_fk_no_row (pp_en P) fk x')
        | Some x => pi_ok x
        end
    end.

  (* Does row beta give each free null g of want a value the decider
     says equals the wanted value v? *)
  Fixpoint pi_nulls_agree (t : En2) (fk : Fk2) (dp : dpI) (beta : elem)
      (want : list (ygen * tmI)) : run bool :=
    match want with
    | [] => pi_ok true
    | (g, v) :: want' =>
        match tf_sk_img pi_ygen_eq_dec (pe_tf beta) g with
        | None => pi_ok false
        | Some w =>
            match ask dp [] w v with
            | d_equal => pi_nulls_agree t fk dp beta want'
            | d_not_equal => pi_ok false
            | d_undecided why => pi_fail (pis_fk_undecided t fk why)
            end
        end
    end.

  (* The position, counting from n, of the first row of es with
     assignment a whose free nulls have the values want. *)
  Fixpoint pi_index (t : En2) (fk : Fk2) (dp : dpI) (a : list (row * nat))
      (want : list (ygen * tmI)) (es : list elem) (n : nat)
      : run (option nat) :=
    match es with
    | [] => pi_ok None
    | e :: es' =>
        if pi_assign_eqb a (pe_assign e) then
          pi_bind (pi_nulls_agree t fk dp e want) (fun ok =>
            if ok then pi_ok (Some n) else pi_index t fk dp a want es' (S n))
        else pi_index t fk dp a want es' (S n)
    end.

  (* Row j (alpha) of the part P (entity t), foreign key p = (fk, t'):
     the row of t' that is alpha composed with Delta_M(y(fk)). It sends
     each generator (en, x') of Delta_M(y(t')) to alpha's row for
     (en, x), and each free null x'.att of Delta_M(y(t')) to alpha's
     image of x.att, x the row of y(t) that y(fk) sends x' to. *)
  Definition pi_fk_one (dp : dpI) (parts : list part) (P : part) (j : nat)
      (alpha : elem) (p : Fk2 * En2) : run (Fk2 * (En2 * nat)) :=
    let t := pp_en P in
    let fk := fst p in
    let t' := snd p in
    match key_lookup En2_eq_dec t' (map (fun q => (pp_en q, q)) parts) with
    | None => pi_fail (pis_fk_no_entity t fk t')
    | Some P' =>
        pi_bind
          (pi_map (fun gp =>
             let r' := fst gp in
             pi_bind (pi_fk_row P P' fk (snd r')) (fun x =>
               match key_lookup pi_row_eq_dec (fst r', x) (pe_assign alpha) with
               | None => pi_fail (pis_fk_no_image t fk (fst r', x))
               | Some i => pi_ok (r', i)
               end))
             (inst_gens (dlo_pres (pp_delta P'))))
          (fun a =>
        pi_bind
          (pi_map (fun g : ygen =>
             match g with
             | inl e => Empty_set_rect (fun _ => run (ygen * tmI)) e
             | inr (x', att) =>
                 pi_bind (pi_fk_row P P' fk x') (fun x =>
                   match tf_sk_img pi_ygen_eq_dec (pe_tf alpha) (inr (x, att)) with
                   | None => pi_fail (pis_fk_no_null_image t fk g)
                   | Some v => pi_ok (g, v)
                   end)
             end)
             (pi_free (pp_plan P')))
          (fun want =>
        pi_bind (pi_index t fk dp a want (pp_elems P') 0) (fun o =>
          match o with
          | None => pi_fail (pis_fk_no_match t fk j)
          | Some j' => pi_ok (fk, (t', j'))
          end)))
    end.

  (* The foreign keys of every row, part by part, row by row. *)
  Definition pi_fk_table (dp : dpI) (M : mp) (parts : list part)
      : run (list ((En2 * nat) * list (Fk2 * (En2 * nat)))) :=
    pi_bind
      (pi_map (fun P =>
         pi_map (fun ja =>
           pi_bind
             (pi_map (pi_fk_one dp parts P (fst ja) (snd ja))
                     (fks_from En2_eq_dec Fk2_eq_dec (map_dst M) (pp_en P)))
             (fun fs => pi_ok ((pp_en P, fst ja), fs)))
           (pi_number 0 (pp_elems P)))
         parts)
      (fun ls => pi_ok (List.concat ls)).

  (* ---------------------------------------------------------------- *)
  (* Attributes: the image of the null generator.att.                  *)
  (* ---------------------------------------------------------------- *)

  (* Row j (alpha) of the part P, attribute p = (att, its type): alpha's
     image of the null (row of y(t)'s generator, att). *)
  Definition pi_att_one (P : part) (j : nat) (alpha : elem) (p : Att2 * Ty)
      : run (Att2 * tmI) :=
    let t := pp_en P in
    match sat_gen Fk2_eq_dec pi_unit_eq_dec (pp_ytab P) tt with
    | None => pi_fail (pis_no_gen_row t)
    | Some xg =>
        match tf_sk_img pi_ygen_eq_dec (pe_tf alpha) (inr (xg, fst p)) with
        | None => pi_fail (pis_att_no_value t (fst p) j)
        | Some v => pi_ok (fst p, v)
        end
    end.

  (* The attributes of every row, part by part, row by row. *)
  Definition pi_att_table (M : mp) (parts : list part)
      : run (list ((En2 * nat) * list (Att2 * tmI))) :=
    pi_bind
      (pi_map (fun P =>
         pi_map (fun ja =>
           pi_bind
             (pi_map (pi_att_one P (fst ja) (snd ja))
                     (atts_from En2_eq_dec Att2_eq_dec (map_dst M) (pp_en P)))
             (fun vs => pi_ok ((pp_en P, fst ja), vs)))
           (pi_number 0 (pp_elems P)))
         parts)
      (fun ls => pi_ok (List.concat ls)).

  (* ---------------------------------------------------------------- *)
  (* Pi.                                                               *)
  (* ---------------------------------------------------------------- *)

  (* Pi_M(I) from I's tables IT. The values of the types of I are
     listed only when some null is free; then the external values are
     declared to I's decider first. One built decider dp serves the
     listing, the check of the candidates and the foreign keys. *)
  Definition pi_of_tables (dI : decI) (dY : decY) (fuel size : nat) (M : mp)
      (IP : presI) (IT : tabI) : run out :=
    pi_bind (pi_map (fun t => pi_bind (pi_prep dY fuel size M t)
                                      (fun pr => pi_ok (t, pr)))
                    (sch_ens (map_dst M))) (fun pres =>
    pi_bind (if pi_any_free pres then pi_java_all (pi_tys IP) else pi_ok [])
      (fun js =>
    let dp := dI fuel (pi_dec_collage IP js) in
    pi_bind (if pi_any_free pres
             then pi_bind (pi_values fuel IP IT dp js) (fun vs => pi_ok (Some vs))
             else pi_ok None) (fun ovs =>
    let vs := match ovs with Some vs => vs | None => [] end in
    pi_bind (pi_map (pi_part_of IP IT dp vs) pres) (fun parts =>
    pi_bind (pi_fk_table dp M parts) (fun fks =>
    pi_bind (pi_att_table M parts) (fun atts =>
    pi_ok (mk_pi_out parts fks atts ovs js))))))).

  (* Pi_M(I). dI: I's decider (built on I's entity-side collage for
     saturation; on I's whole collage, with the listed external values
     declared, for the listing of values, the check and the foreign
     keys); dY: the decider for each y(t); fuel: the one step limit,
     for every saturation, every decider and the listing of values;
     size: the number of levels of the search that fixes the nulls
     (CQL's option toCoQuery_max_term_size, 3 by default). *)
  Definition pi_inst (dI : decI) (dY : decY) (fuel size : nat) (M : mp)
      (IP : presI) : run out :=
    match saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP with
    | run_stop w => pi_fail (pis_inst_sat w)
    | run_ok IT => pi_of_tables dI dY fuel size M IP IT
    end.

End Pi.


Arguments pi_row_eq_dec {En1} En1_eq_dec r s.
Arguments pi_ygen_eq_dec {Att2} Att2_eq_dec x y.
Arguments pi_inst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls}
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
  Sk_eq_dec Obj_eq_dec dI dY fuel size M IP.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_inst.v). Statements only.               *)
(* Each quantifies over: the thirteen type names, the external types,  *)
(* their test and their listing, the twelve equality tests, I's        *)
(* decider dI, the decider dY for the y(t), the step limit, the size   *)
(* bound of the search for the nulls, the mapping M and the            *)
(* presentation IP of I.                                               *)
(* ------------------------------------------------------------------ *)

(* When saturating I stops, Pi stops with the same reason. *)
Definition pi_inst_sat_stop_passed : Prop :=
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
         (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1 Gen Sk Obj),
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_stop w ->
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
    = pi_fail (pis_inst_sat w).

(* An answer has one part per entity of T, in T's order. *)
Definition pi_parts_are_entities : Prop :=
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
         (o : pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    map pp_en (po_parts o)
    = Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M).

(* Every row of an answer is a transform from that part's
   Delta_M(y(t)) to I which the check of base_transform_check.v, with
   its second pass on and I's decider (on I's collage with the
   declared external values), accepts. *)
Definition pi_rows_pass_check : Prop :=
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
         (o : pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (a : pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj),
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    In P (po_parts o) -> In a (pp_elems P) ->
    Spec.base_transform.tf_src (pe_tf a)
      = Spec.delta_inst.dlo_pres (pp_delta P)
    /\ Spec.base_transform.tf_dst (pe_tf a) = IP
    /\ Spec.base_transform_check.tf_eqs_check java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (pi_row_eq_dec En1_eq_dec) (pi_ygen_eq_dec Att2_eq_dec)
         Gen_eq_dec Sk_eq_dec false
         (dI fuel (pi_dec_collage IP (po_declared o))) (pe_tf a)
       = Spec.base_transform_check.tfc_ok.

(* In a row of an answer, each generator (r, en) of Delta_M(y(t)) goes
   to the representative of a row of I at en, and pe_assign records
   that row. *)
Definition pi_rows_gens_are_rows : Prop :=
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
         (o : pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (a : pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (r : Spec.delta_inst.delta_row En1) (en : En1),
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    In P (po_parts o) -> In a (pp_elems P) ->
    In (r, en) (Spec.base_instance.inst_gens
                  (Spec.delta_inst.dlo_pres (pp_delta P))) ->
    exists i u,
      Spec.base_saturate.key_lookup (pi_row_eq_dec En1_eq_dec) r (pe_assign a)
        = Some i
      /\ In i (Spec.base_saturate.sat_en En1_eq_dec IT en)
      /\ Spec.base_saturate.sat_repr IT i = Some u
      /\ Spec.base_transform.tf_gen_img (pi_row_eq_dec En1_eq_dec) (pe_tf a) r
         = Some u.

(* No two rows of one part have the same assignment and the same
   choice of listed values for the free nulls. *)
Definition pi_rows_distinct : Prop :=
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
         (o : pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (P : pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj),
    pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
    In P (po_parts o) ->
    NoDup (map (fun a => (pe_assign a, pe_nulls a)) (pp_elems P)).
