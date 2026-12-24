(* Piece sigma-types-iff: Sigma keeps the data values unchanged exactly
   when the mapping's attribute part is cartesian.
   Paper, Proposition `prop:sigma_preserves_when` (7-migration.tex lines
   402-426): Sigma_F preserves type-algebras iff F_o is cartesian.
   Lean: `sigma_preserves_typeAlgebras_iff` (P7_12.lean),
     (forall I, IsIso (unitT F I)) <-> IsIso F.O,
   with the representable step `unitT_ent` (P7_12_unit.lean).

   "Preserves" is read as the proof and the Lean read it: the canonical
   map from the type algebra of I to the type algebra of Sigma_F I (the
   type side of the unit I -> Delta_F Sigma_F I) is an isomorphism, for
   every I. "Cartesian" is read as the Lean reads it: for every entity c
   and type tau, F_o: S_o(c, tau) -> T_o(F c, tau) (translation of an
   observable on c along M, up to provable equality) is a bijection.

   Here, as a law about sigma-tables and base-talg:
     - the type algebra of I is base-talg's presentation of I (I's
       tables and its generators and equations), read with the
       typeside's equations; that of Sigma_M I is the one sigma_tables
       hands back;
     - unit_t_term computes the canonical map on type-algebra terms: a
       labelled null goes to itself; the generator x.a (row x,
       attribute a) goes to the translation along M of a(repr x), read
       in the tables of Sigma_M I; function symbols and external values
       are kept. It stops with a reason when a lookup fails;
     - unit_t_iso: that map is total, keeps sorts, is injective and is
       onto, up to provable equality;
     - map_cartesian: translation along M of observables is total,
       keeps sorts, is injective and is onto, up to provable equality.
   Runs that stop (step limit, decider, divergence pre-check) give no
   type algebra; the laws speak of finished runs only.

   Three statements:
     sigma_types_if    cartesian -> every finished Sigma keeps the type
                       algebra (no condition on runs finishing);
     sigma_types_repr  at the instance represented by one entity c (one
                       generator, nothing else), when its runs finish:
                       the unit is an iso iff F_o is a bijection at c
                       (Lean unitT_ent; the paper's last proof step);
     sigma_types_iff   the proposition: when the runs on every
                       represented instance finish for some step limit,
                       every finished Sigma keeps the type algebra iff
                       M is cartesian.
   Not here: Sigma itself (sigma-tables), the type algebra (base-talg),
   the consistency refusal (sigma-consistency), the simplified type
   algebra (talg_reduction > 0), the weaker reading "some isomorphism
   exists", and any claim that base-talg's presentation presents the
   paper's I o i_T.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide
  Spec.base_decide_sound Spec.base_typeside Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_translate Spec.base_saturate Spec.base_talg
  Spec.base_diverge_guard Spec.sigma_tables Spec.base_term_type
  Spec.base_schema_check Spec.base_instance_check Spec.base_mapping_check
  Spec.base_mapping_eqs.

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
(* Provable equality, every external value a constant.                 *)
(* ------------------------------------------------------------------ *)

(* A theory built by col_to_kb declares an external value only when an
   equation holds it (toKbObj). The paper's typeside has every value of
   a type as a constant. To read a theory that way, with_vals adds, for
   each (o, ty) of l, the equation o = o in the empty context: it
   declares o as a constant of type ty and proves nothing new about
   other terms. *)
Section Vals.

  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.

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
  Local Abbreviation ctx := (dp_ctx V Ty En).

  (* The equation o = o, in the empty context. *)
  Definition val_eq (p : Obj * Ty) : col_eq V Ty En Sym Fk Att Gen Sk Obj :=
    Build_col_eq [] (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p)).

  (* C with the external values of l declared. *)
  Definition with_vals (C : col) (l : list (Obj * Ty)) : col :=
    Build_collage (col_sig C) (col_ens C) (col_atts C) (col_fks C)
                  (col_gens C) (col_sks C)
                  (col_eqs C ++ map val_eq l).

  (* The sort of t in context c over C's theory, t's own external values
     declared. Computes. *)
  Definition vals_sort (C : col) (c : ctx) (t : tm) : option (Ty + En) :=
    sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En_eq_dec
      (col_to_kb (with_vals C (term_objs t))) c t.

  (* t and u are provably equal in context c over C's theory, with some
     finite set of external values declared as constants (paper
     Def. 4.16 on base-decide-sound's `provable`). *)
  Definition vals_eq (C : col) (c : ctx) (t u : tm) : Prop :=
    exists l : list (Obj * Ty),
      provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec En_eq_dec (col_to_kb (with_vals C l)) c t u.

  (* A decider over collages answers rightly: once built on a collage Z
     (as saturation builds it), every "equal" / "not equal" it gives is
     right for Z's theory (base-decide-sound's answers_right). *)
  Definition col_decider_right
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col) : Prop :=
    forall (fuel : nat) (Z : col) (q : question_fn V Ty En Sym Fk Att Gen Sk Obj),
      d fuel Z = built_ok q ->
      answers_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec (col_to_kb Z) q.

End Vals.

(* ------------------------------------------------------------------ *)
(* The type algebra as a theory.                                       *)
(* ------------------------------------------------------------------ *)

Section TalgTheory.

  Context {V Ty Sym Sk Att Obj : Type}.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation ttm := (talg_term V Ty Sym Sk Att Obj).
  Local Abbreviation tcol :=
    (collage V Ty Empty_set Sym Empty_set Empty_set Empty_set
             (talg_gen Sk Att) Obj).

  (* One equation of a type algebra, in the empty context. *)
  Definition talg_eq_to_col (p : ttm * ttm)
      : col_eq V Ty Empty_set Sym Empty_set Empty_set Empty_set
               (talg_gen Sk Att) Obj :=
    Build_col_eq [] (fst p) (snd p).

  (* The presented T-algebra as a collage: the typeside's types,
     symbols and equations; the type algebra's generators as labelled
     nulls with their types; its equations. No entities, attributes,
     foreign keys or generators. *)
  Definition talg_collage (ts : typeside V Ty Sym Obj)
      (A : talg V Ty Sym Sk Att Obj) : tcol :=
    Build_collage (ts_sig ts) [] [] [] [] (talg_sks A)
                  (map ts_eq_to_col (ts_eqs ts)
                   ++ map talg_eq_to_col (talg_eqs A)).

  (* The sort of a closed type-algebra term. *)
  Definition talg_sort (ts : typeside V Ty Sym Obj)
      (A : talg V Ty Sym Sk Att Obj) (t : ttm) : option (Ty + Empty_set) :=
    vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (talg_collage ts A) [] t.

  (* Two closed type-algebra terms are provably equal: the same element
     of the presented algebra. *)
  Definition talg_equal (ts : typeside V Ty Sym Obj)
      (A : talg V Ty Sym Sk Att Obj) (t u : ttm) : Prop :=
    vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Spec.base_talg.empty_set_eq_dec (talg_gen_eq_dec Att_eq_dec Sk_eq_dec)
      Obj_eq_dec Spec.base_talg.empty_set_eq_dec
      (talg_collage ts A) [] t u.

End TalgTheory.

(* ------------------------------------------------------------------ *)
(* Observables.                                                        *)
(* ------------------------------------------------------------------ *)

Section Observables.

  Context {V Ty En Sym Fk Att Obj : Type}.

  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation stm := (sch_term V Ty Sym Fk Att Obj).
  Local Abbreviation scol :=
    (collage V Ty En Sym Fk Att Empty_set Empty_set Obj).

  (* The theory of a schema: its collage (typeside, entities,
     attributes, foreign keys, schema and typeside equations). *)
  Definition sch_col (S : schema V Ty En Sym Fk Att Obj) : scol :=
    @sch_collage V Ty En Sym Fk Att Empty_set Empty_set Obj S.

  (* The sort of t in the context (v: c) over S. An observable on c of
     type tau (paper 5-schemas.tex lines 94-98) is a t with sort
     inl tau here. *)
  Definition obs_sort (S : schema V Ty En Sym Fk Att Obj) (v : V) (c : En)
      (t : stm) : option (Ty + En) :=
    vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec En_eq_dec (sch_col S) [(v, inr c)] t.

  (* t and u are provably equal in the context (v: c) over S: the same
     element of S_o(c, tau). *)
  Definition obs_equal (S : schema V Ty En Sym Fk Att Obj) (v : V) (c : En)
      (t u : stm) : Prop :=
    vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec En_eq_dec (sch_col S) [(v, inr c)] t u.

End Observables.

(* ------------------------------------------------------------------ *)
(* The canonical map on type algebras (type side of the unit).         *)
(* ------------------------------------------------------------------ *)

(* Why the map gives no image.
     ut_no_repr x   row x of I's tables has no representative
     ut_trans e     translating a(repr x) along M failed (base-translate)
     ut_talg w      the translated term could not be read in the tables
                    of Sigma_M I (base-talg's trans_x stopped) *)
Inductive unit_t_stop (V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| ut_no_repr (x : nat)
| ut_trans (e : trans_error Fk1 Att1)
| ut_talg (w : talg_stop V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

Inductive unit_t_run (V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A : Type)
  : Type :=
| ut_ok (a : A)
| ut_stop (why : unit_t_stop V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments ut_no_repr {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} x.
Arguments ut_trans {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments ut_talg {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} w.
Arguments ut_ok {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} a.
Arguments ut_stop {V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A} why.

Section SigmaTypes.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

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

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres1 := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tables1 := (sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tables2 := (sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ttm1 := (talg_term V Ty Sym Sk Att1 Obj).
  Local Abbreviation ttm2 := (talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation run :=
    (unit_t_run V Ty Sym Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation col1 := (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation col2 := (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation dec1 := (decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj col1).
  Local Abbreviation dec2 := (decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj col2).
  Local Abbreviation out := (sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj).

  (* The image of one generator of I's type algebra. TI are I's tables,
     TJ those of Sigma_M I.
       inl s      (labelled null s of I) -> the null s of Sigma_M I
                  (sigma_pres keeps I's nulls)
       inr (x, a) (the value of a at row x) -> the translation along M of
                  a(r), r the representative of x, read in TJ: each
                  attribute of a row becomes that row's generator. *)
  Definition unit_t_gen (M : mp) (TI : tables1) (TJ : tables2)
      (y : talg_gen Sk Att1) : run ttm2 :=
    match y with
    | inl s => ut_ok (t_sk (inl s))
    | inr (x, a) =>
        match sat_repr TI x with
        | None => ut_stop (ut_no_repr x)
        | Some r =>
            match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (t_att a r) with
            | tr_err e => ut_stop (ut_trans e)
            | tr_ok u =>
                match trans_x Fk2_eq_dec Gen_eq_dec TJ u with
                | ta_stop w => ut_stop (ut_talg w)
                | ta_ok v => ut_ok v
                end
            end
        end
    end.

  (* The canonical map on type-algebra terms: generators by unit_t_gen;
     function symbols, external values and variables kept, arguments
     left to right; the first stop is reported. A type-algebra term has
     no attribute, foreign key or generator (Empty_set). *)
  Fixpoint unit_t_term (M : mp) (TI : tables1) (TJ : tables2) (t : ttm1)
      {struct t} : run ttm2 :=
    match t with
    | t_var x => ut_ok (t_var x)
    | t_obj o ty => ut_ok (t_obj o ty)
    | t_sk y => unit_t_gen M TI TJ y
    | t_sym f args =>
        let fix go (ts : list ttm1) : run (list ttm2) :=
          match ts with
          | [] => ut_ok []
          | u :: us =>
              match unit_t_term M TI TJ u with
              | ut_stop w => ut_stop w
              | ut_ok u' =>
                  match go us with
                  | ut_stop w => ut_stop w
                  | ut_ok us' => ut_ok (u' :: us')
                  end
              end
          end in
        match go args with
        | ut_stop w => ut_stop w
        | ut_ok args' => ut_ok (t_sym f args')
        end
    | t_att a _ => match a with end
    | t_fk k _ => match k with end
    | t_gen g => match g with end
    end.

  (* The canonical map from the type algebra AI of I (tables TI) to the
     type algebra of Sigma_M I (the finished run o) is an isomorphism:
     for every type tau,
       (total)      every term of sort tau has an image, of sort tau;
       (injective)  terms of sort tau with provably equal images are
                    provably equal;
       (well-defined) provably equal terms of sort tau have provably
                    equal images, so the map is a map on classes;
       (onto)       every term of sort tau of Sigma_M I's algebra is
                    provably equal to an image of a term of sort tau.
     I's algebra is read with I's typeside, Sigma_M I's with M's
     target's. *)
  Definition unit_t_iso (M : mp) (I : pres1) (TI : tables1)
      (AI : talg V Ty Sym Sk Att1 Obj) (o : out) : Prop :=
    let tsI := sch_ts (inst_sch I) in
    let tsJ := sch_ts (map_dst M) in
    let AJ := sgt_out_talg o in
    let TJ := sgt_out_tables o in
    let sortI := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                   Obj_eq_dec tsI AI in
    let sortJ := talg_sort V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                   Obj_eq_dec tsJ AJ in
    let eqI := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
                 Obj_eq_dec tsI AI in
    let eqJ := talg_equal V_eq_dec Ty_eq_dec Sym_eq_dec Att2_eq_dec Sk_eq_dec
                 Obj_eq_dec tsJ AJ in
    forall tau : Ty,
      (forall t : ttm1,
         sortI t = Some (inl tau) ->
         exists u, unit_t_term M TI TJ t = ut_ok u /\ sortJ u = Some (inl tau))
      /\ (forall (t t' : ttm1) (u u' : ttm2),
            sortI t = Some (inl tau) -> sortI t' = Some (inl tau) ->
            unit_t_term M TI TJ t = ut_ok u ->
            unit_t_term M TI TJ t' = ut_ok u' ->
            eqJ u u' -> eqI t t')
      /\ (forall (t t' : ttm1) (u u' : ttm2),
            sortI t = Some (inl tau) -> sortI t' = Some (inl tau) ->
            unit_t_term M TI TJ t = ut_ok u ->
            unit_t_term M TI TJ t' = ut_ok u' ->
            eqI t t' -> eqJ u u')
      /\ (forall u : ttm2,
            sortJ u = Some (inl tau) ->
            exists (t : ttm1) (u' : ttm2),
              sortI t = Some (inl tau)
              /\ unit_t_term M TI TJ t = ut_ok u'
              /\ eqJ u' u).

  (* F_o at the entity c is a bijection: for the image c2 of c, every
     variable name v and every type tau, translation along M from the
     observables on c of type tau (over M's source, context (v: c)) to
     those on c2 of type tau (over M's target, context (v: c2)) is
       (total)      defined, and of sort tau;
       (injective)  provably equal images come from provably equal
                    observables;
       (onto)       every observable on c2 of type tau is provably equal
                    to an image. *)
  Definition map_cartesian_at (M : mp) (c : En1) : Prop :=
    let S := map_src M in
    let T := map_dst M in
    let tr := map_trans_term (Gen := Empty_set) (Sk := Empty_set)
                V_eq_dec Fk1_eq_dec Att1_eq_dec M in
    let sortS := obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                   Obj_eq_dec En1_eq_dec S in
    let sortT := obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                   Obj_eq_dec En2_eq_dec T in
    let eqS := obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                 Obj_eq_dec En1_eq_dec S in
    let eqT := obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
                 Obj_eq_dec En2_eq_dec T in
    forall (c2 : En2) (v : V) (tau : Ty),
      map_en_img En1_eq_dec M c = Some c2 ->
      (forall t,
         sortS v c t = Some (inl tau) ->
         exists u, tr t = tr_ok u /\ sortT v c2 u = Some (inl tau))
      /\ (forall t t' u u',
            sortS v c t = Some (inl tau) -> sortS v c t' = Some (inl tau) ->
            tr t = tr_ok u -> tr t' = tr_ok u' ->
            eqT v c2 u u' -> eqS v c t t')
      /\ (forall u,
            sortT v c2 u = Some (inl tau) ->
            exists t u',
              sortS v c t = Some (inl tau)
              /\ tr t = tr_ok u'
              /\ eqT v c2 u' u).

  (* F_o is cartesian: a bijection at every entity of M's source. *)
  Definition map_cartesian (M : mp) : Prop :=
    forall c : En1, In c (sch_ens (map_src M)) -> map_cartesian_at M c.

  (* The runs on I finished: I saturated over its schema with the
     decider dI and the step limit fuelI to the tables TI, whose type
     algebra is AI; and Sigma along M of I, with the divergence options
     dv, the decider dJ and the step limit fuelJ, finished with o. *)
  Definition runs_finished (dv : diverge_opts) (dI : dec1) (dJ : dec2)
      (fuelI fuelJ : nat) (M : mp) (I : pres1) (TI : tables1)
      (AI : talg V Ty Sym Sk Att1 Obj) (o : out) : Prop :=
    saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuelI I = run_ok TI
    /\ talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch I) (inst_collage I) TI
       = ta_ok AI
    /\ sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
         Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec dv dJ fuelJ M I = sgt_ok o.

  (* The instance represented by the entity c (paper Remark
     `representableinstance`, Lean yInst at ent c): one generator g of
     entity c, no labelled nulls, no equations. *)
  Definition repr_inst (S : schema V Ty En1 Sym Fk1 Att1 Obj) (g : Gen)
      (c : En1) : pres1 :=
    Build_inst_pres S [(g, c)] [] [].

  (* For every entity c of M's source, some represented instance of c
     has finished runs for some step limits. *)
  Definition reps_finish (dv : diverge_opts) (dI : dec1) (dJ : dec2)
      (M : mp) : Prop :=
    forall c : En1, In c (sch_ens (map_src M)) ->
      exists (g : Gen) (fuelI fuelJ : nat) (TI : tables1)
             (AI : talg V Ty Sym Sk Att1 Obj) (o : out),
        runs_finished dv dI dJ fuelI fuelJ M (repr_inst (map_src M) g c)
          TI AI o.

  Context {Cls : Type}.

  (* Provable equality in M's target schema, in a context, every
     external value a constant: the relation a source equation must
     translate into (paper: F(t) ~=_{E'} F(t')). *)
  Definition target_equal (M : mp) (c : dp_ctx V Ty En2)
      (l r : sch_term V Ty Sym Fk2 Att2 Obj) : Prop :=
    vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
      Obj_eq_dec En2_eq_dec (sch_col (map_dst M)) c l r.

  (* The setting of the proposition: S and T are schemas, M a schema
     mapping S -> T (shape right, and every source equation provable in
     T after translation), S and T over the same typeside, and both
     deciders answer rightly. *)
  Definition sigma_types_setting (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V)
      (dI : dec1) (dJ : dec2) (M : mp) : Prop :=
    sch_wf java_tys obj_test (map_src M)
    /\ sch_wf java_tys obj_test (map_dst M)
    /\ map_wf java_tys obj_test fk_var M
    /\ map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         (target_equal M) M
    /\ sch_ts (map_src M) = sch_ts (map_dst M)
    /\ col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI
    /\ col_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ.

  (* Sigma along M keeps the type algebra of every instance of M's
     source whose runs finish: the canonical map is an isomorphism. *)
  Definition sigma_keeps_talg (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> obj_verdict) (dv : diverge_opts)
      (dI : dec1) (dJ : dec2) (M : mp) : Prop :=
    forall (I : pres1) (fuelI fuelJ : nat) (TI : tables1)
           (AI : talg V Ty Sym Sk Att1 Obj) (o : out),
      inst_wf java_tys obj_test I ->
      inst_sch I = map_src M ->
      runs_finished dv dI dJ fuelI fuelJ M I TI AI o ->
      unit_t_iso M I TI AI o.

End SigmaTypes.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_types_iff.v). Statements only.       *)
(* ------------------------------------------------------------------ *)

(* If: when F_o is cartesian, Sigma along M keeps the type algebra of
   every instance of M's source whose runs finish (Lean: the <- half of
   sigma_preserves_typeAlgebras_iff). No condition on runs finishing. *)
Definition sigma_types_if : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    map_cartesian V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    sigma_keeps_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test dv dI dJ M.

(* The represented step (Lean unitT_ent; paper: "Delta_!(eta_y(r)) and
   the component S_o(r) -> T_o(F r) of F_o at r agree"): for an entity c
   of M's source and the instance represented by c, when its runs
   finish, the canonical map on its type algebra is an isomorphism
   exactly when F_o is a bijection at c. *)
Definition sigma_types_repr : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (c : En1) (g : Gen) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    In c (sch_ens (map_src M)) ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv dI dJ fuelI fuelJ M (repr_inst (map_src M) g c) TI AI o ->
    (unit_t_iso V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
       Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       M (repr_inst (map_src M) g c) TI AI o
     <->
     map_cartesian_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M c).

(* Proposition 7.12 (Lean sigma_preserves_typeAlgebras_iff): when, for
   every entity c of M's source, the runs on some instance represented
   by c finish for some step limits, Sigma along M keeps the type
   algebra of every instance whose runs finish exactly when F_o is
   cartesian. *)
Definition sigma_types_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    reps_finish V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv dI dJ M ->
    (sigma_keeps_talg V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
       Obj_eq_dec java_tys obj_test dv dI dJ M
     <->
     map_cartesian V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M).
