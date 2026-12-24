(* Piece pi-repr: the representable instance y(en) of an entity en.
   y(en) is the free instance on one generator of entity en
   (paper Example `ex:representable_instance`: y(s) = Fr(x:s); Lean
   `freeInst_single_iso`; CQL: the per-entity instance of
   QueryExpDeltaCoEval, generator "v" of entity en2, no instance
   equations of its own).
   Two parts:
     - the presentation: schema S, the one generator g of entity en,
       no labelled nulls, no equations;
     - its tables: saturation of that presentation (base_saturate.v).
   The work either gives the tables or stops and says why: en is not an
   entity of S, or saturation stopped (its reason passed on unchanged:
   steps ran out, the decider refused or did not decide,...). It never
   gives tables saturation has not finished.
   Entities only: a representable at a type is not built here.
   Not here: the divergence pre-check (base-diverge-guard); the type
   algebra of y(en) (base-talg); Delta of y(en) and Pi (delta-inst,
   pi-inst).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_collage Spec.base_saturate.

Set Warnings "-register-all".

#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

Section Repr.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  (* Entities, foreign keys and generators are compared, as in
     base_saturate.v. *)
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.

  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation sch := (schema V Ty En Sym Fk Att Obj).
  Local Abbreviation pres := (inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation stop := (sat_stop V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tables := (sat_tables V Ty En Sym Fk Att Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* The presentation.                                                 *)
  (* ---------------------------------------------------------------- *)

  (* y(en) as a presentation over S: one generator g of entity en, no
     labelled nulls, no equations (paper: Fr(x:s), the context (x:s)
     and E_Gamma empty; Lean: AlgPresentation.free [s]; CQL: a copy of
     the schema's collage with gens().put(v, en2)). *)
  Definition repr_pres (S : sch) (g : Gen) (en : En) : pres :=
    Build_inst_pres S [(g, en)] [] [].

  (* ---------------------------------------------------------------- *)
  (* The tables.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* Why there are no tables.
       rs_not_entity en   en is not an entity of S: y is built only at
                          the entities of S (CQL: for en2 in dst.ens)
       rs_sat why         saturation stopped, with its reason *)
  Inductive repr_stop : Type :=
  | rs_not_entity (en : En)
  | rs_sat (why : stop).

  (* The answer: the tables, or why there are none. *)
  Inductive repr_run : Type :=
  | rr_ok (T : tables)
  | rr_stop (why : repr_stop).

  (* The tables of y(en): saturation of repr_pres S g en with the
     decider d and the step limit fuel (CQL: new InitialAlgebra(ops,
     F0.dst, col,...) on the collage with the generator added). *)
  Definition repr_tables
      (d : decider V Ty En Sym Fk Att Gen Sk Obj col)
      (fuel : nat) (S : sch) (g : Gen) (en : En) : repr_run :=
    if in_dec En_eq_dec en (sch_ens S) then
      match saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel
                          (repr_pres S g en) with
      | run_ok T => rr_ok T
      | run_stop w => rr_stop (rs_sat w)
      end
    else rr_stop (rs_not_entity en).

  (* ---------------------------------------------------------------- *)
  (* Paths of foreign keys out of en: the terms of entity sort in the  *)
  (* context (x: en).  Used to state what the rows of y(en) are.      *)
  (* ---------------------------------------------------------------- *)

  (* The path p = [k1;...; kn] applied to t: kn(...(k1(t))), CQL's
     t.k1.....kn. *)
  Definition fk_path (p : list Fk) (t : tm) : tm :=
    fold_left (fun u k => t_fk k u) p t.

  (* The entity where p ends when it starts at en, each foreign key read
     from S (its first entry); None when some foreign key of p is not a
     foreign key of S or does not start where the path has got to. *)
  Fixpoint fk_path_end (S : sch) (en : En) (p : list Fk) : option En :=
    match p with
    | [] => Some en
    | k :: p' =>
        match key_lookup Fk_eq_dec k (sch_fks S) with
        | Some (src, tgt) =>
            if En_eq_dec src en then fk_path_end S tgt p' else None
        | None => None
        end
    end.

  (* Following p in the tables from row x: sat_fk one foreign key at a
     time; None when some step has no entry. *)
  Fixpoint follow_fks (T : tables) (x : nat) (p : list Fk) : option nat :=
    match p with
    | [] => Some x
    | k :: p' =>
        match sat_fk Fk_eq_dec T k x with
        | Some y => follow_fks T y p'
        | None => None
        end
    end.

End Repr.

Arguments repr_pres {V Ty En Sym Fk Att Gen Sk Obj} S g en.
Arguments repr_stop V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments rs_not_entity {V Ty En Sym Fk Att Gen Sk Obj} en.
Arguments rs_sat {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments repr_run V Ty En Sym Fk Att Gen Sk Obj : clear implicits.
Arguments rr_ok {V Ty En Sym Fk Att Gen Sk Obj} T.
Arguments rr_stop {V Ty En Sym Fk Att Gen Sk Obj} why.
Arguments repr_tables {V Ty En Sym Fk Att Gen Sk Obj} En_eq_dec Fk_eq_dec
  Gen_eq_dec d fuel S g en.
Arguments fk_path {V Ty Sym Fk Att Gen Sk Obj} p t.
Arguments fk_path_end {V Ty En Sym Fk Att Obj} En_eq_dec Fk_eq_dec S en p.
Arguments follow_fks {V Ty En Sym Fk Att Gen Sk Obj} Fk_eq_dec T x p.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_repr.v). Statements only.               *)
(* ------------------------------------------------------------------ *)

(* Not an entity of S: no tables, and the answer says so. *)
Definition repr_not_entity_refused : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En),
    ~ In en (sch_ens S) ->
    repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en
    = rr_stop (rs_not_entity en).

(* When saturation stops, y(en) stops with the same reason. *)
Definition repr_sat_stop_passed : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En) (w : sat_stop V Ty En Sym Fk Att Gen Sk Obj),
    In en (sch_ens S) ->
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (repr_pres S g en)
    = run_stop w ->
    repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en
    = rr_stop (rs_sat w).

(* Tables are given only when en is an entity of S and saturation of
   the presentation finished with exactly these tables. *)
Definition repr_ok_is_saturation : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj),
    repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok T ->
    In en (sch_ens S) /\
    saturate_inst En_eq_dec Fk_eq_dec Gen_eq_dec d fuel (repr_pres S g en)
    = run_ok T.

(* The generator has a row, of entity en. *)
Definition repr_gen_has_row : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj),
    repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok T ->
    exists x tg,
      sat_gen Fk_eq_dec Gen_eq_dec T g = Some x /\
      In (x, (en, tg)) (sat_rows T).

(* Every row of y(en) is a term in the context (x: en): its
   representative is a path of foreign keys of S, starting at en and
   ending at the row's entity, applied to the generator. *)
Definition repr_rows_are_paths : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (x : nat) (e : En) (t : term V Ty Sym Fk Att Gen Sk Obj),
    repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok T ->
    In (x, (e, t)) (sat_rows T) ->
    exists p : list Fk,
      t = fk_path p (t_gen g) /\
      fk_path_end En_eq_dec Fk_eq_dec S en p = Some e.

(* Every path of foreign keys of S out of en can be followed in the
   tables from the generator's row, and ends at a row of the path's
   last entity. *)
Definition repr_paths_have_rows : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (d : decider V Ty En Sym Fk Att Gen Sk Obj
                      (collage V Ty En Sym Fk Att Gen Sk Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (g : Gen) (en : En) (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (p : list Fk) (e : En),
    repr_tables En_eq_dec Fk_eq_dec Gen_eq_dec d fuel S g en = rr_ok T ->
    fk_path_end En_eq_dec Fk_eq_dec S en p = Some e ->
    exists x y ty,
      sat_gen Fk_eq_dec Gen_eq_dec T g = Some x /\
      follow_fks Fk_eq_dec T x p = Some y /\
      In (y, (e, ty)) (sat_rows T).
