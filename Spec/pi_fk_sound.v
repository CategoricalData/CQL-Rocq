(* Status: NOT PROVED, SUPERSEDED. This is the statement under the
   narrow reading of literals. The proved statement, under the wide
   reading, is Spec/pi_fk_sound_wide.v. *)

(* Piece pi-fk-sound: Pi's foreign-key and attribute tables respect T's
   equations (evaluation soundness).
   For a mapping M: S -> T and an instance I on S, pi_inst.v computes
   Pi_M(I) as tables: its rows (t, j) at an entity t of T (each a
   transform Delta_M(y(t)) -> I), its foreign-key table po_fks and its
   attribute table po_atts (values are terms of I). In the paper
   Pi_M(I) is a right Kan extension, a functor on T's collage, so T's
   equations hold in it by construction; the action on a foreign key
   is precomposition (paper Prop. 7.3; Lean piE_map). The tables of
   pi_inst.v are computed by precomposition followed by a search for
   the matching row, so that they satisfy T's equations is a fact to
   prove. This file states it.

   For every row (t, j) of Pi_M(I) and every equation
       forall (x: t). lhs = rhs
   of T: evaluating both sides with x bound to the row (t, j), reading
   foreign keys from po_fks and attributes from po_atts, gives
     - the same row, when the equation is a path equation (both sides
       entity-sorted);
     - values provably equal in I, when it is an observation equation
       (both sides type-sorted).
   "Row of Pi_M(I)", "provably equal in I" and "the same value" are the
   readings of pi_universal.v (pu_row, pu_eqI, pu_val_same); the
   hypotheses are pi_universal.v's setting pu_setting_pi, plus NoDup
   on the entity lists of S and of T.

   Not here: the definitions (pi-inst); that the row search finds every
   transform (pi-inst-complete); the sorts of Pi's values (pi-types);
   the use of this fact for the equations of an instance J on T
   (pi-universal).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.pi_universal Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_decide Spec.base_collage
  Spec.base_term_type Spec.pi_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section PiFkSound.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (M's source);
     En2, Fk2, Att2 those of T (M's target); Gen, Sk the generators and
     labelled nulls of I (on S). *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.

  (* The reasons of pi_universal.v's evaluator, for terms of T with no
     generators and no labelled nulls (schema terms of T). *)
  Local Abbreviation run A :=
    (Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 Empty_set Empty_set Obj A).
  Local Abbreviation tmT := (Spec.base_schema.sch_term V Ty Sym Fk2 Att2 Obj).
  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation val := (Spec.pi_universal.pu_val En2 tmI).

  (* ---------------------------------------------------------------- *)
  (* Evaluating a side of an equation of T at a row of Pi_M(I).        *)
  (* ---------------------------------------------------------------- *)

  (* The value of the schema term u of T in Pi_M(I) (answer o), its
     variable x standing for the row r. Read as pi_universal.v's
     pu_eval reads a term of J, with the variable x in the place of a
     generator:
       the variable x: the row r; any other variable: an error;
       a foreign key: the row po_fks gives at the row of its argument;
       an attribute: the value po_atts gives at the row of its argument;
       a typeside symbol: the symbol applied to the values of its
       arguments; an external value: itself.
     A schema term has no generators and no labelled nulls (Empty_set).
     Every lookup that finds nothing is an error value. *)
  Fixpoint pfs_eval (o : out) (x : V) (r : En2 * nat) (u : tmT) {struct u}
      : run val :=
    match u with
    | t_var v =>
        if V_eq_dec v x then Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r) else Spec.pi_universal.pu_fail (Spec.pi_universal.pus_variable v)
    | t_obj c ty => Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (t_obj c ty))
    | t_gen g => match g return run val with end
    | t_sk s => match s return run val with end
    | t_fk fk a =>
        match pfs_eval o x r a with
        | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
        | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm _) => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_row a)
        | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r0) =>
            match Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0
                    (Spec.pi_inst.po_fks o) with
            | None => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_no_fk r0 fk)
            | Some l =>
                match Spec.base_saturate.key_lookup Fk2_eq_dec fk l with
                | Some r' => Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r')
                | None => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_no_fk r0 fk)
                end
            end
        end
    | t_att att a =>
        match pfs_eval o x r a with
        | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
        | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm _) => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_row a)
        | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row r0) =>
            match Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec) r0
                    (Spec.pi_inst.po_atts o) with
            | None => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_no_att r0 att)
            | Some l =>
                match Spec.base_saturate.key_lookup Att2_eq_dec att l with
                | Some w => Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm w)
                | None => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_no_att r0 att)
                end
            end
        end
    | t_sym f args =>
        let fix go (ts : list tmT) : run (list tmI) :=
          match ts with
          | [] => Spec.pi_universal.pu_ok []
          | a :: as' =>
              match pfs_eval o x r a with
              | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
              | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row _) => Spec.pi_universal.pu_fail (Spec.pi_universal.pus_not_value a)
              | Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm a') =>
                  match go as' with
                  | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
                  | Spec.pi_universal.pu_ok as'' => Spec.pi_universal.pu_ok (a' :: as'')
                  end
              end
          end in
        match go args with
        | Spec.pi_universal.pu_fail w => Spec.pi_universal.pu_fail w
        | Spec.pi_universal.pu_ok args' => Spec.pi_universal.pu_ok (Spec.pi_universal.pv_tm (t_sym f args'))
        end
    end.

End PiFkSound.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_fk_sound.v). Statement only.            *)
(* ------------------------------------------------------------------ *)

(* In pi_universal.v's setting (S, T and M well formed over one
   typeside, M respecting S's equations, I a well-formed instance on
   M's source schema, the deciders dI and dY answering rightly, and
   Pi_M(I) finished with answer o), with no entity listed twice in S
   or in T (CQL holds a schema's entities as a set; the lists here are
   read by first match and cannot tell repeated copies apart): for every row (t, j) of Pi_M(I) and
   every equation  forall (x: t). lhs = rhs  of T, both sides evaluate
   at (t, j) (x standing for the row) and give the same value: the same
   row for a path equation, provably equal terms of I for an
   observation equation. *)
Definition pi_fk_sound : Prop :=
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
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (e : Spec.base_schema.sch_eq V Ty En2 Sym Fk2 Att2 Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha ->
    In e (Spec.base_schema.sch_eqs (Spec.base_mapping.map_dst M)) ->
    Spec.base_schema.sch_eq_en e = t ->
    exists a b,
      pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
        (Spec.base_schema.sch_eq_var e) (t, j)
        (Spec.base_schema.sch_eq_lhs e) = Spec.pi_universal.pu_ok a
      /\ pfs_eval V_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec o
           (Spec.base_schema.sch_eq_var e) (t, j)
           (Spec.base_schema.sch_eq_rhs e) = Spec.pi_universal.pu_ok b
      /\ Spec.pi_universal.pu_val_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
           IP o a b.
