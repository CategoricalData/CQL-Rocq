(* Piece pi-unit: the unit of Delta and Pi.
   Given a mapping M from a schema S to a schema T and an instance
   presentation J (meant to be over T), compute the transform
   J -> Pi_M(Delta_M(J)):
     - J's tables (saturation, with J's decider and the step limit) and
       J's type algebra;
     - Delta_M(J) (delta_inst.v), its presentation K and K's tables
       (saturation, with K's decider and the same step limit);
     - Pi_M(K) from K's tables, as pi_inst.v computes it: a row of
       Pi_M(K) at an entity t of T is a transform Delta_M(y(t)) -> K;
     - a generator g of J, of entity t (its first entry in J), goes to
       the row of Pi_M(K) at t equal to Delta_M(h_g), h_g: y(t) -> J
       the transform sending the one generator tt of y(t) to g
       (delta_trans.v computes Delta_M(h_g)). That row is looked up
       among pi_inst.v's listed rows of the part at t, with pi_trans.v's
       lookup (pt_find: generator rows compared key by key, free
       labelled nulls compared by K's decider, the one pi_inst.v built
       for Pi_M(K)); the first listed row that agrees is taken;
     - a labelled null s of J goes to its value: the generator inl s of
       J's type algebra, which is a labelled null of K, read as a term
       of K.
   Every step that can fail gives an error value, never a made-up
   answer: a saturation that stops (out of steps included), a type
   algebra or Delta or Pi that stops, a generator with no row, an
   entity with no part, a lookup the decider leaves undecided, no
   listed row agreeing (pus_no_match), a labelled null with no value.
   That a listed row agreeing always exists, and that only one does, is
   not claimed here.
   Not here: refusing J on the wrong schema (pi-unit-check); that the
   result is a valid transform, naturality, the triangle laws (later
   law pieces); how Pi and Delta are computed (pi-inst, delta-inst).
   Sources: paper Prop. Pidef, Lemma
   lambdaofcompanionconjoint, line 516; Lean adjPi, yIEquiv, piEquiv;
   CQL TransExpCoEvalEvalUnit, CoEvalEvalUnitTransform.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type
  Spec.base_typeside_check Spec.delta_inst Spec.delta_trans Spec.pi_repr
  Spec.pi_inst Spec.pi_trans Spec.pi_universal.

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

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (M's source); En2, Fk2, Att2 those of T (M's target); GenJ, SkJ the
   generators and labelled nulls of J; Cls the external classes.
   K = Delta_M(J) has generators delta_row En1 and labelled nulls
   talg_gen SkJ Att2 (delta_inst.v).

   pus_sat_J w        saturating J stopped (out of steps included)
   pus_talg_J w       J's type algebra could not be built
   pus_delta w        Delta_M(J) stopped (delta_inst.v's reason)
   pus_sat_K w        saturating K stopped (out of steps included)
   pus_pi w           Pi_M(K) from K's tables stopped (pi_inst.v's
                      reason)
   pus_no_row g       J's tables give no row for the generator g
   pus_no_part g t    Pi_M(K) has no part for the entity t of g
   pus_delta_trans g w      Delta_M(h_g) stopped (delta_trans.v's
                      reason)
   pus_no_gen_row g r       the image under Delta_M(h_g) of the
                      generator r of Delta_M(y(t)) has no row in K's
                      tables
   pus_no_null_img g y      Delta_M(h_g) has no image for the free
                      labelled null y of Delta_M(y(t))
   pus_lookup g w     the lookup of g's row stopped (pt_find's reason:
                      K's decider did not decide whether a listed row
                      and Delta_M(h_g) agree on a labelled null)
   pus_no_match g t   no listed row of Pi_M(K) at t agrees with
                      Delta_M(h_g)
   pus_no_sk_value s  the labelled null s of J is not a generator of
                      J's type algebra *)
Inductive pi_unit_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type) : Type :=
| pus_sat_J (w : Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
| pus_talg_J (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
| pus_delta (w : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   GenJ SkJ Obj)
| pus_sat_K (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen SkJ Att2) Obj)
| pus_pi (w : Spec.pi_inst.pi_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen SkJ Att2) Obj Cls)
| pus_no_row (g : GenJ)
| pus_no_part (g : GenJ) (t : En2)
| pus_delta_trans (g : GenJ)
    (w : Spec.delta_trans.delta_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           unit Empty_set GenJ SkJ Obj)
| pus_no_gen_row (g : GenJ) (r : Spec.delta_inst.delta_row En1)
| pus_no_null_img (g : GenJ) (y : Spec.base_talg.talg_gen Empty_set Att2)
| pus_lookup (g : GenJ)
    (w : Spec.pi_trans.pi_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           unit Empty_set (Spec.delta_inst.delta_row En1)
           (Spec.base_talg.talg_gen SkJ Att2) Obj Cls)
| pus_no_match (g : GenJ) (t : En2)
| pus_no_sk_value (s : SkJ).

(* An answer, or why there is none. *)
Inductive pi_unit_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A : Type) : Type :=
| pur_ok (a : A)
| pur_stop (why : pi_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    GenJ SkJ Obj Cls).

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* puo_tables   J's tables (saturation of J)
   puo_talg     J's type algebra
   puo_delta    Delta_M(J) (delta_inst.v); its dlo_pres is K
   puo_ktables  K's tables (saturation of K)
   puo_pi       Pi_M(K), as pi_inst.v computes it
   puo_hom      the unit, as data on J's generators and labelled nulls
                (pi_universal.v pu_hom): ph_gens sends each generator
                of J, in J's order, each once (its first entry), to a
                row (t, j) of puo_pi; ph_sks sends each labelled null
                of J, in J's order, each once (its first entry), to a
                term of K *)
Record pi_unit_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj : Type)
  : Type := mk_pi_unit_out {
  puo_tables : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj;
  puo_talg : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj;
  puo_delta : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj;
  puo_ktables : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1
                  (Spec.delta_inst.delta_row En1)
                  (Spec.base_talg.talg_gen SkJ Att2) Obj;
  puo_pi : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             (Spec.delta_inst.delta_row En1)
             (Spec.base_talg.talg_gen SkJ Att2) Obj;
  puo_hom : Spec.pi_universal.pu_hom En2 GenJ SkJ
              (Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj)
}.

(* In this file only: the type arguments of the constructors and
   fields above are left for Coq to fill in. *)
#[local] Arguments pus_sat_J {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} w.
#[local] Arguments pus_talg_J {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} w.
#[local] Arguments pus_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} w.
#[local] Arguments pus_sat_K {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} w.
#[local] Arguments pus_pi {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} w.
#[local] Arguments pus_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g.
#[local] Arguments pus_no_part {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g t.
#[local] Arguments pus_delta_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g w.
#[local] Arguments pus_no_gen_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g r.
#[local] Arguments pus_no_null_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g y.
#[local] Arguments pus_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g w.
#[local] Arguments pus_no_match {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} g t.
#[local] Arguments pus_no_sk_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls} s.
#[local] Arguments pur_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A} a.
#[local] Arguments pur_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A} why.
#[local] Arguments mk_pi_unit_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _ _ _ _ _ _.
#[local] Arguments puo_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _.
#[local] Arguments puo_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _.
#[local] Arguments puo_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _.
#[local] Arguments puo_ktables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _.
#[local] Arguments puo_pi {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _.
#[local] Arguments puo_hom {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} _.

Section PiUnit.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type.

  (* Passed on to pi_inst.v unchanged. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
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
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (pi_unit_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Empty_set Att2).
  Local Abbreviation kgen := (Spec.base_talg.talg_gen SkJ Att2).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation taJ := (Spec.base_talg.talg V Ty Sym SkJ Att2 Obj).
  Local Abbreviation ttmJ := (Spec.base_talg.talg_term V Ty Sym SkJ Att2 Obj).
  Local Abbreviation presK :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row kgen Obj).
  Local Abbreviation tabK :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 row kgen Obj).
  (* A term of K: the labelled-null images live here. *)
  Local Abbreviation tmK := (Spec.base_term.term V Ty Sym Fk1 Att1 row kgen Obj).
  Local Abbreviation dpK := (Spec.base_decide.built V Ty En1 Sym Fk1 Att1 row kgen Obj).
  Local Abbreviation decJ :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)).
  Local Abbreviation decK :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 row kgen Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 row kgen Obj)).
  Local Abbreviation decY :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)).
  Local Abbreviation outK :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 row kgen Obj).
  Local Abbreviation partK :=
    (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 row kgen Obj).
  (* Delta_M(h) for a transform h: y(t) -> J. *)
  Local Abbreviation dtr :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row ygen row kgen Obj).
  Local Abbreviation trY :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 unit Empty_set
       GenJ SkJ Obj).

  Local Abbreviation row_eq_dec := (Spec.delta_inst.delta_row_eq_dec En1_eq_dec).
  Local Abbreviation kgen_eq_dec :=
    (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition pu_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | pur_ok a => f a
    | pur_stop w => pur_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint pu_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => pur_ok []
    | a :: l' =>
        match f a with
        | pur_stop w => pur_stop w
        | pur_ok b =>
            match pu_map f l' with
            | pur_stop w => pur_stop w
            | pur_ok bs => pur_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of a generator.                                         *)
  (* ---------------------------------------------------------------- *)

  (* h_g: y(t) -> J, the transform sending the one generator tt of
     y(t) (pi_repr.v repr_pres over T, as pi_inst.v builds y(t)) to the
     generator g of J (Lean yIEquiv: a transform y(t) -> J is an element
     of J at t). *)
  Definition pu_yoneda (M : mp) (JP : presJ) (g : GenJ) (t : En2) : trY :=
    Spec.base_transform.Build_transform
      (@Spec.pi_repr.repr_pres V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
         (Spec.base_mapping.map_dst M) tt t)
      JP [(tt, Spec.base_term.t_gen g)] [].

  (* Delta_M(h_g): Delta_M(y(t)) -> K, computed by delta_trans.v from
     the tables and type algebra of y(t) (those of the part P of
     Pi_M(K) at t) and those of J. *)
  Definition pu_delta_hg (M : mp) (JP : presJ) (JT : tabJ) (JA : taJ)
      (P : partK) (g : GenJ) : run dtr :=
    let t := Spec.pi_inst.pp_en P in
    match Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            unit Empty_set GenJ SkJ Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Spec.pi_inst.pi_unit_eq_dec
            Spec.base_talg.empty_set_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
            M (pu_yoneda M JP g t) (Spec.pi_inst.pp_ytab P)
            (Spec.delta_inst.dlo_talg (Spec.pi_inst.pp_delta P)) JT JA with
    | Spec.delta_trans.dtr_stop w => pur_stop (pus_delta_trans g w)
    | Spec.delta_trans.dtr_ok DT => pur_ok (Spec.delta_trans.dto_trans DT)
    end.

  (* The wanted generator rows: for each generator r of Delta_M(y(t)),
     in the order of Delta_M(h_g), the row in K's tables of its image
     under Delta_M(h_g) (base_talg.v talg_nf, as pi_trans.v reads rows
     of the target). *)
  Definition pu_want_rows (KT : tabK) (g : GenJ) (d : dtr)
      : run (list (row * nat)) :=
    pu_map (fun p : row * tmK =>
      match Spec.base_talg.talg_nf Fk1_eq_dec row_eq_dec KT (snd p) with
      | None => pur_stop (pus_no_gen_row g (fst p))
      | Some i => pur_ok (fst p, i)
      end) (Spec.base_transform.tf_gens d).

  (* The wanted free labelled nulls: for each free labelled null y of
     the part P (pi_trans.v pt_free, P's plan order), the image of y
     under Delta_M(h_g), a term of K. *)
  Definition pu_want_nulls (P : partK) (g : GenJ) (d : dtr)
      : run (list (ygen * tmK)) :=
    pu_map (fun y : ygen =>
      match Spec.base_transform.tf_sk_img
              (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec) d y with
      | None => pur_stop (pus_no_null_img g y)
      | Some v => pur_ok (y, v)
      end) (Spec.pi_trans.pt_free P).

  (* pi_trans.v's lookup, its reason passed on: the position, counting
     from 0, of the first row of P agreeing with the wanted rows a and
     null images want. x (g's row in J) is only carried into pt_find's
     reasons. *)
  Definition pu_find (dp : dpK) (P : partK) (g : GenJ) (x : nat)
      (a : list (row * nat)) (want : list (ygen * tmK)) : run (option nat) :=
    match Spec.pi_trans.pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            unit Empty_set row kgen Obj Cls En1_eq_dec Att2_eq_dec
            dp (Spec.pi_inst.pp_en P) x a want (Spec.pi_inst.pp_elems P) 0 with
    | Spec.pi_trans.ptr_stop w => pur_stop (pus_lookup g w)
    | Spec.pi_trans.ptr_ok o => pur_ok o
    end.

  (* The image of the generator g of J whose entity in J is t (p =
     (g, t)): the row (t, j) of Pi_M(K), j the position of the first
     listed row at t agreeing with Delta_M(h_g). dp is K's decider as
     pi_inst.v built it for Pi_M(K). *)
  Definition pu_gen (dp : dpK) (M : mp) (JP : presJ) (JT : tabJ) (JA : taJ)
      (KT : tabK) (PO : outK) (p : GenJ * En2) : run (GenJ * (En2 * nat)) :=
    let g := fst p in
    let t := snd p in
    match Spec.base_saturate.sat_gen Fk2_eq_dec GenJ_eq_dec JT g with
    | None => pur_stop (pus_no_row g)
    | Some x =>
        match Spec.base_saturate.key_lookup En2_eq_dec t
                (map (fun q => (Spec.pi_inst.pp_en q, q))
                     (Spec.pi_inst.po_parts PO)) with
        | None => pur_stop (pus_no_part g t)
        | Some P =>
            pu_bind (pu_delta_hg M JP JT JA P g) (fun d =>
            pu_bind (pu_want_rows KT g d) (fun a =>
            pu_bind (pu_want_nulls P g d) (fun want =>
            pu_bind (pu_find dp P g x a want) (fun o =>
            match o with
            | None => pur_stop (pus_no_match g t)
            | Some j => pur_ok (g, (t, j))
            end))))
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of a labelled null.                                     *)
  (* ---------------------------------------------------------------- *)

  (* The image of the labelled null s of J (p = (s, its type)): its
     value in J's type algebra (base_talg.v talg_sk_value: the
     generator inl s, when it is one), read as a term of K, whose
     labelled nulls are that type algebra's generators (delta_trans.v
     dt_convert, a cast). Not a generator: stop. *)
  Definition pu_sk (JA : taJ) (p : SkJ * Ty) : run (SkJ * tmK) :=
    match Spec.base_talg.talg_sk_value Att2_eq_dec SkJ_eq_dec JA (fst p) with
    | Some v =>
        pur_ok (fst p, Spec.delta_trans.dt_convert V Ty Sym En1 Fk1 Att1
                         Att2 SkJ Obj v)
    | None => pur_stop (pus_no_sk_value (fst p))
    end.

  (* ---------------------------------------------------------------- *)
  (* The unit.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* The unit of Delta and Pi along M at J. dJ: J's decider (for
     saturating J); dK: K's decider (as pi_inst.v's dI for K); dY: the
     decider for each y(t); fuel: the one step limit (both saturations,
     and passed to pi_inst.v); size: the size bound of pi_inst.v's
     search for the nulls.
     Order: J's tables, J's type algebra, Delta_M(J) = K, K's tables,
     Pi_M(K) (pi_inst.v's pi_of_tables on K's tables: what pi_inst.v
     does on K), then the image of every generator of J (J's order,
     each once, at its first entry), then the image of every labelled
     null of J (likewise). The first step that stops is reported. *)
  Definition pi_unit (dJ : decJ) (dK : decK) (dY : decY) (fuel size : nat)
      (M : mp) (JP : presJ)
      : run (pi_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj) :=
    match Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
            dJ fuel JP with
    | Spec.base_saturate.run_stop w => pur_stop (pus_sat_J w)
    | Spec.base_saturate.run_ok JT =>
    match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
            (Spec.base_instance.inst_sch JP)
            (Spec.base_collage.inst_collage JP) JT with
    | Spec.base_talg.ta_stop w => pur_stop (pus_talg_J w)
    | Spec.base_talg.ta_ok JA =>
    match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
            Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
            GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JT JA with
    | Spec.delta_inst.dl_stop w => pur_stop (pus_delta w)
    | Spec.delta_inst.dl_ok DO =>
    let KP := Spec.delta_inst.dlo_pres DO in
    match Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec row_eq_dec
            dK fuel KP with
    | Spec.base_saturate.run_stop w => pur_stop (pus_sat_K w)
    | Spec.base_saturate.run_ok KT =>
    match Spec.pi_inst.pi_of_tables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
            row kgen Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
            Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
            Fk2_eq_dec Att2_eq_dec row_eq_dec kgen_eq_dec Obj_eq_dec
            dK dY fuel size M KP KT with
    | Spec.pi_inst.pi_fail w => pur_stop (pus_pi w)
    | Spec.pi_inst.pi_ok PO =>
        let dp := dK fuel (Spec.pi_inst.pi_dec_collage KP
                             (Spec.pi_inst.po_declared PO)) in
        pu_bind (pu_map (pu_gen dp M JP JT JA KT PO)
                   (Spec.base_saturate.first_keys GenJ_eq_dec
                      (Spec.base_instance.inst_gens JP))) (fun gs =>
        pu_bind (pu_map (pu_sk JA)
                   (Spec.base_saturate.first_keys SkJ_eq_dec
                      (Spec.base_instance.inst_sks JP))) (fun ss =>
        pur_ok (mk_pi_unit_out JT JA DO KT PO
                  (Spec.pi_universal.mk_pu_hom gs ss))))
    end end end end end.

End PiUnit.

(* In this file only: the type arguments of the definitions above are
   left for Coq to fill in. *)
#[local] Arguments pu_yoneda {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj} M JP g t.
#[local] Arguments pu_delta_hg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec M JP JT JA P g.
#[local] Arguments pu_want_rows {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  En1_eq_dec Fk1_eq_dec KT g d.
#[local] Arguments pu_want_nulls {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  Att2_eq_dec P g d.
#[local] Arguments pi_unit {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls}
  java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
  SkJ_eq_dec Obj_eq_dec dJ dK dY fuel size M JP.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_unit.v). Statements only.               *)
(* Each quantifies over: the thirteen type names, the external types,  *)
(* their test and their listing, the twelve equality tests, J's        *)
(* decider dJ, K's decider dK, the decider dY for the y(t), the step   *)
(* limit, the size bound, the mapping M and the presentation JP of J,  *)
(* and assumes the typesides of M's source and target well formed      *)
(* (base_typeside_check.v ts_wf).                                      *)
(* ------------------------------------------------------------------ *)

(* What a finished run's parts are: J's tables and type algebra,
   Delta_M(J) = K, K's tables, and Pi_M(K) as pi_inst.v computes it;
   the unit has one image for each generator of J and for each labelled
   null of J, in J's order, each once (its first entry). *)
Definition pi_unit_parts : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (o : pi_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_unit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec dJ dK dY fuel size M JP = pur_ok o ->
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
         dJ fuel JP = Spec.base_saturate.run_ok (puo_tables o)
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
         (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) (puo_tables o)
       = Spec.base_talg.ta_ok (puo_talg o)
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
         Obj_eq_dec M (puo_tables o) (puo_talg o) = Spec.delta_inst.dl_ok (puo_delta o)
    /\ Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) dK fuel
         (Spec.delta_inst.dlo_pres (puo_delta o)) = Spec.base_saturate.run_ok (puo_ktables o)
    /\ Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
         dK dY fuel size M (Spec.delta_inst.dlo_pres (puo_delta o))
       = Spec.pi_inst.pi_ok (puo_pi o)
    /\ map fst (Spec.pi_universal.ph_gens (puo_hom o))
       = map fst (Spec.base_saturate.first_keys GenJ_eq_dec
                    (Spec.base_instance.inst_gens JP))
    /\ map fst (Spec.pi_universal.ph_sks (puo_hom o))
       = map fst (Spec.base_saturate.first_keys SkJ_eq_dec
                    (Spec.base_instance.inst_sks JP)).

(* The image of a generator. In a finished run, a generator g of J with
   entity t (its first entry) goes to the row (t, j) of Pi_M(K), where,
   with x g's row in J's tables, P the part of Pi_M(K) at t, d =
   Delta_M(h_g), a the wanted generator rows and want the wanted free
   labelled-null images (pu_want_rows, pu_want_nulls):
     - row j of P (beta) agrees with them: the same rows, key by key
       and as many (pi_trans.v pt_assign_agree), and on each free
       labelled null an image that K's decider (as pi_inst.v built it
       for Pi_M(K)) says equals the wanted one (pi_trans.v
       pt_nulls_agree);
     - no earlier row of P agrees with them. *)
Definition pi_unit_gen_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (o : pi_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj)
         (g : GenJ) (t : En2),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_unit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec dJ dK dY fuel size M JP = pur_ok o ->
    In (g, t) (Spec.base_saturate.first_keys GenJ_eq_dec
                 (Spec.base_instance.inst_gens JP)) ->
    exists x P d a want j beta,
    Spec.base_saturate.sat_gen Fk2_eq_dec GenJ_eq_dec (puo_tables o) g = Some x
    /\ Spec.base_saturate.key_lookup En2_eq_dec t
         (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts (puo_pi o))) = Some P
    /\ pu_delta_hg (Cls := Cls) V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
         SkJ_eq_dec Obj_eq_dec M JP (puo_tables o) (puo_talg o) P g = pur_ok d
    /\ @pu_want_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
         En1_eq_dec Fk1_eq_dec (puo_ktables o) g d = pur_ok a
    /\ @pu_want_nulls V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
         Att2_eq_dec P g d = pur_ok want
    /\ Spec.base_saturate.key_lookup GenJ_eq_dec g
         (Spec.pi_universal.ph_gens (puo_hom o)) = Some (t, j)
    /\ nth_error (Spec.pi_inst.pp_elems P) j = Some beta
    /\ Spec.pi_trans.pt_assign_agree En1 En1_eq_dec a (Spec.pi_inst.pe_assign beta)
       = true
    /\ Spec.pi_trans.pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj Cls
         Att2_eq_dec (dK fuel (Spec.pi_inst.pi_dec_collage (Spec.delta_inst.dlo_pres (puo_delta o))
                     (Spec.pi_inst.po_declared (puo_pi o))))
         t x beta want = Spec.pi_trans.ptr_ok true
    /\ (forall j' beta', j' < j ->
          nth_error (Spec.pi_inst.pp_elems P) j' = Some beta' ->
          Spec.pi_trans.pt_assign_agree En1 En1_eq_dec a
            (Spec.pi_inst.pe_assign beta') = false
          \/ Spec.pi_trans.pt_nulls_agree V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj Cls
               Att2_eq_dec (dK fuel (Spec.pi_inst.pi_dec_collage (Spec.delta_inst.dlo_pres (puo_delta o))
                     (Spec.pi_inst.po_declared (puo_pi o))))
               t x beta' want = Spec.pi_trans.ptr_ok false).

(* The image of a labelled null. In a finished run, a labelled null s
   of J (its first entry) has the value inl s in J's type algebra, and
   goes to that value read as a labelled null of K. *)
Definition pi_unit_sk_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (o : pi_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj)
         (s : SkJ) (ty : Ty),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_unit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec dJ dK dY fuel size M JP = pur_ok o ->
    In (s, ty) (Spec.base_saturate.first_keys SkJ_eq_dec
                  (Spec.base_instance.inst_sks JP)) ->
    Spec.base_talg.talg_sk_value Att2_eq_dec SkJ_eq_dec (puo_talg o) s
      = Some (Spec.base_term.t_sk (inl s))
    /\ Spec.base_saturate.key_lookup SkJ_eq_dec s
         (Spec.pi_universal.ph_sks (puo_hom o))
       = Some (Spec.base_term.t_sk
                 (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk1) (Att := Att1)
                 (Gen := Spec.delta_inst.delta_row En1) (Obj := Obj)
                 (inl s)).

(* No row is made up. When the unit stops with pus_no_match g t, every
   step before the lookup finished, g is a generator of J with entity t
   (its first entry), and pi_trans.v's lookup, with the wanted rows and
   labelled-null images of Delta_M(h_g), went through every listed row
   of Pi_M(K) at t and found none agreeing. *)
Definition pi_unit_no_match_reason : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (g : GenJ) (t : En2),
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)) ->
    Spec.base_typeside_check.ts_wf java_tys obj_test
      (Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)) ->
    pi_unit java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec dJ dK dY fuel size M JP = pur_stop (pus_no_match g t) ->
    exists JT JA DO KT PO x P d a want,
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
         dJ fuel JP = Spec.base_saturate.run_ok JT
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
         (Spec.base_instance.inst_sch JP) (Spec.base_collage.inst_collage JP) JT
       = Spec.base_talg.ta_ok JA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
         GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
         Obj_eq_dec M JT JA = Spec.delta_inst.dl_ok DO
    /\ Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec) dK fuel
         (Spec.delta_inst.dlo_pres DO) = Spec.base_saturate.run_ok KT
    /\ Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec) Obj_eq_dec
         dK dY fuel size M (Spec.delta_inst.dlo_pres DO)
       = Spec.pi_inst.pi_ok PO
    /\ In (g, t) (Spec.base_saturate.first_keys GenJ_eq_dec
                    (Spec.base_instance.inst_gens JP))
    /\ Spec.base_saturate.sat_gen Fk2_eq_dec GenJ_eq_dec JT g = Some x
    /\ Spec.base_saturate.key_lookup En2_eq_dec t
         (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts PO)) = Some P
    /\ pu_delta_hg (Cls := Cls) V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
         SkJ_eq_dec Obj_eq_dec M JP JT JA P g = pur_ok d
    /\ @pu_want_rows V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
         En1_eq_dec Fk1_eq_dec KT g d = pur_ok a
    /\ @pu_want_nulls V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls
         Att2_eq_dec P g d = pur_ok want
    /\ Spec.pi_trans.pt_find V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 unit Empty_set
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen SkJ Att2) Obj Cls
         En1_eq_dec Att2_eq_dec (dK fuel (Spec.pi_inst.pi_dec_collage (Spec.delta_inst.dlo_pres DO)
                     (Spec.pi_inst.po_declared PO)))
         t x a want (Spec.pi_inst.pp_elems P) 0 = Spec.pi_trans.ptr_ok None.
