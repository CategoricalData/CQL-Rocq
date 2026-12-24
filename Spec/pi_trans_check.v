(* Piece pi-trans-check: Pi on transforms refuses the wrong schema or a
   non-transform.
   Given a mapping M (CQL: F) and a transform h: I1 -> I2 (CQL: t),
   `pi F t` is refused in three places, all modelled, in CQL's order:
     1. at typing (TransExpPi.type, CqlTyping.eq):
          if (!G.eq(x.first.type(G), F.type(G).first)) throw
          "In " + this + ", mapping domain is " + F.type(G).first
          + " but transform domain schema is " + x.first.type(G)
        x = t.type(G); x.first is h's source instance expression and
        x.first.type(G) the schema expression it is written over. G.eq
        resolves both and compares them as written (SchExpRaw.equals):
        the Spec.base_transform_shape.sch_xp / sch_xp_sameb,
        passed in beside M and h (our schema record keeps no written
        form).
     2. at evaluation (EvalTransform constructor, its first statement):
          if (!h.src().schema().equals(q.src)) throw
          "Source of query is " + q.src + " but transform is on "
          + h.src().schema()
        q is the query QueryExpDeltaCoEval builds from F, whose src is
        F's source schema (F0.src): here map_src M. The two schema
        values are compared as CQL's Schema.equals compares them, with
        the Spec.sigma_trans_check.schema_equals /
        schema_equalsb.
     3. after Pi_M(h) is built (EvalTransform constructor, its last
        statement, validate(false)): the built Pi_M(h) must be a
        transform Pi_M(I1) -> Pi_M(I2). Our Pi_M(I1) and Pi_M(I2) are
        tables (pi_inst.v gives no presentation), so this check is
        stated on the output of the Spec.pi_trans.pi_trans, and
        the parts of I1 and I2 CQL reads through their algebras are
        computed here from I1 and I2 with the definitions:
        saturation (Spec.base_saturate.saturate_inst, with the decider
        and step limit pi_trans.v uses), I1's type algebra
        (Spec.base_talg.talg_of, talg_reduction = 0), the translation
        into the type algebra (Spec.base_talg.trans_x, CQL intoY), and
        h on terms (Spec.base_transform.tf_apply, CQL trans). In CQL's
        order:
          a. every row of Pi_M(I1) has an image, a row at the same
             entity (validate's generator loop);
          b. every generator y of I1's type algebra (a labelled null of
             Pi_M(I1)) has an image: y read back as a term of I1
             (Algebra.reprT), h applied, translated into I2's type
             algebra (EvalTransform's sks; validate's labelled null
             loop);
          c. every equation of Pi_M(I1), in Instance.eqs's order, is
             listed and carried over along Pi_M(h): row by row, its
             foreign key equations  f(x) = z, then its attribute
             equations  x.a = u  (u the value of a at x: the term of I1
             pi_inst.v stores, translated into I1's type algebra); then
             the equations of I1's type algebra; a generator y in u or
             in a type algebra equation is replaced by its image (b);
          d. every carried-over equation holds in Pi_M(I2): a foreign
             key equation by the rows of Pi_M(I2); an attribute or type
             algebra equation by I2's decider, the one pi_trans.v uses
             for Pi_M(I2), both sides read back as terms of I2
             (EvalInstance.eq); "Source instance equation... which is
             not provable in the target instance".
        The first complaint met is returned.
   Not modelled: CQL's sort checks in validate (the sort of an image,
   "has two different types", "Cannot equate terms at different
   type"); external functions (js.reduce, the identity when no Java
   type is declared); talg_reduction > 0.
   Also here: pi_trans_checked, which runs checks 1 and 2, then
   pi_trans, then check 3 on pi_trans's answer.
   Not here: the construction (pi-trans); Pi on instances and its own
   check (pi-inst, pi-check); the check of h itself (base-transform-shape,
   base-transform-check); resolving names; how things are printed.*)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_transform Spec.base_term_type Spec.base_transform_shape
  Spec.base_talg Spec.pi_inst Spec.pi_trans Spec.sigma_trans_check.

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
(* Answers.                                                            *)
(* ------------------------------------------------------------------ *)

(* Checks 1 and 2. Type arguments: TE IM OK OV NM RT those of a schema
   expression as written (Spec.base_transform_shape.sch_xp); V Ty En1
   Sym Fk1 Att1 Obj those of M's source schema, which is also the kind
   of schema h's instances are given over.

   ptc_ok                     accepted
   ptc_wrong_written dom has  at typing: the mapping's domain schema
                              expression dom and the schema expression
                              has of h's source instance differ (CQL:
                              "mapping domain is dom but transform
                              domain schema is has")
   ptc_wrong_value src on     at evaluation: M's source schema src (the
                              query's source) and the schema on of h's
                              source instance differ (CQL: "Source of
                              query is src but transform is on on") *)
Inductive pi_trans_check_result
    (TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj : Type) : Type :=
| ptc_ok
| ptc_wrong_written
    (dom has : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| ptc_wrong_value
    (src on : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj).

Arguments ptc_ok {TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj}.
Arguments ptc_wrong_written {TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj}
  dom has.
Arguments ptc_wrong_value {TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj}
  src on.

(* Check 3. Type arguments, used by everything below: V Ty Sym the
   typeside's; En1 Fk1 Att1 those of M's source schema (I1's and I2's
   schema); En2 Fk2 Att2 those of M's target schema (Pi_M(I1)'s and
   Pi_M(I2)'s); Gen1 Sk1 I1's generators and labelled nulls; Gen2 Sk2
   I2's; Obj external values.
   A row of Pi_M(I1) or Pi_M(I2) is (t, j): entity t of M's target
   schema, the j-th row of that part, from 0 (pi_inst.v).

   An equation of Pi_M(I1) that is carried over to I2's decider:
     pse_att t j a v   x.a = (the value of a at x), x = (t, j), v the
                       value as pi_inst.v stores it, a term of I1
     pse_talg l r      the equation l = r of I1's type algebra *)
Inductive ptv_src_eq
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| pse_att (t : En2) (j : nat) (a : Att2)
    (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj)
| pse_talg (l r : Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj).

Arguments pse_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j a v.
Arguments pse_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  l r.

(* Why a term of a type algebra could not be read back as a term of its
   instance (CQL: Algebra.reprT throws, or repr gives null).
     pbs_variable x   the term holds the variable x
     pbs_no_repr x    the generator x.att names row x, which has no
                      representative *)
Inductive ptv_back_stop (V : Type) : Type :=
| pbs_variable (x : V)
| pbs_no_repr (x : nat).

Arguments pbs_variable {V} x.
Arguments pbs_no_repr {V} x.

(* Check 3: why the built Pi_M(h) is not a transform.
   Building what CQL reads through the algebras of I1 and I2:
     pve_src_sat w        saturating I1 stopped with w
     pve_src_talg w       I1's type algebra could not be built (w)
     pve_dst_sat w        saturating I2 stopped with w
   a. rows:
     pve_no_image t j     row (t, j) of Pi_M(I1) has no image
     pve_wrong_entity t j t2 j2   its image (t2, j2) is at another entity
   b. labelled nulls of Pi_M(I1), i.e. generators y of I1's type
      algebra (also met in c, for a generator in an equation):
     pve_sk_no_repr y x   y is x.att and row x of I1 has no
                          representative
     pve_sk_no_trans y m  h has no image for m, a generator or labelled
                          null of y read back
     pve_sk_no_into y w   h applied to y read back could not be
                          translated into I2's type algebra (w)
   c. listing and carrying over the equations of Pi_M(I1):
     pve_src_no_fks t j   row (t, j) has no entry in Pi_M(I1)'s foreign
                          key table
     pve_src_no_atts t j  row (t, j) has no entry in Pi_M(I1)'s
                          attribute table
     pve_fk_no_image t j f t' k   f sends (t, j) to (t', k), which has
                          no image
     pve_att_no_into t j a v w    the value v of a at (t, j) could not
                          be translated into I1's type algebra (w)
     pve_variable e x     reading the equation e of Pi_M(I1) back (CQL:
                          Pi_M(I1)'s reprT) met the variable x
   d. checking the carried-over equations in Pi_M(I2):
     pve_fk_no_value t j f t2 j2  the image (t2, j2) of (t, j) has no
                          value for f in Pi_M(I2)
     pve_fk_differs t j f want got  f at the image of (t, j) is got,
                          the image of f at (t, j) is want, want <> got
     pve_att_no_value t j a t2 j2  the image (t2, j2) of (t, j) has no
                          value for a in Pi_M(I2)
     pve_att_dst_no_into t j a w why  the value w of a at the image of
                          (t, j), a term of I2, could not be translated
                          into I2's type algebra (why)
     pve_back e s         a side of the carried-over e could not be read
                          back as a term of I2 (s)
     pve_not_provable e lhs rhs   e carried over is lhs = rhs (terms of
                          I2), and I2's decider answers "not equal"
     pve_undecided e lhs rhs why  the same, and I2's decider did not
                          decide (or was refused when built) *)
Inductive pi_trans_valid_error
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| pve_src_sat
    (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
| pve_src_talg
    (w : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
| pve_dst_sat
    (w : Spec.base_saturate.sat_stop V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
| pve_no_image (t : En2) (j : nat)
| pve_wrong_entity (t : En2) (j : nat) (t2 : En2) (j2 : nat)
| pve_sk_no_repr (y : Spec.base_talg.talg_gen Sk1 Att1) (x : nat)
| pve_sk_no_trans (y : Spec.base_talg.talg_gen Sk1 Att1)
    (m : Spec.base_transform.tf_missing Gen1 Sk1)
| pve_sk_no_into (y : Spec.base_talg.talg_gen Sk1 Att1)
    (w : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
| pve_src_no_fks (t : En2) (j : nat)
| pve_src_no_atts (t : En2) (j : nat)
| pve_fk_no_image (t : En2) (j : nat) (f : Fk2) (t' : En2) (k : nat)
| pve_att_no_into (t : En2) (j : nat) (a : Att2)
    (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj)
    (w : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)
| pve_variable
    (e : ptv_src_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (x : V)
| pve_fk_no_value (t : En2) (j : nat) (f : Fk2) (t2 : En2) (j2 : nat)
| pve_fk_differs (t : En2) (j : nat) (f : Fk2) (want got : En2 * nat)
| pve_att_no_value (t : En2) (j : nat) (a : Att2) (t2 : En2) (j2 : nat)
| pve_att_dst_no_into (t : En2) (j : nat) (a : Att2)
    (w : Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj)
    (why : Spec.base_talg.talg_stop V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
| pve_back
    (e : ptv_src_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (s : ptv_back_stop V)
| pve_not_provable
    (e : ptv_src_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (lhs rhs : Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj)
| pve_undecided
    (e : ptv_src_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (lhs rhs : Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj)
    (why : Spec.base_decide.decide_reason).

Arguments pve_src_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments pve_src_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments pve_dst_sat {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments pve_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} t j.
Arguments pve_wrong_entity {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j t2 j2.
Arguments pve_sk_no_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  y x.
Arguments pve_sk_no_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  y m.
Arguments pve_sk_no_into {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  y w.
Arguments pve_src_no_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j.
Arguments pve_src_no_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j.
Arguments pve_fk_no_image {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j f t' k.
Arguments pve_att_no_into {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j a v w.
Arguments pve_variable {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  e x.
Arguments pve_fk_no_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j f t2 j2.
Arguments pve_fk_differs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j f want got.
Arguments pve_att_no_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j a t2 j2.
Arguments pve_att_dst_no_into {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j a w why.
Arguments pve_back {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} e s.
Arguments pve_not_provable {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  e lhs rhs.
Arguments pve_undecided {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  e lhs rhs why.

(* The answer of check 3. *)
Inductive pi_trans_valid_result
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| ptv_ok
| ptv_bad (e : pi_trans_valid_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Gen2 Sk2 Obj).

Arguments ptv_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_bad {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} e.

(* An equation of Pi_M(I1) carried over along Pi_M(h), ready to be
   checked in Pi_M(I2).
     pte_fk t j f y want     f(x) = z, x = (t, j): f at the image y of x
                             must be the image want of z
     pte_att t j a v y r     x.a = (value v of a at x): the value of a
                             at the image y of x must equal r, the value
                             of a at x with every generator of I1's type
                             algebra replaced by its image, a term of
                             I2's type algebra
     pte_talg l r l' r'      the equation l = r of I1's type algebra,
                             with every generator replaced by its image:
                             l' = r' *)
Inductive ptv_teq
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| pte_fk (t : En2) (j : nat) (f : Fk2) (y want : En2 * nat)
| pte_att (t : En2) (j : nat) (a : Att2)
    (v : Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj) (y : En2 * nat)
    (r : Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj)
| pte_talg (l r : Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj)
    (l' r' : Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj).

Arguments pte_fk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j f y want.
Arguments pte_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  t j a v y r.
Arguments pte_talg {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  l r l' r'.

(* Pi on a transform with all three checks.
   ptk_ok o                 accepted; pi_trans finished with o, and o
                            passed check 3
   ptk_wrong_written d x    refused at typing (as ptc_wrong_written)
   ptk_wrong_value s x      refused at evaluation (as ptc_wrong_value)
   ptk_stop w               checks 1 and 2 passed, and pi_trans stopped
                            with w (Spec.pi_trans.pi_trans_stop)
   ptk_not_transform o e    pi_trans finished with o, and check 3
                            refused o for e *)
Inductive pi_trans_checked_result
    (TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
     Gen1 Sk1 Gen2 Sk2 Obj Cls : Type) : Type :=
| ptk_ok
    (o : Spec.pi_trans.pi_trans_out
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
| ptk_wrong_written
    (dom has : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
| ptk_wrong_value
    (src on : Spec.base_schema.schema V Ty En1 Sym Fk1 Att1 Obj)
| ptk_stop
    (w : Spec.pi_trans.pi_trans_stop
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls)
| ptk_not_transform
    (o : Spec.pi_trans.pi_trans_out
           V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
    (e : pi_trans_valid_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           Gen1 Sk1 Gen2 Sk2 Obj).

Arguments ptk_ok {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Cls} o.
Arguments ptk_wrong_written {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} dom has.
Arguments ptk_wrong_value {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} src on.
Arguments ptk_stop {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen1 Sk1 Gen2 Sk2 Obj Cls} w.
Arguments ptk_not_transform {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2
  Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls} o e.

(* The first complaint f gives on the elements of l, in order. *)
Fixpoint ptv_first {A E : Type} (f : A -> option E) (l : list A) : option E :=
  match l with
  | [] => None
  | a :: l' =>
      match f a with
      | Some e => Some e
      | None => ptv_first f l'
      end
  end.

(* f on every element of l, in order, keeping the answers; the first
   complaint stops the work. *)
Fixpoint ptv_map {A B E : Type} (f : A -> B + E) (l : list A) : list B + E :=
  match l with
  | [] => inl []
  | a :: l' =>
      match f a with
      | inr e => inr e
      | inl b =>
          match ptv_map f l' with
          | inr e => inr e
          | inl bs => inl (b :: bs)
          end
      end
  end.

(* ------------------------------------------------------------------ *)
(* Terms of a type algebra.                                            *)
(* ------------------------------------------------------------------ *)

(* The first variable of a term of a type algebra, reading left to
   right; None when it holds none.  CQL: reprT throws on the first
   variable it meets ("Please report, reprT on..."). *)
Fixpoint ptv_first_var {V Ty Sym G Obj : Type}
    (t : Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G Obj)
    {struct t} : option V :=
  match t with
  | Spec.base_term.t_var x => Some x
  | Spec.base_term.t_sym _ args =>
      (fix go (ts : list (Spec.base_term.term V Ty Sym Empty_set Empty_set
                            Empty_set G Obj)) : option V :=
         match ts with
         | [] => None
         | u :: us =>
             match ptv_first_var u with
             | Some x => Some x
             | None => go us
             end
         end) args
  | Spec.base_term.t_att a _ => match a with end
  | Spec.base_term.t_fk k _ => match k with end
  | Spec.base_term.t_gen g => match g with end
  | Spec.base_term.t_sk _ => None
  | Spec.base_term.t_obj _ _ => None
  end.

(* Replace every generator y of a type-algebra term by psi y; keep
   variables, external values and function symbols (arguments in
   order). The first complaint of psi, left to right, stops the work.
   CQL: EvalTransform's trans on a term of Pi_M(I1) of type sort: a
   labelled null y goes to sks().apply(y,...), the rest is kept. *)
Fixpoint ptv_subst {V Ty Sym G1 G2 Obj E : Type}
    (psi : G1 -> Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set
                  G2 Obj + E)
    (t : Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G1 Obj)
    {struct t}
    : Spec.base_term.term V Ty Sym Empty_set Empty_set Empty_set G2 Obj + E :=
  match t with
  | Spec.base_term.t_var x => inl (Spec.base_term.t_var x)
  | Spec.base_term.t_obj o ty => inl (Spec.base_term.t_obj o ty)
  | Spec.base_term.t_sk y => psi y
  | Spec.base_term.t_sym f args =>
      match (fix go (ts : list (Spec.base_term.term V Ty Sym Empty_set
                                  Empty_set Empty_set G1 Obj))
               : list (Spec.base_term.term V Ty Sym Empty_set Empty_set
                         Empty_set G2 Obj) + E :=
               match ts with
               | [] => inl []
               | u :: us =>
                   match ptv_subst psi u with
                   | inr e => inr e
                   | inl u' =>
                       match go us with
                       | inr e => inr e
                       | inl us' => inl (u' :: us')
                       end
                   end
               end) args with
      | inr e => inr e
      | inl args' => inl (Spec.base_term.t_sym f args')
      end
  | Spec.base_term.t_att a _ => match a with end
  | Spec.base_term.t_fk k _ => match k with end
  | Spec.base_term.t_gen g => match g with end
  end.

(* A term of the type algebra of an instance whose entity side
   saturated to the tables T, read back as a term of the instance.
   CQL: Algebra.reprT of an InitialAlgebra (reprT_prot is the identity):
   a generator inl s is the labelled null s; a generator inr (x, att) is
   att applied to the representative of row x; a function symbol is
   kept, arguments read back in order; an external value is kept; a
   variable stops the work (CQL throws). *)
Fixpoint ptv_reprT {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
    (t : Spec.base_talg.talg_term V Ty Sym Sk Att Obj) {struct t}
    : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj + ptv_back_stop V :=
  match t with
  | Spec.base_term.t_sk y =>
      match y with
      | inl s => inl (Spec.base_term.t_sk s)
      | inr (x, a) =>
          match Spec.base_saturate.sat_repr T x with
          | Some q => inl (Spec.base_term.t_att a q)
          | None => inr (pbs_no_repr x)
          end
      end
  | Spec.base_term.t_sym f args =>
      match (fix go (ts : list (Spec.base_talg.talg_term V Ty Sym Sk Att Obj))
               : list (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
                 + ptv_back_stop V :=
               match ts with
               | [] => inl []
               | u :: us =>
                   match ptv_reprT T u with
                   | inr e => inr e
                   | inl u' =>
                       match go us with
                       | inr e => inr e
                       | inl us' => inl (u' :: us')
                       end
                   end
               end) args with
      | inr e => inr e
      | inl args' => inl (Spec.base_term.t_sym f args')
      end
  | Spec.base_term.t_obj o ty => inl (Spec.base_term.t_obj o ty)
  | Spec.base_term.t_var x => inr (pbs_variable x)
  | Spec.base_term.t_att a _ => match a with end
  | Spec.base_term.t_fk k _ => match k with end
  | Spec.base_term.t_gen g => match g with end
  end.

(* ------------------------------------------------------------------ *)
(* Checks 1 and 2: the schema.                                         *)
(* ------------------------------------------------------------------ *)

Section PiTransSchema.

  Variables TE IM OK OV NM RT : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with Java equals. *)
  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SXP := (Spec.base_transform_shape.sch_xp TE IM OK OV NM RT).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation trS :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation res :=
    (pi_trans_check_result TE IM OK OV NM RT V Ty En1 Sym Fk1 Att1 Obj).

  (* XM: the resolved schema expression of M's domain (CQL:
     F.type(G).first, resolved). XH: the resolved schema expression of
     h's source instance's schema (CQL: x.first.type(G), x = t.type(G),
     resolved). Check 1 compares XH with XM as written (CQL's argument
     order); check 2 compares the schema of h's source instance with M's
     source schema (CQL: receiver h.src().schema(), argument q.src).
     CQL: TransExpPi.type, if (!G.eq(x.first.type(G), F.type(G).first))
     throw...; then EvalTransform,
     if (!h.src().schema().equals(q.src)) throw... *)
  Definition pi_trans_check (XM XH : SXP) (M : mp) (h : trS) : res :=
    if Spec.base_transform_shape.sch_xp_sameb TE_eq_dec IM_eq_dec OK_eq_dec
         OV_eq_dec NM_eq_dec RT_eq_dec XH XM
    then
      if Spec.sigma_trans_check.schema_equalsb V_eq_dec Ty_eq_dec En1_eq_dec
           Sym_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
           (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
           (Spec.base_mapping.map_src M)
      then ptc_ok
      else ptc_wrong_value (Spec.base_mapping.map_src M)
             (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
    else ptc_wrong_written XM XH.

End PiTransSchema.

Arguments pi_trans_check {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec
  XM XH M h.

(* ------------------------------------------------------------------ *)
(* Check 3: the built Pi_M(h) is a transform.                          *)
(* ------------------------------------------------------------------ *)

Section PiTransValid.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with Java equals (map keys, Term equality,
     Row equality). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation out :=
    (Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
       Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tm1 := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tm2 := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation ttm1 := (Spec.base_talg.talg_term V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation ttm2 := (Spec.base_talg.talg_term V Ty Sym Sk2 Att1 Obj).
  Local Abbreviation ygen1 := (Spec.base_talg.talg_gen Sk1 Att1).
  Local Abbreviation tab1 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj).
  Local Abbreviation tab2 :=
    (Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation alg1 := (Spec.base_talg.talg V Ty Sym Sk1 Att1 Obj).
  Local Abbreviation trS :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation dp2 :=
    (Spec.base_decide.built V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj).
  Local Abbreviation decI1 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)).
  Local Abbreviation decI2 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)).
  Local Abbreviation err :=
    (pi_trans_valid_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation seq :=
    (ptv_src_eq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation teq :=
    (ptv_teq V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation vres :=
    (pi_trans_valid_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

  (* Equality of rows (entity, position). *)
  Definition ptv_key_eq_dec (x y : En2 * nat) : {x = y} + {x <> y} :=
    match x as x0 return {x0 = y} + {x0 <> y} with
    | (a, i) =>
        match y as y0 return {(a, i) = y0} + {(a, i) <> y0} with
        | (b, k) =>
            match En2_eq_dec a b with
            | left ea =>
                match Nat.eq_dec i k with
                | left ei => left (f_equal2 (@pair En2 nat) ea ei)
                | right ni => right (fun e : (a, i) = (b, k) => ni (f_equal snd e))
                end
            | right na => right (fun e : (a, i) = (b, k) => na (f_equal fst e))
            end
        end
    end.

  (* The rows of Pi_M(I1), part by part (pi_inst.v's order of the
     entities of M's target schema), row by row (pi_inst.v's order of a
     part). CQL: J.gens's iteration, for en in ens, for y in en(en). *)
  Definition ptv_rows (o : out) : list (En2 * nat) :=
    flat_map (fun P => map (fun ja => (Spec.pi_inst.pp_en P, fst ja))
                           (Spec.pi_inst.pi_number 0 (Spec.pi_inst.pp_elems P)))
             (Spec.pi_inst.po_parts (Spec.pi_trans.pto_src o)).

  (* The image of a row of Pi_M(I1) under Pi_M(h): the first entry of
     pto_map for it. *)
  Definition ptv_img (o : out) (x : En2 * nat) : option (En2 * nat) :=
    Spec.base_saturate.key_lookup ptv_key_eq_dec x (Spec.pi_trans.pto_map o).

  (* The foreign keys of the row x of Pi_M(I1), each with the row it
     sends x to (first entry counts). *)
  Definition ptv_src_fks (o : out) (x : En2 * nat)
      : option (list (Fk2 * (En2 * nat))) :=
    Spec.base_saturate.key_lookup ptv_key_eq_dec x
      (Spec.pi_inst.po_fks (Spec.pi_trans.pto_src o)).

  (* The attributes of the row x of Pi_M(I1), each with its value, a
     term of I1 (first entry counts). *)
  Definition ptv_src_atts (o : out) (x : En2 * nat)
      : option (list (Att2 * tm1)) :=
    Spec.base_saturate.key_lookup ptv_key_eq_dec x
      (Spec.pi_inst.po_atts (Spec.pi_trans.pto_src o)).

  (* The value of the foreign key f at the row y of Pi_M(I2) (first
     entries count). *)
  Definition ptv_dst_fk (o : out) (y : En2 * nat) (f : Fk2)
      : option (En2 * nat) :=
    match Spec.base_saturate.key_lookup ptv_key_eq_dec y
            (Spec.pi_inst.po_fks (Spec.pi_trans.pto_dst o)) with
    | None => None
    | Some l => Spec.base_saturate.key_lookup Fk2_eq_dec f l
    end.

  (* The value of the attribute a at the row y of Pi_M(I2), a term of
     I2 (first entries count). *)
  Definition ptv_dst_att (o : out) (y : En2 * nat) (a : Att2) : option tm2 :=
    match Spec.base_saturate.key_lookup ptv_key_eq_dec y
            (Spec.pi_inst.po_atts (Spec.pi_trans.pto_dst o)) with
    | None => None
    | Some l => Spec.base_saturate.key_lookup Att2_eq_dec a l
    end.

  (* a. Row x of Pi_M(I1) has an image at its own entity. CQL: the
     generator loop of Transform.validate. *)
  Definition ptv_gen_one (o : out) (x : En2 * nat) : option err :=
    match ptv_img o x with
    | None => Some (pve_no_image (fst x) (snd x))
    | Some y =>
        if En2_eq_dec (fst y) (fst x) then None
        else Some (pve_wrong_entity (fst x) (snd x) (fst y) (snd y))
    end.

  (* b. The image under Pi_M(h) of the generator y of I1's type algebra
     (a labelled null of Pi_M(I1)), a term of I2's type algebra. CQL:
     EvalTransform's sks, h.dst().algebra().intoY(h.reprT(y)), with
     h.reprT(y) = h.trans(I1.reprT(Sk y)): y read back as a term of I1
     (inl s: the labelled null s; inr (x, att): att of the
     representative of row x), h applied (tf_apply), then translated
     into I2's type algebra (trans_x on I2's tables). *)
  Definition ptv_psi (T1 : tab1) (T2 : tab2) (h : trS) (y : ygen1)
      : ttm2 + err :=
    let back : tm1 + err :=
      match y with
      | inl s => inl (Spec.base_term.t_sk s)
      | inr (x, a) =>
          match Spec.base_saturate.sat_repr T1 x with
          | Some q => inl (Spec.base_term.t_att a q)
          | None => inr (pve_sk_no_repr y x)
          end
      end in
    match back with
    | inr e => inr e
    | inl u =>
        match Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h u with
        | inr m => inr (pve_sk_no_trans y m)
        | inl u2 =>
            match Spec.base_talg.trans_x Fk1_eq_dec Gen2_eq_dec T2 u2 with
            | Spec.base_talg.ta_ok r => inl r
            | Spec.base_talg.ta_stop w => inr (pve_sk_no_into y w)
            end
        end
    end.

  (* b. Every generator of I1's type algebra has an image, in the order
     of talg_sks. CQL: the labelled null loop of Transform.validate,
     over src().sks() = I1.algebra().talg().sks. *)
  Definition ptv_sks_check (T1 : tab1) (T2 : tab2) (h : trS) (A1 : alg1)
      : option err :=
    ptv_first (fun p => match ptv_psi T1 T2 h (fst p) with
                        | inl _ => None
                        | inr e => Some e
                        end)
              (Spec.base_talg.talg_sks A1).

  (* c. The foreign key equation f(x) = z of Pi_M(I1), carried over:
     f at the image of x against the image of z. CQL: Instance.eqs,
     lhs = Fk(fk, Gen x), rhs = Gen(fk(fk, x)); then trans of both. *)
  Definition ptv_row_fk (o : out) (x : En2 * nat) (fz : Fk2 * (En2 * nat))
      : teq + err :=
    let f := fst fz in
    let z := snd fz in
    match ptv_img o x with
    | None => inr (pve_no_image (fst x) (snd x))
    | Some y =>
        match ptv_img o z with
        | None => inr (pve_fk_no_image (fst x) (snd x) f (fst z) (snd z))
        | Some want => inl (pte_fk (fst x) (snd x) f y want)
        end
    end.

  (* c. The attribute equation x.a = (value of a at x) of Pi_M(I1),
     carried over. CQL: Instance.eqs, lhs = Att(att, Gen x),
     rhs = reprT(alg.att(att, x)); EvalAlgebra.att is
     js.reduce(I1.algebra().intoY(l)) with l the term of I1 (here v, as
     pi_inst.v stores it), intoY being trans_x on I1's tables
     (talg_reduction = 0); Pi_M(I1)'s reprT keeps every generator
     (reprT_prot is Chc.inLeft) and throws on a variable; then trans of
     both sides: Att(att, Gen (image of x)), and every generator replaced
     by its image (ptv_psi). *)
  Definition ptv_row_att (T1 : tab1) (T2 : tab2) (h : trS) (o : out)
      (x : En2 * nat) (av : Att2 * tm1) : teq + err :=
    let a := fst av in
    let v := snd av in
    match Spec.base_talg.trans_x Fk1_eq_dec Gen1_eq_dec T1 v with
    | Spec.base_talg.ta_stop w => inr (pve_att_no_into (fst x) (snd x) a v w)
    | Spec.base_talg.ta_ok u1 =>
        match ptv_first_var u1 with
        | Some z => inr (pve_variable (pse_att (fst x) (snd x) a v) z)
        | None =>
            match ptv_img o x with
            | None => inr (pve_no_image (fst x) (snd x))
            | Some y =>
                match ptv_subst (ptv_psi T1 T2 h) u1 with
                | inr e => inr e
                | inl r => inl (pte_att (fst x) (snd x) a v y r)
                end
            end
        end
    end.

  (* c. The equations of row x of Pi_M(I1): its foreign keys in the
     order of its entry (fks_from), then its attributes (atts_from).
     CQL: Instance.eqs, for fk in fksFrom(en)..., for att in
     attsFrom(en).... *)
  Definition ptv_row_eqs (T1 : tab1) (T2 : tab2) (h : trS) (o : out)
      (x : En2 * nat) : list teq + err :=
    match ptv_src_fks o x with
    | None => inr (pve_src_no_fks (fst x) (snd x))
    | Some fs =>
        match ptv_map (ptv_row_fk o x) fs with
        | inr e => inr e
        | inl q1 =>
            match ptv_src_atts o x with
            | None => inr (pve_src_no_atts (fst x) (snd x))
            | Some avs =>
                match ptv_map (ptv_row_att T1 T2 h o x) avs with
                | inr e => inr e
                | inl q2 => inl (q1 ++ q2)
                end
            end
        end
    end.

  (* c. The equation l = r of I1's type algebra, carried over. CQL:
     Instance.eqs, a = reprT(l), b = reprT(r) (Pi_M(I1)'s reprT: each
     generator kept, a variable throws), skipped when a equals b; then
     trans of both sides. *)
  Definition ptv_talg_eq (T1 : tab1) (T2 : tab2) (h : trS) (lr : ttm1 * ttm1)
      : list teq + err :=
    let l := fst lr in
    let r := snd lr in
    match ptv_first_var l with
    | Some z => inr (pve_variable (pse_talg l r) z)
    | None =>
        match ptv_first_var r with
        | Some z => inr (pve_variable (pse_talg l r) z)
        | None =>
            if Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                 Att1_eq_dec Sk1_eq_dec Obj_eq_dec l r
            then inl []
            else
              match ptv_subst (ptv_psi T1 T2 h) l with
              | inr e => inr e
              | inl l' =>
                  match ptv_subst (ptv_psi T1 T2 h) r with
                  | inr e => inr e
                  | inl r' => inl [pte_talg l r l' r']
                  end
              end
        end
    end.

  (* c. All equations of Pi_M(I1), carried over, in Instance.eqs's
     order: row by row (ptv_rows), then the equations of I1's type
     algebra (talg_eqs). Instance.eqs's generator and labelled null
     loops give no equation here (repr(gen(x)) is Gen x; reprT(sk(y))
     is Sk y). *)
  Definition ptv_teqs (T1 : tab1) (A1 : alg1) (T2 : tab2) (h : trS) (o : out)
      : list teq + err :=
    match ptv_map (ptv_row_eqs T1 T2 h o) (ptv_rows o) with
    | inr e => inr e
    | inl qs =>
        match ptv_map (ptv_talg_eq T1 T2 h) (Spec.base_talg.talg_eqs A1) with
        | inr e => inr e
        | inl ts => inl (List.concat qs ++ List.concat ts)
        end
    end.

  (* d. Both sides of a carried-over equation at type sort, as terms of
     I2's type algebra, read back as terms of I2 and given to I2's
     decider dp in the empty context, the left first. CQL:
     EvalInstance.eq at type: I.dp().eq(null, I.reprT(alg.intoY(lhs)),
     I.reprT(alg.intoY(rhs))). *)
  Definition ptv_ask (T2 : tab2) (dp : dp2) (e : seq) (l' r' : ttm2)
      : option err :=
    match ptv_reprT T2 l' with
    | inr s => Some (pve_back e s)
    | inl L =>
        match ptv_reprT T2 r' with
        | inr s => Some (pve_back e s)
        | inl R =>
            match Spec.base_decide.ask dp [] L R with
            | Spec.base_decide.d_equal => None
            | Spec.base_decide.d_not_equal => Some (pve_not_provable e L R)
            | Spec.base_decide.d_undecided why =>
                Some (pve_undecided e L R why)
            end
        end
    end.

  (* d. A carried-over equation holds in Pi_M(I2).
     A foreign key equation: f at the image y of x is the image of z
     (CQL: EvalInstance.eq off type, alg.intoX(lhs).equals(alg.intoX(rhs)),
     intoX(Fk(f, Gen y)) = fk(f, y)).
     An attribute equation: its left side Att(a, Gen y) goes into I2's
     type algebra as the value of a at y in Pi_M(I2) (CQL: intoY, then
     EvalAlgebra.att: I2.algebra().intoY of the term of I2 pi_inst.v
     stores, trans_x on I2's tables); its right side is already there
     (intoY keeps each generator: EvalAlgebra.sk). *)
  Definition ptv_teq_check (T2 : tab2) (dp : dp2) (o : out) (q : teq)
      : option err :=
    match q with
    | pte_fk t j f y want =>
        match ptv_dst_fk o y f with
        | None => Some (pve_fk_no_value t j f (fst y) (snd y))
        | Some got =>
            if ptv_key_eq_dec want got then None
            else Some (pve_fk_differs t j f want got)
        end
    | pte_att t j a v y r =>
        match ptv_dst_att o y a with
        | None => Some (pve_att_no_value t j a (fst y) (snd y))
        | Some w =>
            match Spec.base_talg.trans_x Fk1_eq_dec Gen2_eq_dec T2 w with
            | Spec.base_talg.ta_stop why =>
                Some (pve_att_dst_no_into t j a w why)
            | Spec.base_talg.ta_ok w1 => ptv_ask T2 dp (pse_att t j a v) w1 r
            end
        end
    | pte_talg l r l' r' => ptv_ask T2 dp (pse_talg l r) l' r'
    end.

  (* Check 3 on given tables: T1, A1 the tables and type algebra of I1,
     T2 the tables of I2, h the transform Pi_M(h) was built from, dp
     I2's decider, o the output of pi_trans. In CQL's order: a, b, c
     (every equation listed and carried over), d. Every step goes down
     a finite list; the decider carries its own step limit. *)
  Definition pi_trans_valid_tables (T1 : tab1) (A1 : alg1) (T2 : tab2)
      (h : trS) (dp : dp2) (o : out) : vres :=
    match ptv_first (ptv_gen_one o) (ptv_rows o) with
    | Some e => ptv_bad e
    | None =>
        match ptv_sks_check T1 T2 h A1 with
        | Some e => ptv_bad e
        | None =>
            match ptv_teqs T1 A1 T2 h o with
            | inr e => ptv_bad e
            | inl qs =>
                match ptv_first (ptv_teq_check T2 dp o) qs with
                | Some e => ptv_bad e
                | None => ptv_ok
                end
            end
        end
    end.

  (* I2's decider as pi_trans.v builds it for Pi_M(I2): dI2 with the
     step limit fuel, on I2's collage with the external values Pi_M(I2)
     declared. *)
  Definition ptv_dp (dI2 : decI2) (fuel : nat) (h : trS) (o : out) : dp2 :=
    dI2 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst h)
                (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst o))).

  (* Check 3. dI1, dI2, fuel: the deciders and step limit pi_trans.v was
     given. I1 (h's source) is saturated as pi_inst.v saturates it, and
     its type algebra built from those tables (talg_reduction = 0); I2
     (h's target) is saturated as pi_trans.v saturates it. CQL: I1's and
     I2's InitialAlgebra, built with the instances; their algebras are
     what EvalAlgebra, EvalInstance.eq and the type algebra loop read. *)
  Definition pi_trans_valid (dI1 : decI1) (dI2 : decI2) (fuel : nat)
      (h : trS) (o : out) : vres :=
    let I1 := Spec.base_transform.tf_src h in
    let I2 := Spec.base_transform.tf_dst h in
    match Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen1_eq_dec
            dI1 fuel I1 with
    | Spec.base_saturate.run_stop w => ptv_bad (pve_src_sat w)
    | Spec.base_saturate.run_ok T1 =>
        match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
                (Spec.base_instance.inst_sch I1)
                (Spec.base_collage.inst_collage I1) T1 with
        | Spec.base_talg.ta_stop w => ptv_bad (pve_src_talg w)
        | Spec.base_talg.ta_ok A1 =>
            match Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                    Gen2_eq_dec dI2 fuel I2 with
            | Spec.base_saturate.run_stop w => ptv_bad (pve_dst_sat w)
            | Spec.base_saturate.run_ok T2 =>
                pi_trans_valid_tables T1 A1 T2 h (ptv_dp dI2 fuel h o) o
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Check 3 stated without searching for a first complaint.           *)
  (* ---------------------------------------------------------------- *)

  (* The two sides, as terms of I2, that the equation e of Pi_M(I1)
     carries over to (ptv_ask's L and R). *)
  Definition ptv_sides (T1 : tab1) (T2 : tab2) (h : trS) (o : out) (e : seq)
      (L R : tm2) : Prop :=
    match e with
    | pse_att t j a v =>
        exists y u1 r w w1,
          ptv_img o (t, j) = Some y
          /\ Spec.base_talg.trans_x Fk1_eq_dec Gen1_eq_dec T1 v
             = Spec.base_talg.ta_ok u1
          /\ ptv_first_var u1 = None
          /\ ptv_subst (ptv_psi T1 T2 h) u1 = inl r
          /\ ptv_dst_att o y a = Some w
          /\ Spec.base_talg.trans_x Fk1_eq_dec Gen2_eq_dec T2 w
             = Spec.base_talg.ta_ok w1
          /\ ptv_reprT T2 w1 = inl L
          /\ ptv_reprT T2 r = inl R
    | pse_talg l r =>
        ptv_first_var l = None /\ ptv_first_var r = None
        /\ exists l' r',
             ptv_subst (ptv_psi T1 T2 h) l = inl l'
             /\ ptv_subst (ptv_psi T1 T2 h) r = inl r'
             /\ ptv_reprT T2 l' = inl L
             /\ ptv_reprT T2 r' = inl R
    end.

  (* Pi_M(h), as pi_trans gives it, is a transform Pi_M(I1) -> Pi_M(I2),
     for the tables T1, A1, T2 and the decider dp: every row has an
     image at its entity; every generator of I1's type algebra has an
     image; every equation of Pi_M(I1), carried over, holds in Pi_M(I2)
     (foreign key equations by its rows, the others by dp). *)
  Definition pi_trans_respects (T1 : tab1) (A1 : alg1) (T2 : tab2)
      (h : trS) (dp : dp2) (o : out) : Prop :=
    (forall x, In x (ptv_rows o) ->
       exists y, ptv_img o x = Some y /\ fst y = fst x)
    /\ (forall y ty, In (y, ty) (Spec.base_talg.talg_sks A1) ->
          exists u, ptv_psi T1 T2 h y = inl u)
    /\ (forall x, In x (ptv_rows o) ->
          exists fs avs,
            ptv_src_fks o x = Some fs /\ ptv_src_atts o x = Some avs
            /\ (forall f z, In (f, z) fs ->
                  exists y want, ptv_img o x = Some y /\ ptv_img o z = Some want
                                 /\ ptv_dst_fk o y f = Some want)
            /\ (forall a v, In (a, v) avs ->
                  exists L R,
                    ptv_sides T1 T2 h o (pse_att (fst x) (snd x) a v) L R
                    /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_equal))
    /\ (forall l r, In (l, r) (Spec.base_talg.talg_eqs A1) ->
          ptv_first_var l = None /\ ptv_first_var r = None
          /\ (Spec.base_talg.talg_term_eqb V_eq_dec Ty_eq_dec Sym_eq_dec
                Att1_eq_dec Sk1_eq_dec Obj_eq_dec l r = false ->
              exists L R,
                ptv_sides T1 T2 h o (pse_talg l r) L R
                /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_equal)).

  (* The equation e is one of Pi_M(I1)'s: an attribute of a row with its
     stored value, or an equation of I1's type algebra. *)
  Definition ptv_src_eq_in (A1 : alg1) (o : out) (e : seq) : Prop :=
    match e with
    | pse_att t j a v =>
        exists avs, ptv_src_atts o (t, j) = Some avs /\ In (a, v) avs
    | pse_talg l r => In (l, r) (Spec.base_talg.talg_eqs A1)
    end.

  (* What a complaint of check 3 on given tables says is the case. *)
  Definition ptv_failure (T1 : tab1) (A1 : alg1) (T2 : tab2) (h : trS)
      (dp : dp2) (o : out) (e : err) : Prop :=
    match e with
    | pve_src_sat _ | pve_src_talg _ | pve_dst_sat _ => False
    | pve_no_image t j => In (t, j) (ptv_rows o) /\ ptv_img o (t, j) = None
    | pve_wrong_entity t j t2 j2 =>
        In (t, j) (ptv_rows o) /\ ptv_img o (t, j) = Some (t2, j2) /\ t2 <> t
    | pve_sk_no_repr y _ | pve_sk_no_trans y _ | pve_sk_no_into y _ =>
        ptv_psi T1 T2 h y = inr e
    | pve_src_no_fks t j =>
        In (t, j) (ptv_rows o) /\ ptv_src_fks o (t, j) = None
    | pve_src_no_atts t j =>
        In (t, j) (ptv_rows o) /\ ptv_src_atts o (t, j) = None
    | pve_fk_no_image t j f t' k =>
        exists fs, ptv_src_fks o (t, j) = Some fs /\ In (f, (t', k)) fs
                   /\ ptv_img o (t', k) = None
    | pve_att_no_into t j a v w =>
        exists avs, ptv_src_atts o (t, j) = Some avs /\ In (a, v) avs
                    /\ Spec.base_talg.trans_x Fk1_eq_dec Gen1_eq_dec T1 v
                       = Spec.base_talg.ta_stop w
    | pve_variable (pse_att t j a v) z =>
        exists avs u1, ptv_src_atts o (t, j) = Some avs /\ In (a, v) avs
                       /\ Spec.base_talg.trans_x Fk1_eq_dec Gen1_eq_dec T1 v
                          = Spec.base_talg.ta_ok u1
                       /\ ptv_first_var u1 = Some z
    | pve_variable (pse_talg l r) z =>
        In (l, r) (Spec.base_talg.talg_eqs A1)
        /\ (ptv_first_var l = Some z
            \/ (ptv_first_var l = None /\ ptv_first_var r = Some z))
    | pve_fk_no_value t j f t2 j2 =>
        ptv_img o (t, j) = Some (t2, j2) /\ ptv_dst_fk o (t2, j2) f = None
        /\ exists fs z, ptv_src_fks o (t, j) = Some fs /\ In (f, z) fs
    | pve_fk_differs t j f want got =>
        want <> got
        /\ exists y z fs, ptv_src_fks o (t, j) = Some fs /\ In (f, z) fs
                          /\ ptv_img o (t, j) = Some y /\ ptv_img o z = Some want
                          /\ ptv_dst_fk o y f = Some got
    | pve_att_no_value t j a t2 j2 =>
        ptv_img o (t, j) = Some (t2, j2) /\ ptv_dst_att o (t2, j2) a = None
        /\ exists avs v, ptv_src_atts o (t, j) = Some avs /\ In (a, v) avs
    | pve_att_dst_no_into t j a w why =>
        exists y avs v, ptv_src_atts o (t, j) = Some avs /\ In (a, v) avs
                        /\ ptv_img o (t, j) = Some y
                        /\ ptv_dst_att o y a = Some w
                        /\ Spec.base_talg.trans_x Fk1_eq_dec Gen2_eq_dec T2 w
                           = Spec.base_talg.ta_stop why
    | pve_back e0 s =>
        ptv_src_eq_in A1 o e0
        /\ match e0 with
           | pse_att t j a v =>
               exists y u1 r w w1,
                 ptv_img o (t, j) = Some y
                 /\ Spec.base_talg.trans_x Fk1_eq_dec Gen1_eq_dec T1 v
                    = Spec.base_talg.ta_ok u1
                 /\ ptv_subst (ptv_psi T1 T2 h) u1 = inl r
                 /\ ptv_dst_att o y a = Some w
                 /\ Spec.base_talg.trans_x Fk1_eq_dec Gen2_eq_dec T2 w
                    = Spec.base_talg.ta_ok w1
                 /\ (ptv_reprT T2 w1 = inr s
                     \/ (exists L, ptv_reprT T2 w1 = inl L /\ ptv_reprT T2 r = inr s))
           | pse_talg l r =>
               exists l' r',
                 ptv_subst (ptv_psi T1 T2 h) l = inl l'
                 /\ ptv_subst (ptv_psi T1 T2 h) r = inl r'
                 /\ (ptv_reprT T2 l' = inr s
                     \/ (exists L, ptv_reprT T2 l' = inl L /\ ptv_reprT T2 r' = inr s))
           end
    | pve_not_provable e0 L R =>
        ptv_src_eq_in A1 o e0 /\ ptv_sides T1 T2 h o e0 L R
        /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_not_equal
    | pve_undecided e0 L R why =>
        ptv_src_eq_in A1 o e0 /\ ptv_sides T1 T2 h o e0 L R
        /\ Spec.base_decide.ask dp [] L R = Spec.base_decide.d_undecided why
    end.

End PiTransValid.

Arguments ptv_key_eq_dec {En2} En2_eq_dec x y.
Arguments ptv_rows {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  o.
Arguments ptv_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  En2_eq_dec o x.
Arguments ptv_src_fks {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  En2_eq_dec o x.
Arguments ptv_src_atts {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  En2_eq_dec o x.
Arguments ptv_dst_fk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  En2_eq_dec Fk2_eq_dec o y f.
Arguments ptv_dst_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  En2_eq_dec Att2_eq_dec o y a.
Arguments ptv_gen_one {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_psi {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  Fk1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec T1 T2 h y.
Arguments ptv_sks_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_row_fk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_row_att {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_row_eqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_talg_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_teqs {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec T1 A1 T2 h o.
Arguments ptv_ask {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}.
Arguments ptv_teq_check {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec T2 dp o q.
Arguments pi_trans_valid_tables {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec
  T1 A1 T2 h dp o.
Arguments ptv_dp {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  dI2 fuel h o.
Arguments pi_trans_valid {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Obj_eq_dec dI1 dI2 fuel h o.
Arguments ptv_sides {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  Fk1_eq_dec En2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  T1 T2 h o e L R.
Arguments pi_trans_respects {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
  Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec
  T1 A1 T2 h dp o.
Arguments ptv_src_eq_in {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  En2_eq_dec A1 o e.
Arguments ptv_failure {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  Fk1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
  Gen2_eq_dec T1 A1 T2 h dp o e.

(* ------------------------------------------------------------------ *)
(* Pi on a transform with its checks.                                  *)
(* ------------------------------------------------------------------ *)

Section PiTransChecked.

  Variables TE IM OK OV NM RT : Type.
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.

  (* Passed on to pi_trans.v unchanged. *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variable cls_enum : Cls -> option (list Obj).

  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation SXP := (Spec.base_transform_shape.sch_xp TE IM OK OV NM RT).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation trS :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation kres :=
    (pi_trans_checked_result TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
       Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls).
  Local Abbreviation decI1 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj)).
  Local Abbreviation decI2 :=
    (Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
       (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)).
  Local Abbreviation decY :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
       (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj)).

  (* Checks 1 and 2 first; pi_trans only on an accepted pair, with dI1,
     dI2, dY, fuel and size as pi_trans takes them; then check 3 on its
     answer, with the same h, dI1, dI2 and fuel. CQL: typing (CqlTyping)
     runs before evaluation; the EvalTransform constructor compares the
     schemas, builds Pi_M(I1) and Pi_M(I2) and Pi_M(h), then runs
     validate(false) on Pi_M(h). *)
  Definition pi_trans_checked (dI1 : decI1) (dI2 : decI2) (dY : decY)
      (fuel size : nat) (XM XH : SXP) (M : mp) (h : trS) : kres :=
    match pi_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
            RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec Obj_eq_dec XM XH M h with
    | ptc_wrong_written d x => ptk_wrong_written d x
    | ptc_wrong_value s x => ptk_wrong_value s x
    | ptc_ok =>
        match Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec
                Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
                En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec dI1 dI2 dY fuel size M h with
        | Spec.pi_trans.ptr_stop w => ptk_stop w
        | Spec.pi_trans.ptr_ok o =>
            match pi_trans_valid V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec
                    dI1 dI2 fuel h o with
            | ptv_ok => ptk_ok o
            | ptv_bad e => ptk_not_transform o e
            end
        end
    end.

End PiTransChecked.

Arguments pi_trans_checked {TE IM OK OV NM RT V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test cls_enum
  TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec dI1 dI2 dY fuel size XM XH M h.


(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/pi_trans_check.v). Statements only.        *)
(* ------------------------------------------------------------------ *)

(* Checks 1 and 2 accept exactly when the two schema expressions are the
   same as written and h's source instance's schema is the same as M's
   source schema; they refuse at typing exactly when the expressions
   differ, naming XM and XH in that order; they refuse at evaluation
   exactly when the expressions are the same and the schemas are not,
   naming M's source and h's source instance's schema in that order. *)
Definition pi_trans_check_correct : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XM XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    let r := pi_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec Obj_eq_dec XM XH M h in
    let S_M := Spec.base_mapping.map_src M in
    let S_h := Spec.base_instance.inst_sch (Spec.base_transform.tf_src h) in
    (r = ptc_ok
     <-> (Spec.base_transform_shape.sch_xp_same XH XM /\
          Spec.sigma_trans_check.schema_equals S_h S_M)) /\
    (forall d x,
       r = ptc_wrong_written d x
       <-> (~ Spec.base_transform_shape.sch_xp_same XH XM /\
            d = XM /\ x = XH)) /\
    (forall s x,
       r = ptc_wrong_value s x
       <-> (Spec.base_transform_shape.sch_xp_same XH XM /\
            ~ Spec.sigma_trans_check.schema_equals S_h S_M /\
            s = S_M /\ x = S_h)).

(* Checks 1 and 2 read only h's source instance, not its target or its
   maps. *)
Definition pi_trans_check_src_only : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (XM XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h h' : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                   Gen1 Sk1 Gen2 Sk2 Obj),
    Spec.base_transform.tf_src h = Spec.base_transform.tf_src h' ->
    pi_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec XM XH M h
    = pi_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec
      RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Obj_eq_dec XM XH M h'.


(* The binders shared by the statements of check 3 below are written out
   in each (no notation): the type arguments, then the decidable
   equalities CQL's Java equals stands for, then the deciders and step
   limit pi_trans.v is given, then h and o. *)

(* Check 3 accepts exactly when I1 saturates, I1's type algebra is built
   from its tables, I2 saturates, and on those tables, with I2's decider
   as pi_trans.v builds it for Pi_M(I2), Pi_M(h) is a transform as
   pi_trans_respects states it. *)
Definition pi_trans_valid_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (fuel : nat)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    let I1 := Spec.base_transform.tf_src h in
    pi_trans_valid V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Obj_eq_dec dI1 dI2 fuel h o = ptv_ok
    <-> exists T1 A1 T2,
          Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen1_eq_dec
            dI1 fuel I1 = Spec.base_saturate.run_ok T1
          /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
               Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
               (Spec.base_instance.inst_sch I1)
               (Spec.base_collage.inst_collage I1) T1
             = Spec.base_talg.ta_ok A1
          /\ Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
               dI2 fuel (Spec.base_transform.tf_dst h)
             = Spec.base_saturate.run_ok T2
          /\ pi_trans_respects V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
               Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
               Sk1_eq_dec Gen2_eq_dec Obj_eq_dec T1 A1 T2 h
               (ptv_dp dI2 fuel h o) o.

(* Each refusal of check 3 names a real failure: saturating I1 stopped;
   I1's type algebra could not be built; saturating I2 stopped; or, on
   the tables of I1 and I2 and I1's type algebra, what ptv_failure says
   for that complaint (a row with no image or one at another entity, a
   generator with no image, an equation of Pi_M(I1) that cannot be
   listed or carried over, or one that, carried over, does not hold in
   Pi_M(I2): a foreign key at the wrong row, or I2's decider answering
   "not equal" or not deciding). *)
Definition pi_trans_valid_refusals : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (fuel : nat)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj)
         (e : pi_trans_valid_error V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    let I1 := Spec.base_transform.tf_src h in
    let sat1 := Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen1_eq_dec dI1 fuel I1 in
    let alg1 := fun T1 =>
                  Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En1_eq_dec
                    Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec
                    Obj_eq_dec (Spec.base_instance.inst_sch I1)
                    (Spec.base_collage.inst_collage I1) T1 in
    let sat2 := Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen2_eq_dec dI2 fuel (Spec.base_transform.tf_dst h) in
    pi_trans_valid V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Obj_eq_dec dI1 dI2 fuel h o = ptv_bad e ->
    match e with
    | pve_src_sat w => sat1 = Spec.base_saturate.run_stop w
    | pve_src_talg w =>
        exists T1, sat1 = Spec.base_saturate.run_ok T1
                   /\ alg1 T1 = Spec.base_talg.ta_stop w
    | pve_dst_sat w =>
        exists T1 A1, sat1 = Spec.base_saturate.run_ok T1
                      /\ alg1 T1 = Spec.base_talg.ta_ok A1
                      /\ sat2 = Spec.base_saturate.run_stop w
    | _ =>
        exists T1 A1 T2, sat1 = Spec.base_saturate.run_ok T1
                         /\ alg1 T1 = Spec.base_talg.ta_ok A1
                         /\ sat2 = Spec.base_saturate.run_ok T2
                         /\ ptv_failure Fk1_eq_dec En2_eq_dec Fk2_eq_dec
                              Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
                              T1 A1 T2 h (ptv_dp dI2 fuel h o) o e
    end.

(* Pi on a transform with its checks: checks 1 and 2 decide first; on an
   accepted pair the answer is pi_trans's, then check 3's on it, with
   the same h, dI1, dI2 and fuel. *)
Definition pi_trans_checked_spec : Prop :=
  forall (TE IM OK OV NM RT : Type)
         (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
         (TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y})
         (IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y})
         (OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y})
         (OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y})
         (NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y})
         (RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y})
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (XM XH : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj),
    let c := pi_trans_check TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec
               NM_eq_dec RT_eq_dec V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
               Fk1_eq_dec Att1_eq_dec Obj_eq_dec XM XH M h in
    let s := Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec
               Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
               Gen2_eq_dec Sk2_eq_dec Obj_eq_dec dI1 dI2 dY fuel size M h in
    let v := fun o =>
               pi_trans_valid V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                 Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Obj_eq_dec dI1 dI2 fuel h o in
    let k := pi_trans_checked java_tys obj_test cls_enum
               TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
               V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
               En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
               Gen2_eq_dec Sk2_eq_dec Obj_eq_dec dI1 dI2 dY fuel size
               XM XH M h in
    (forall o, k = ptk_ok o
       <-> (c = ptc_ok /\ s = Spec.pi_trans.ptr_ok o /\ v o = ptv_ok)) /\
    (forall o e, k = ptk_not_transform o e
       <-> (c = ptc_ok /\ s = Spec.pi_trans.ptr_ok o /\ v o = ptv_bad e)) /\
    (forall w, k = ptk_stop w
       <-> (c = ptc_ok /\ s = Spec.pi_trans.ptr_stop w)) /\
    (forall d x, k = ptk_wrong_written d x <-> c = ptc_wrong_written d x) /\
    (forall S x, k = ptk_wrong_value S x <-> c = ptc_wrong_value S x).
