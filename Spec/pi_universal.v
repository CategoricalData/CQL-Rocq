(* Status: FALSE AS STATED. Not proved; kept because other files use its
   definitions. `pi_universal` fails on schemas with a repeated entity
   name (Examples/pi_universal_dupent_src.v, lemma dupent_src_breaks;
   Examples/pi_universal_dupent_dst.v, lemma dupent_dst_breaks) and on
   a case with literals (Examples/pi_universal_litsweep.v, theorem
   pi_universal_litsweep_false). The proved replacement is
   Spec/pi_universal_nodup.v. *)

(* Piece pi-universal: Pi is right adjoint to Delta.
   For a mapping M: S -> T, an S-instance I and a T-instance J,
   transforms J -> Pi_M(I) correspond one-to-one with transforms
   Delta_M(J) -> I (paper Prop. `Pidef`, Lean `adjPi`).

   Pi_M(I) is the answer of pi_inst.v: tables, not a presentation. Its
   row (t, j) is a transform Delta_M(y(t)) -> I, its foreign keys and
   attributes are the tables po_fks and po_atts, and its values are
   terms of I (Pi keeps the type algebra of I). So a transform
   J -> Pi_M(I) is written here as data on those tables (pu_hom):
     - each generator g of J, of entity t, goes to a row (t, j) of
       Pi_M(I);
     - each labelled null of J, of type ty, goes to a term of I of
       sort ty;
   and it is a transform when every equation of J holds once both sides
   are evaluated in the tables of Pi_M(I) (pu_eval): entity values are
   one and the same row, type values are provably equal in I.

   The correspondence is the map pu_flat, h |-> h^b: Delta_M(J) -> I:
     - the generator (s, x) of Delta_M(J) (x a row of J at M(s)) goes
       to: evaluate x's representative under h, giving a row alpha of
       Pi_M(I) at M(s); alpha is a transform Delta_M(y(M s)) -> I; take
       its image of the generator (s, xg) of Delta_M(y(M s)), xg the
       row of y(M s) holding y's generator (the identity of M s);
     - the labelled null sk of J goes to h(sk);
     - the labelled null x.att of Delta_M(J) goes to the attribute att
       of Pi_M(I) at the row h sends x to.
   The statement says pu_flat is a bijection up to equality of
   transforms: it sends transforms to transforms, it respects equality,
   it is one-to-one and it is onto; and it is natural in J: for a
   transform k: J' -> J, (h o k)^b equals h^b o Delta_M(k).

   Equality: two transforms are equal when they give the same rows on
   the generators (Pi side) and provably equal terms of I on everything
   else. "Provably equal in I" and "the sort in I" are read in the
   theory of I's collage with external values declared (pi_inst.v's
   pi_declare: an equation o = o each; this can make new equations
   between other terms provable when a type had no closed term before,
   see Examples/pi_inst_complete_declare.v): the values pi_inst.v declared, and every external value in
   the terms being judged that the class test accepts at a declared
   type. So, as for a well-sorted term of the base pieces
   (has_sort), every value the class test accepts is a term of I, not
   only the values I's equations mention.

   Not here: naturality in I (needs Pi on transforms, pi-trans); unit
   and counit (pi-unit-counit); a presentation of Pi_M(I).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_term_type Spec.delta_inst Spec.delta_trans Spec.pi_inst.
From CqlCoq Require Spec.base_decide_free Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_mapping_eqs Spec.base_instance_check Spec.base_sig.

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
(* A transform into Pi_M(I), as data on its tables.                    *)
(* ------------------------------------------------------------------ *)

(* ph_gens  generator of J |-> row (t, j) of Pi_M(I)
   ph_sks   labelled null of J |-> term of I (a value of Pi_M(I))
   Both read with key_lookup: the first entry of a key counts. *)
Record pu_hom (En2 GenJ SkJ X : Type) : Type := mk_pu_hom {
  ph_gens : list (GenJ * (En2 * nat));
  ph_sks  : list (SkJ * X)
}.

Arguments mk_pu_hom {En2 GenJ SkJ X} _ _.
Arguments ph_gens {En2 GenJ SkJ X} _.
Arguments ph_sks {En2 GenJ SkJ X} _.

(* The value of a term of J in Pi_M(I): a row (entity side) or a term
   of I (type side). *)
Inductive pu_val (En2 X : Type) : Type :=
| pv_row (r : En2 * nat)
| pv_tm (u : X).

Arguments pv_row {En2 X} r.
Arguments pv_tm {En2 X} u.

(* Why a value or an image could not be found.
     pus_variable v        a variable (instance terms have none)
     pus_no_gen_img g      the generator g of J has no image
     pus_no_sk_img s       the labelled null s of J has no image
     pus_not_row t         t should give a row and gives a value
     pus_not_value t       t should give a value and gives a row
     pus_no_fk r fk        Pi_M(I) has no foreign key fk at row r
     pus_no_att r att      Pi_M(I) has no attribute att at row r
     pus_no_repr x         row x of J has no representative
     pus_no_part t         Pi_M(I) has no part for entity t
     pus_no_row r          Pi_M(I) has no row r
     pus_no_y_gen t        y(t) has no row for its generator
     pus_no_gen_value r g  the transform of row r has no image for the
                           generator g of Delta_M(y(t))
     pus_k_no_gen_img      a generator has no image under k
     pus_k_no_sk_img       a labelled null has no image under k *)
Inductive pu_stop (V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj : Type) : Type :=
| pus_variable (v : V)
| pus_no_gen_img (g : GenJ)
| pus_no_sk_img (s : SkJ)
| pus_not_row (t : term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
| pus_not_value (t : term V Ty Sym Fk2 Att2 GenJ SkJ Obj)
| pus_no_fk (r : En2 * nat) (fk : Fk2)
| pus_no_att (r : En2 * nat) (att : Att2)
| pus_no_repr (x : nat)
| pus_no_part (t : En2)
| pus_no_row (r : En2 * nat)
| pus_no_y_gen (t : En2)
| pus_no_gen_value (r : En2 * nat) (g : delta_row En1)
| pus_k_no_gen_img
| pus_k_no_sk_img.

Inductive pu_run (V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A : Type) : Type :=
| pu_ok (a : A)
| pu_fail (why : pu_stop V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj).

Arguments pus_variable {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} v.
Arguments pus_no_gen_img {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} g.
Arguments pus_no_sk_img {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} s.
Arguments pus_not_row {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} t.
Arguments pus_not_value {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} t.
Arguments pus_no_fk {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} r fk.
Arguments pus_no_att {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} r att.
Arguments pus_no_repr {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} x.
Arguments pus_no_part {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} t.
Arguments pus_no_row {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} r.
Arguments pus_no_y_gen {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} t.
Arguments pus_no_gen_value {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj} r g.
Arguments pus_k_no_gen_img {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj}.
Arguments pus_k_no_sk_img {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj}.
Arguments pu_ok {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A} a.
Arguments pu_fail {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A} why.

(* ------------------------------------------------------------------ *)
(* External values, theories with them declared, deciders, and         *)
(* transforms, for any presentations.                                  *)
(* ------------------------------------------------------------------ *)

(* The external value o of type ty is one the sort check of the base pieces accepts (base_term_type.v, has_sort, rule hs_obj): the
   first entry of java_tys for ty gives a class c, the class test
   accepts o in c, and ty is one of the declared types `sorts`. *)
Definition pu_obj_accepted {Ty Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (sorts : list Ty) (p : Obj * Ty) : bool :=
  Spec.base_term_type.mem_dec Ty_eq_dec (snd p) sorts &&
  match Spec.base_term_type.assoc_lookup Ty_eq_dec (snd p) java_tys with
  | Some c =>
      match obj_test c (fst p) with
      | Spec.base_term_type.obj_ok => true
      | _ => false
      end
  | None => false
  end.

(* The external values of the terms ts (each with its type, left to
   right, as base_collage.v's term_objs lists them) that are accepted
   at the declared types `sorts`. *)
Definition pu_term_values {V Ty Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (sorts : list Ty) (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
    : list (Obj * Ty) :=
  filter (pu_obj_accepted java_tys obj_test Ty_eq_dec sorts)
    (flat_map Spec.base_collage.term_objs ts).

(* The theory a judgment about the terms ts of the instance P is read
   in: P's collage with the external values js declared, and with every
   accepted external value of ts declared (pi_inst.v's pi_dec_collage;
   the declared types are those of P's collage, which are the types of
   P's typeside). Declaring adds only equations o = o, so equations
   between terms the collage already sorts are proved as before; a
   declared value becomes a term with a sort. *)
Definition pu_th_with {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (java_tys : list (Ty * Cls))
    (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (P : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    (js : list (Obj * Ty)) (ts : list (term V Ty Sym Fk Att Gen Sk Obj))
    : Spec.base_decide_free.kb_theory V Ty En Sym Fk Att Gen Sk Obj :=
  Spec.base_saturate_correct.col_theory
    (Spec.pi_inst.pi_dec_collage P
       (js ++ pu_term_values java_tys obj_test Ty_eq_dec
                (Spec.base_sig.sig_sorts
                   (Spec.base_collage.col_sig
                      (Spec.base_collage.inst_collage P)))
                ts)).

(* u and v are provably equal in P (empty context), in the theory of
   P's collage with js and the accepted values of u and v declared. *)
Definition pu_eq_with {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (js : list (Obj * Ty)) (u v : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (pu_th_with java_tys obj_test Ty_eq_dec P js [u; v]) [] u v.

(* The sort of u in P (empty context), in the theory of P's collage
   with js and the accepted values of u declared. *)
Definition pu_sort_with {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (js : list (Obj * Ty)) (u : term V Ty Sym Fk Att Gen Sk Obj)
    : option (Ty + En) :=
  Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
    (pu_th_with java_tys obj_test Ty_eq_dec P js [u]) [] u.

(* A decider for collages answers rightly whenever it is built: for any
   step limit and collage Z, a built question function answers rightly
   (d_equal only for provable equations, d_not_equal only for
   unprovable ones) for the theory of Z with any list js of accepted
   external values declared (pi_inst.v's pi_declare; js = [] is Z's own
   theory up to an empty list of added equations). So a question about
   an external value Z's equations never mention is constrained too:
   the value is a term once declared; declaring it can also make
   equations between other terms provable (when its type had no closed
   term before). A refusal claims nothing. *)
Definition pu_decider_right {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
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
    (d : Spec.base_decide.decider V Ty En Sym Fk Att Gen Sk Obj
           (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj))
    : Prop :=
  forall (fuel : nat)
         (Z : Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj)
         (q : Spec.base_decide.question_fn V Ty En Sym Fk Att Gen Sk Obj)
         (js : list (Obj * Ty)),
    d fuel Z = Spec.base_decide.built_ok q ->
    (forall p, In p js ->
       pu_obj_accepted java_tys obj_test Ty_eq_dec
         (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig Z)) p = true) ->
    Spec.base_decide_sound.answers_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
      (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_declare Z js)) q.

(* f is a transform from src to dst, judged with srt (the sort of a
   term of dst) and eqv (provable equality in dst):
     - its source and target are src and dst;
     - every generator of src, of entity en, has an image of sort en,
       and every labelled null of src, of type ty, has an image of sort
       ty;
     - every equation of src carries over to two terms related by eqv. *)
Definition pu_tf_valid {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (srt : term V Ty Sym Fk Att Gen2 Sk2 Obj -> option (Ty + En))
    (eqv : term V Ty Sym Fk Att Gen2 Sk2 Obj ->
           term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop)
    (src : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
    (dst : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
    (f : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : Prop :=
  Spec.base_transform.tf_src f = src /\
  Spec.base_transform.tf_dst f = dst /\
  (forall g en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens src) g en ->
     exists u,
       Spec.base_transform.tf_gen_img Gen1_eq_dec f g = Some u /\
       srt u = Some (inr en)) /\
  (forall s ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks src) s ty ->
     exists u,
       Spec.base_transform.tf_sk_img Sk1_eq_dec f s = Some u /\
       srt u = Some (inl ty)) /\
  Spec.base_transform_check.tf_respects_eqs Gen1_eq_dec Sk1_eq_dec eqv f.

(* f1 and f2 are the same transform out of src: every generator and
   every labelled null of src has an image under both, and the two
   images are related by eqv (provable equality in the target). *)
Definition pu_tf_same {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (eqv : term V Ty Sym Fk Att Gen2 Sk2 Obj ->
           term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop)
    (src : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj)
    (f1 f2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
    : Prop :=
  (forall g en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens src) g en ->
     exists u1 u2,
       Spec.base_transform.tf_gen_img Gen1_eq_dec f1 g = Some u1 /\
       Spec.base_transform.tf_gen_img Gen1_eq_dec f2 g = Some u2 /\
       eqv u1 u2) /\
  (forall s ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks src) s ty ->
     exists u1 u2,
       Spec.base_transform.tf_sk_img Sk1_eq_dec f1 s = Some u1 /\
       Spec.base_transform.tf_sk_img Sk1_eq_dec f2 s = Some u2 /\
       eqv u1 u2).

(* ------------------------------------------------------------------ *)
(* The correspondence.                                                 *)
(* ------------------------------------------------------------------ *)

Section PiFlat.

  (* V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S (M's source);
     En2, Fk2, Att2 those of T (M's target); Gen, Sk the generators and
     labelled nulls of I (on S); GenJ, SkJ those of J (on T); Cls the
     classes of external types. java_tys and obj_test: the external
     types' classes and the class test, as in the base pieces. *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}.

  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.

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
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.


  Local Abbreviation run A :=
    (pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation yJ := (Spec.base_talg.talg_gen SkJ Att2).
  Local Abbreviation presD :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row yJ Obj).
  Local Abbreviation TFD :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yJ Gen Sk Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation part :=
    (Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation elem :=
    (Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj).
  Local Abbreviation hom := (pu_hom En2 GenJ SkJ tmI).
  Local Abbreviation val := (pu_val En2 tmI).
  Local Abbreviation thI :=
    (Spec.base_decide_free.kb_theory V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

  (* Rows of Pi_M(I) are named (t, j). *)
  Definition pu_key_eq_dec := Spec.delta_inst.delta_row_eq_dec En2_eq_dec.
  (* The labelled nulls of Delta_M(J) and of Delta_M(J'). *)
  Definition pu_yJ_eq_dec := Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec.
  Definition pu_row_eq_dec := Spec.delta_inst.delta_row_eq_dec En1_eq_dec.

  (* ---------------------------------------------------------------- *)
  (* Equality in I.                                                    *)
  (* ---------------------------------------------------------------- *)

  (* The theory a judgment about the terms ts of I is read in: I's
     collage with the external values pi_inst.v declared (po_declared)
     and the accepted external values of ts declared. *)
  Definition pu_thI (IP : presI) (o : out) (ts : list tmI) : thI :=
    pu_th_with java_tys obj_test Ty_eq_dec IP (Spec.pi_inst.po_declared o) ts.

  (* Provably equal in I (empty context). *)
  Definition pu_eqI (IP : presI) (o : out) (u v : tmI) : Prop :=
    pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      IP (Spec.pi_inst.po_declared o) u v.

  (* The sort of a term of I (empty context). *)
  Definition pu_sortI (IP : presI) (o : out) (u : tmI) : option (Ty + En1) :=
    pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
      IP (Spec.pi_inst.po_declared o) u.

  (* ---------------------------------------------------------------- *)
  (* Reading Pi_M(I).                                                  *)
  (* ---------------------------------------------------------------- *)

  (* The part of entity t. *)
  Definition pu_part (o : out) (t : En2) : option part :=
    Spec.base_saturate.key_lookup En2_eq_dec t
      (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o)).

  (* Row (t, j): the j-th row (from 0) of the part of t. *)
  Definition pu_row (o : out) (r : En2 * nat) : option elem :=
    match pu_part o (fst r) with
    | Some P => nth_error (Spec.pi_inst.pp_elems P) (snd r)
    | None => None
    end.

  (* ---------------------------------------------------------------- *)
  (* Evaluating a term of J in Pi_M(I) under h.                        *)
  (* ---------------------------------------------------------------- *)

  (* A generator: its row under h. A labelled null: its value under h.
     A foreign key: the row Pi's table po_fks gives at the row of the
     argument. An attribute: the value Pi's table po_atts gives at the
     row of the argument. A typeside symbol: the symbol applied to the
     values of the arguments. An external value: itself. A variable:
     an error (instance terms have none). *)
  Fixpoint pu_eval (o : out) (h : hom) (t : tmJ) {struct t} : run val :=
    match t with
    | t_var v => pu_fail (pus_variable v)
    | t_obj c ty => pu_ok (pv_tm (t_obj c ty))
    | t_gen g =>
        match Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h) with
        | Some r => pu_ok (pv_row r)
        | None => pu_fail (pus_no_gen_img g)
        end
    | t_sk s =>
        match Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h) with
        | Some u => pu_ok (pv_tm u)
        | None => pu_fail (pus_no_sk_img s)
        end
    | t_fk fk a =>
        match pu_eval o h a with
        | pu_fail w => pu_fail w
        | pu_ok (pv_tm _) => pu_fail (pus_not_row a)
        | pu_ok (pv_row r) =>
            match Spec.base_saturate.key_lookup pu_key_eq_dec r
                    (Spec.pi_inst.po_fks o) with
            | None => pu_fail (pus_no_fk r fk)
            | Some l =>
                match Spec.base_saturate.key_lookup Fk2_eq_dec fk l with
                | Some r' => pu_ok (pv_row r')
                | None => pu_fail (pus_no_fk r fk)
                end
            end
        end
    | t_att att a =>
        match pu_eval o h a with
        | pu_fail w => pu_fail w
        | pu_ok (pv_tm _) => pu_fail (pus_not_row a)
        | pu_ok (pv_row r) =>
            match Spec.base_saturate.key_lookup pu_key_eq_dec r
                    (Spec.pi_inst.po_atts o) with
            | None => pu_fail (pus_no_att r att)
            | Some l =>
                match Spec.base_saturate.key_lookup Att2_eq_dec att l with
                | Some u => pu_ok (pv_tm u)
                | None => pu_fail (pus_no_att r att)
                end
            end
        end
    | t_sym f args =>
        let fix go (ts : list tmJ) : run (list tmI) :=
          match ts with
          | [] => pu_ok []
          | u :: us =>
              match pu_eval o h u with
              | pu_fail w => pu_fail w
              | pu_ok (pv_row _) => pu_fail (pus_not_value u)
              | pu_ok (pv_tm u') =>
                  match go us with
                  | pu_fail w => pu_fail w
                  | pu_ok us' => pu_ok (u' :: us')
                  end
              end
          end in
        match go args with
        | pu_fail w => pu_fail w
        | pu_ok args' => pu_ok (pv_tm (t_sym f args'))
        end
    end.

  (* Two values are the same in Pi_M(I): the same row, or provably
     equal terms of I. *)
  Definition pu_val_same (IP : presI) (o : out) (a b : val) : Prop :=
    match a, b with
    | pv_row r, pv_row r' => r = r'
    | pv_tm u, pv_tm u' => pu_eqI IP o u u'
    | _, _ => False
    end.

  (* ---------------------------------------------------------------- *)
  (* Transforms J -> Pi_M(I), and their equality.                      *)
  (* ---------------------------------------------------------------- *)

  (* h is a transform J -> Pi_M(I):
     - every generator g of J, of entity t, goes to a row (t, j) that
       Pi_M(I) has;
     - every labelled null of J, of type ty, goes to a term of I of
       sort ty;
     - every equation of J holds in Pi_M(I) under h. *)
  Definition pu_hom_valid (IP : presI) (o : out) (JP : presJ) (h : hom)
      : Prop :=
    (forall g t,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
       exists j alpha,
         Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h) = Some (t, j)
         /\ pu_row o (t, j) = Some alpha) /\
    (forall s ty,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
       exists u,
         Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h) = Some u
         /\ pu_sortI IP o u = Some (inl ty)) /\
    (forall e,
       In e (Spec.base_instance.inst_eqs JP) ->
       exists a b,
         pu_eval o h (Spec.base_instance.ieq_lhs e) = pu_ok a /\
         pu_eval o h (Spec.base_instance.ieq_rhs e) = pu_ok b /\
         pu_val_same IP o a b).

  (* h1 and h2 are the same transform J -> Pi_M(I): the same row for
     every generator of J, provably equal values for every labelled
     null of J. *)
  Definition pu_hom_same (IP : presI) (o : out) (JP : presJ) (h1 h2 : hom)
      : Prop :=
    (forall g t,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
       exists r,
         Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h1) = Some r /\
         Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h2) = Some r) /\
    (forall s ty,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
       exists u1 u2,
         Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h1) = Some u1 /\
         Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h2) = Some u2 /\
         pu_eqI IP o u1 u2).

  (* ---------------------------------------------------------------- *)
  (* The map h |-> h^b: Delta_M(J) -> I.                              *)
  (* ---------------------------------------------------------------- *)

  Definition pu_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | pu_ok a => f a
    | pu_fail w => pu_fail w
    end.

  Fixpoint pu_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => pu_ok []
    | a :: l' =>
        pu_bind (f a) (fun b => pu_bind (pu_map f l') (fun bs => pu_ok (b :: bs)))
    end.

  (* The row of Pi_M(I) that h sends the row x of J (tables JT) to: the
     value of x's representative. *)
  Definition pu_eval_row (o : out) (h : hom) (JT : tabJ) (x : nat)
      : run (En2 * nat) :=
    match Spec.base_saturate.sat_repr JT x with
    | None => pu_fail (pus_no_repr x)
    | Some u =>
        match pu_eval o h u with
        | pu_fail w => pu_fail w
        | pu_ok (pv_tm _) => pu_fail (pus_not_row u)
        | pu_ok (pv_row a) => pu_ok a
        end
    end.

  (* The image of the generator (s, x) of Delta_M(J): the row a = (t, j)
     h sends x to is a transform alpha: Delta_M(y(t)) -> I; its image
     of the generator (s, xg) of Delta_M(y(t)), xg the row of y(t)
     holding y(t)'s generator tt. *)
  Definition pu_flat_gen (o : out) (h : hom) (JT : tabJ) (r : row) : run tmI :=
    pu_bind (pu_eval_row o h JT (snd r)) (fun a =>
    match pu_part o (fst a) with
    | None => pu_fail (pus_no_part (fst a))
    | Some P =>
        match nth_error (Spec.pi_inst.pp_elems P) (snd a) with
        | None => pu_fail (pus_no_row a)
        | Some alpha =>
            match Spec.base_saturate.sat_gen Fk2_eq_dec
                    Spec.pi_inst.pi_unit_eq_dec (Spec.pi_inst.pp_ytab P) tt with
            | None => pu_fail (pus_no_y_gen (fst a))
            | Some xg =>
                match Spec.base_transform.tf_gen_img pu_row_eq_dec
                        (Spec.pi_inst.pe_tf alpha) (fst r, xg) with
                | None => pu_fail (pus_no_gen_value a (fst r, xg))
                | Some u => pu_ok u
                end
            end
        end
    end).

  (* The image of a labelled null of Delta_M(J): a labelled null sk of
     J goes to h(sk); the value x.att (x a row of J) goes to Pi's
     attribute att at the row h sends x to. *)
  Definition pu_flat_sk (o : out) (h : hom) (JT : tabJ) (y : yJ) : run tmI :=
    match y with
    | inl s =>
        match Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h) with
        | Some u => pu_ok u
        | None => pu_fail (pus_no_sk_img s)
        end
    | inr (x, att) =>
        pu_bind (pu_eval_row o h JT x) (fun a =>
        match Spec.base_saturate.key_lookup pu_key_eq_dec a
                (Spec.pi_inst.po_atts o) with
        | None => pu_fail (pus_no_att a att)
        | Some l =>
            match Spec.base_saturate.key_lookup Att2_eq_dec att l with
            | Some u => pu_ok u
            | None => pu_fail (pus_no_att a att)
            end
        end)
    end.

  (* h^b, a transform from D = Delta_M(J) (its presentation) to I: one
     image per generator and per labelled null of D, in D's order. *)
  Definition pu_flat (IP : presI) (o : out) (JT : tabJ) (D : presD) (h : hom)
      : run TFD :=
    pu_bind (pu_map (fun p => pu_bind (pu_flat_gen o h JT (fst p))
                                (fun u => pu_ok (fst p, u)))
                    (Spec.base_instance.inst_gens D)) (fun gens =>
    pu_bind (pu_map (fun p => pu_bind (pu_flat_sk o h JT (fst p))
                                (fun u => pu_ok (fst p, u)))
                    (Spec.base_instance.inst_sks D)) (fun sks =>
    pu_ok (Spec.base_transform.Build_transform D IP gens sks))).


  (* f is a transform Delta_M(J) -> I; f1, f2 the same such transform. *)
  Definition pu_flat_valid_tf (IP : presI) (o : out) (D : presD) (f : TFD)
      : Prop :=
    pu_tf_valid pu_row_eq_dec pu_yJ_eq_dec (pu_sortI IP o) (pu_eqI IP o)
      D IP f.

  Definition pu_flat_same_tf (IP : presI) (o : out) (D : presD) (f1 f2 : TFD)
      : Prop :=
    pu_tf_same pu_row_eq_dec pu_yJ_eq_dec (pu_eqI IP o) D f1 f2.

End PiFlat.


Section PiUniversal.

  (* As in PiFlat; GenK, SkK the generators and labelled nulls of J'
     (on T), the source of a transform k: J' -> J; Cls the classes of
     external types. *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK
    Obj Cls : Type}.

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
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
  Variable GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y}.
  Variable SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation presK :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj).
  Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation tabK :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation yJ := (Spec.base_talg.talg_gen SkJ Att2).
  Local Abbreviation yK := (Spec.base_talg.talg_gen SkK Att2).
  Local Abbreviation TFD :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yJ Gen Sk Obj).
  Local Abbreviation TFK :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation hom := (pu_hom En2 GenJ SkJ tmI).

  (* The PiFlat definitions, at J and at J'. *)
  Local Abbreviation eqI :=
    (pu_eqI java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
       Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Abbreviation evalJ :=
    (pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
  Local Abbreviation validJ :=
    (pu_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec).
  Local Abbreviation validK :=
    (pu_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
       En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       Gen_eq_dec Sk_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec).
  Local Abbreviation sameJ :=
    (pu_hom_same java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec).
  Local Abbreviation flatJ :=
    (pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
       SkJ_eq_dec).
  Local Abbreviation flatK :=
    (pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
       SkK_eq_dec).
  Local Abbreviation tf_validJ :=
    (pu_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec).
  Local Abbreviation tf_sameJ :=
    (pu_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
       Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec SkJ_eq_dec Obj_eq_dec).
  Local Abbreviation rowEq := (pu_row_eq_dec En1_eq_dec).
  Local Abbreviation yJEq := (pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec).
  Local Abbreviation yKEq := (pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Complete lists of external values.                                *)
  (* ---------------------------------------------------------------- *)

  (* cls_enum lists every value of a class: when the external type ty
     has class c (the first entry of java_tys for ty, as pi_inst reads
     it) and the class can be listed (cls_enum c = Some os), every value
     o the class test accepts is in os. This is what pi_inst.v says
     cls_enum is ("Some l, l every value of the class"). *)
  Definition pu_enum_complete : Prop :=
    forall (ty : Ty) (c : Cls) (os : list Obj) (o : Obj),
      Spec.base_term_type.maps_to java_tys ty c ->
      cls_enum c = Some os ->
      obj_test c o = Spec.base_term_type.obj_ok ->
      In o os.

  (* ---------------------------------------------------------------- *)
  (* Precomposition with k: J' -> J.                                  *)
  (* ---------------------------------------------------------------- *)

  (* h o k: J' -> Pi_M(I): each generator and labelled null of J' (KP)
     goes to the value in Pi_M(I), under h, of its image under k. *)
  Definition pu_precomp (o : out) (KP : presK) (h : hom) (k : TFK)
      : run (pu_hom En2 GenK SkK tmI) :=
    pu_bind
      (pu_map (fun p =>
         match Spec.base_transform.tf_gen_img GenK_eq_dec k (fst p) with
         | None => pu_fail pus_k_no_gen_img
         | Some u =>
             match evalJ o h u with
             | pu_fail w => pu_fail w
             | pu_ok (pv_tm _) => pu_fail (pus_not_row u)
             | pu_ok (pv_row r) => pu_ok (fst p, r)
             end
         end)
         (Spec.base_instance.inst_gens KP)) (fun gens =>
    pu_bind
      (pu_map (fun p =>
         match Spec.base_transform.tf_sk_img SkK_eq_dec k (fst p) with
         | None => pu_fail pus_k_no_sk_img
         | Some u =>
             match evalJ o h u with
             | pu_fail w => pu_fail w
             | pu_ok (pv_row _) => pu_fail (pus_not_value u)
             | pu_ok (pv_tm v) => pu_ok (fst p, v)
             end
         end)
         (Spec.base_instance.inst_sks KP)) (fun sks =>
    pu_ok (mk_pu_hom gens sks))).

  (* ---------------------------------------------------------------- *)
  (* The setting.                                                      *)
  (* ---------------------------------------------------------------- *)

  (* M is a schema mapping S -> T over one typeside (both schemas and M
     well formed, M respecting the equations of S up to provable
     equality in T); I is a well-formed instance on S; the deciders
     answer rightly; Pi_M(I) finished with answer o. *)
  Definition pu_setting_pi (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
      (fuel size : nat) (M : mp) (IP : presI) (o : out) : Prop :=
    Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_src M)
    /\ Spec.base_schema_check.sch_wf java_tys obj_test (Spec.base_mapping.map_dst M)
    /\ Spec.base_schema.sch_ts (Spec.base_mapping.map_src M)
       = Spec.base_schema.sch_ts (Spec.base_mapping.map_dst M)
    /\ Spec.base_mapping_check.map_wf java_tys obj_test fk_var M
    /\ Spec.base_mapping_eqs.map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec
         (fun c l2 r2 =>
            Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec
              Fk2_eq_dec Att2_eq_dec
              Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
              Obj_eq_dec En2_eq_dec
              (Spec.base_saturate_correct.col_theory
                 (Spec.base_collage.sch_collage (Spec.base_mapping.map_dst M)))
              c l2 r2)
         M
    /\ Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M
    /\ Spec.base_instance_check.inst_wf java_tys obj_test IP
    /\ pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI
    /\ pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         Spec.pi_inst.pi_unit_eq_dec Spec.base_talg.empty_set_eq_dec
         Obj_eq_dec En2_eq_dec dY
    /\ Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
       = Spec.pi_inst.pi_ok o.

  (* J (presentation JP) is a well-formed instance on T, its decider dJ
     answers rightly, its saturation JT and type algebra JA finished,
     and Delta_M(J) finished with answer DJ. *)
  Definition pu_setting_J (M : mp)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat) (JP : presJ) (JT : tabJ)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      : Prop :=
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M
    /\ Spec.base_instance_check.inst_wf java_tys obj_test JP
    /\ pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ
    /\ Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
         dJ fuelJ JP = Spec.base_saturate.run_ok JT
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
         (Spec.base_mapping.map_dst M) (Spec.base_collage.inst_collage JP) JT
       = Spec.base_talg.ta_ok JA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
         Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
         M JT JA
       = Spec.delta_inst.dl_ok DJ.

  (* The same for J' (presentation KP). *)
  Definition pu_setting_K (M : mp)
      (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
      (fuelK : nat) (KP : presK) (KT : tabK)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      : Prop :=
    Spec.base_instance.inst_sch KP = Spec.base_mapping.map_dst M
    /\ Spec.base_instance_check.inst_wf java_tys obj_test KP
    /\ pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         GenK_eq_dec SkK_eq_dec Obj_eq_dec En2_eq_dec dK
    /\ Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenK_eq_dec
         dK fuelK KP = Spec.base_saturate.run_ok KT
    /\ Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
         Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
         (Spec.base_mapping.map_dst M) (Spec.base_collage.inst_collage KP) KT
       = Spec.base_talg.ta_ok KA
    /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenK SkK
         Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
         M KT KA
       = Spec.delta_inst.dl_ok DK.

  (* ---------------------------------------------------------------- *)
  (* The claims.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* In the setting (Pi_M(I) = o, Delta_M(J) = DJ):
     (1) h^b is a transform when h is;
     (2) equal h give equal h^b;
     (3) equal h^b come from equal h (one-to-one);
     (4) every transform Delta_M(J) -> I is some h^b (onto). *)
  Definition pu_bijection (IP : presI) (o : out) (JP : presJ) (JT : tabJ)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      : Prop :=
    let D := Spec.delta_inst.dlo_pres DJ in
    (forall h,
       validJ IP o JP h ->
       exists f, flatJ IP o JT D h = pu_ok f /\ tf_validJ IP o D f)
    /\
    (forall h1 h2 f1 f2,
       validJ IP o JP h1 -> validJ IP o JP h2 ->
       sameJ IP o JP h1 h2 ->
       flatJ IP o JT D h1 = pu_ok f1 -> flatJ IP o JT D h2 = pu_ok f2 ->
       tf_sameJ IP o D f1 f2)
    /\
    (forall h1 h2 f1 f2,
       validJ IP o JP h1 -> validJ IP o JP h2 ->
       flatJ IP o JT D h1 = pu_ok f1 -> flatJ IP o JT D h2 = pu_ok f2 ->
       tf_sameJ IP o D f1 f2 ->
       sameJ IP o JP h1 h2)
    /\
    (forall f,
       tf_validJ IP o D f ->
       exists h f', validJ IP o JP h
         /\ flatJ IP o JT D h = pu_ok f'
         /\ tf_sameJ IP o D f' f).

  (* Naturality in J. For a transform k: J' -> J (sorts and provable
     equality read in J's collage with the accepted external values of
     the judged terms declared, as for I) whose Delta dk = Delta_M(k)
     finished, and a transform h: J -> Pi_M(I) whose h^b = f: h o k
     (pu_precomp) is found, is a transform J' -> Pi_M(I) (validK), its
     (h o k)^b is found, and (h o k)^b equals h^b o Delta_M(k): on every
     generator and labelled null of Delta_M(J'), the image under
     (h o k)^b is provably equal in I to f applied to its image under
     Delta_M(k). *)
  Definition pu_natural_J (IP : presI) (o : out) (JP : presJ) (JT : tabJ)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (M : mp) (KP : presK) (KT : tabK)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      : Prop :=
    forall (k : TFK) (h : hom) (f : TFD)
           (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK
                   SkJ Att2 Obj),
      pu_tf_valid GenK_eq_dec SkK_eq_dec
        (pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
           En2_eq_dec JP [])
        (pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
           Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
           En2_eq_dec JP [])
        KP JP k ->
      validJ IP o JP h ->
      flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h = pu_ok f ->
      Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
      exists (hk : pu_hom En2 GenK SkK tmI)
             (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yK
                     Gen Sk Obj),
        pu_precomp o KP h k = pu_ok hk
        /\ validK IP o KP hk
        /\ flatK IP o KT (Spec.delta_inst.dlo_pres DK) hk = pu_ok fk
        /\ (forall r en,
              Spec.base_term_type.maps_to
                (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DK))
                r en ->
              exists w u1 u2,
                Spec.base_transform.tf_gen_img rowEq
                  (Spec.delta_trans.dto_trans dk) r = Some w
                /\ Spec.base_transform.tf_gen_img rowEq fk r = Some u1
                /\ Spec.base_transform.tf_apply rowEq yJEq f w
                   = inl u2
                /\ eqI IP o u1 u2)
        /\ (forall y ty,
              Spec.base_term_type.maps_to
                (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DK))
                y ty ->
              exists w u1 u2,
                Spec.base_transform.tf_sk_img yKEq
                  (Spec.delta_trans.dto_trans dk) y = Some w
                /\ Spec.base_transform.tf_sk_img yKEq fk y = Some u1
                /\ Spec.base_transform.tf_apply rowEq yJEq f w
                   = inl u2
                /\ eqI IP o u1 u2).

End PiUniversal.

(* ------------------------------------------------------------------ *)
(* The statement.                                                      *)
(* ------------------------------------------------------------------ *)

(* Pi_M is right adjoint to Delta_M: whenever the class listing is
   complete (pu_enum_complete), Pi_M(I) finished (answer o) and
   Delta_M(J) finished (answer DJ), h |-> h^b is a bijection,
   up to equality, between transforms J -> Pi_M(I) and transforms
   Delta_M(J) -> I; and it is natural in J: for every J' whose
   Delta_M(J') finished and every transform k: J' -> J,
   (h o k)^b = h^b o Delta_M(k). *)
Definition pi_universal : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK
          Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
         (SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y})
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
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (fuelJ : nat)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj),
    pu_enum_complete java_tys obj_test cls_enum ->
    pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    pu_bijection java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP JT DJ
    /\
    (forall (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
                    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK
                       Obj))
            (fuelK : nat)
            (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
            (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK
                    Obj)
            (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
            (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj),
       pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
         SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
       pu_natural_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
         Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
         GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
         IP o JP JT JA DJ M KP KT KA DK).
