(* Piece delta-trans: Delta on transforms.
   Given a mapping M from a schema S to a schema T and a transform
   h: J1 -> J2 of T-instances, compute the transform
   delta_M(h): delta_M(J1) -> delta_M(J2) of S-instances the way CQL's
   DeltaTransform does:
     - source and target: delta_M(J1) and delta_M(J2), as delta_inst.v
       computes them (CQL: src = new DeltaInstance<>(f, h.src()),
       dst = new DeltaInstance<>(f, h.dst()));
     - a generator of delta_M(J1) is a row (en, x) (x a row of J1); its
       image is the generator (en, x') of delta_M(J2), x' the row of J2
       that h sends x to: J1's representative of x, translated by h,
       then normalised in J2's tables (CQL: gens = Term.Gen(new
       Pair<>(gen1.first, h.repr(F.ens.get(t), gen1.second))), with
       Transform.repr = dst().algebra().nf(trans0(src().algebra().repr
       (en, x))));
     - a labelled null of delta_M(J1) is a generator y of J1's type
       algebra; its image is J1's representative of y, translated by h,
       then read in J2's algebra (CQL: sks = h.dst().algebra().intoY(
       h.reprT(sk1)).convert(), with Transform.reprT = trans(src().reprT
       (Sk(y)))).
   Every lookup that can fail gives an error value, never a made-up
   answer. The core function delta_trans takes the saturated tables and
   type algebras of J1 and J2 and has no step limit (all recursion is
   structural). delta_trans_sat saturates h's two instance
   presentations first, each with its own decider and step limit, and
   passes "did not finish" (base_saturate.v ss_out_of_steps) on as an
   error.
   Not here: refusing h on the wrong schema (delta-trans-check); the
   checks of validate(true) (base-transform-shape, base-transform-check),
   among them that every generator and null of J1 has an image. The
   answer is meant for an h that has passed base-transform-shape;
   otherwise only the images that a representative actually uses are
   looked up (see dts_missing);
   how delta_M(J) is built (delta-inst); the functor laws
   (delta-functor).
   Sources: paper Def. `Deltadef`; Lean
   `delta`; CQL TransExpDelta, DeltaTransform, Transform.repr / trans0 /
   reprT / trans, Algebra.nf / reprT / intoY, DeltaInstance,
   DeltaAlgebra, SaturatedInstance.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.delta_inst.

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
   (M's source); En2, Fk2, Att2 those of T (M's target); Gen1, Sk1 the
   generators and labelled nulls of J1's presentation (h's source);
   Gen2, Sk2 those of J2's (h's target).

   dts_src why       a step on J1's side stopped, as delta_inst.v names
                     it: building delta_M(J1), or J1's representative
                     of a row or of a type-algebra generator (CQL:
                     new DeltaInstance(f, h.src()); src().algebra()
.repr; src().reprT)
   dts_dst why       a step on J2's side stopped, as delta_inst.v names
                     it: building delta_M(J2), J2's row of a translated
                     representative (CQL: dst().algebra().nf throws),
                     or reading a translated value in J2's algebra
                     (CQL: h.dst().algebra().intoY)
   dts_missing m     a generator or labelled null of J1 that occurs in
                     a representative being translated has no image
                     under h (CQL: h's gens().apply / sks().apply give
                     null). One used by no representative is not
                     looked up here (base-transform-shape refuses it)
   dts_bad_repr t    trans0 met t, a part of a representative that is
                     neither a generator nor a foreign key (CQL:
                     "Anomaly: please report" in Transform.trans0)
   dts_sat_src w     saturating h's source presentation stopped, for
                     instance ran out of steps (base_saturate.v
                     sat_stop; only from delta_trans_sat)
   dts_talg_src w    building the type algebra of h's source stopped
                     (base_talg.v talg_stop; only from delta_trans_sat)
   dts_sat_dst w     as dts_sat_src, for h's target
   dts_talg_dst w    as dts_talg_src, for h's target *)
Inductive delta_trans_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| dts_src (why : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen1 Sk1 Obj)
| dts_dst (why : Spec.delta_inst.delta_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen2 Sk2 Obj)
| dts_missing (m : Spec.base_transform.tf_missing Gen1 Sk1)
| dts_bad_repr (t : Spec.base_term.term V Ty Sym Fk2 Att2 Gen1 Sk1 Obj)
| dts_sat_src (w : Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
| dts_talg_src (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
| dts_sat_dst (w : Spec.base_saturate.sat_stop V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
| dts_talg_dst (w : Spec.base_talg.talg_stop V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).

(* A computation that gives an A or stops with a reason. *)
Inductive delta_trans_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A : Type) : Type :=
| dtr_ok (a : A)
| dtr_stop (why : delta_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen1 Sk1 Gen2 Sk2 Obj).

Arguments dts_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} why.
Arguments dts_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} why.
Arguments dts_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} m.
Arguments dts_bad_repr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} t.
Arguments dts_sat_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments dts_talg_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments dts_sat_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments dts_talg_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments dtr_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} a.
Arguments dtr_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* dto_src    delta_M(J1), as delta_inst.v computes it (rows, tables,
              type algebra, presentation).  CQL: DeltaTransform.src
   dto_dst    delta_M(J2).  CQL: DeltaTransform.dst
   dto_trans  the transform between their presentations: tf_src and
              tf_dst are the dlo_pres of dto_src and dto_dst, tf_gens
              the image of every generator (row) of delta_M(J1) in the
              order of its presentation, tf_sks the image of every
              labelled null of delta_M(J1) in the order of its
              presentation.  CQL: DeltaTransform.gens, sks *)
Record delta_trans_out (V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj : Type) : Type :=
  mk_delta_trans_out {
  dto_src   : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk1 Att2 Obj;
  dto_dst   : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk2 Att2 Obj;
  dto_trans : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk1 Att2)
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk2 Att2) Obj
}.

Arguments mk_delta_trans_out {V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj} _ _ _.
Arguments dto_src {V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj} _.
Arguments dto_dst {V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj} _.
Arguments dto_trans {V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj} _.

Section DeltaTrans.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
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

  Local Abbreviation run A :=
    (delta_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  (* h: J1 -> J2, a transform of T-instances. *)
  Local Abbreviation tr :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation tables1 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation tables2 :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation ta1 := (Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj).
  Local Abbreviation ta2 := (Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj).
  Local Abbreviation ttm2 := (Spec.base_talg.talg_term V Ty Sym Sk2 Att2 Obj).
  Local Abbreviation tmJ1 := (Spec.base_term.term V Ty Sym Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation tmJ2 := (Spec.base_term.term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen1 := (Spec.base_talg.talg_gen Sk1 Att2).
  Local Abbreviation ygen2 := (Spec.base_talg.talg_gen Sk2 Att2).
  (* A term of delta_M(J2)'s presentation: the images live here. *)
  Local Abbreviation tmD2 := (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen2 Obj).
  Local Abbreviation out :=
    (delta_trans_out V Ty Sym En1 Fk1 Att1 Sk1 Sk2 Att2 Obj).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition dt_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | dtr_ok a => f a
    | dtr_stop w => dtr_stop w
    end.

  (* A step on J1's side (delta_inst.v's run type, with J1's generators
     and nulls): its stop becomes dts_src. *)
  Definition dt_of_src {A : Type}
      (r : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen1 Sk1 Obj A) : run A :=
    match r with
    | Spec.delta_inst.dl_ok a => dtr_ok a
    | Spec.delta_inst.dl_stop w => dtr_stop (dts_src w)
    end.

  (* The same on J2's side: its stop becomes dts_dst. *)
  Definition dt_of_dst {A : Type}
      (r : Spec.delta_inst.delta_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
             Gen2 Sk2 Obj A) : run A :=
    match r with
    | Spec.delta_inst.dl_ok a => dtr_ok a
    | Spec.delta_inst.dl_stop w => dtr_stop (dts_dst w)
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint dt_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => dtr_ok []
    | a :: l' =>
        match f a with
        | dtr_stop w => dtr_stop w
        | dtr_ok b =>
            match dt_map f l' with
            | dtr_stop w => dtr_stop w
            | dtr_ok bs => dtr_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of a generator.  CQL: Transform.repr and trans0.        *)
  (* ---------------------------------------------------------------- *)

  (* CQL: Transform.trans0, on J1's representative of a row: a foreign
     key is kept and applied to the translation of its argument; a
     generator g is h's image of g (gens().apply). Anything else: CQL
     throws "Anomaly: please report". *)
  Fixpoint dt_trans0 (h : tr) (t : tmJ1) {struct t} : run tmJ2 :=
    match t with
    | Spec.base_term.t_fk k arg =>
        dt_bind (dt_trans0 h arg) (fun a => dtr_ok (Spec.base_term.t_fk k a))
    | Spec.base_term.t_gen g =>
        match Spec.base_transform.tf_gen_img Gen1_eq_dec h g with
        | Some u => dtr_ok u
        | None => dtr_stop (dts_missing (Spec.base_transform.tfm_gen g))
        end
    | _ => dtr_stop (dts_bad_repr t)
    end.

  (* The image of the generator r = (en, x) of delta_M(J1) (p = (r, en),
     an entry of its presentation's generators): the generator
     (en, x') of delta_M(J2), where x' is the row of J2 that h sends
     the row x of J1 to.  CQL: DeltaTransform.gens,
     `Term.Gen(new Pair<>(gen1.first, h.repr(F.ens.get(t), gen1.second)))`,
     and Transform.repr:
     `a = src().algebra().repr(en1, x1); b = trans0(a);
      return dst().algebra().nf(b);`.
     The entity argument of repr is not used (base_saturate's sat_repr
     looks a row up by its id alone; statement.md). *)
  Definition delta_trans_gen (h : tr) (J1 : tables1) (J2 : tables2)
      (p : row * En1) : run (row * tmD2) :=
    let r := fst p in
    dt_bind (dt_of_src (Spec.delta_inst.dl_of_option
                          (Spec.base_saturate.sat_repr J1 (snd r))
                          (Spec.delta_inst.ds_no_repr (snd r))))
      (fun a =>
         dt_bind (dt_trans0 h a) (fun b =>
           match Spec.base_talg.talg_nf Fk2_eq_dec Gen2_eq_dec J2 b with
           | Some x' => dtr_ok (r, Spec.base_term.t_gen (fst r, x'))
           | None => dtr_stop (dts_dst (Spec.delta_inst.ds_no_row_of b))
           end)).

  (* ---------------------------------------------------------------- *)
  (* The image of a labelled null.  CQL: Transform.reprT, intoY,       *)
  (* convert.                                                          *)
  (* ---------------------------------------------------------------- *)

  (* CQL: `.convert()`, a cast: a term of J2's type algebra read as a
     term of delta_M(J2)'s presentation, whose labelled nulls are the
     type algebra's generators. Every part is kept as it is (a
     variable too); a type-algebra term has no foreign keys,
     attributes or generators. *)
  Fixpoint dt_convert (y : ttm2) {struct y} : tmD2 :=
    match y with
    | Spec.base_term.t_var v => Spec.base_term.t_var v
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list ttm2) : list tmD2 :=
          match ts with
          | [] => []
          | u :: us => dt_convert u :: go us
          end in
        Spec.base_term.t_sym f (go args)
    | Spec.base_term.t_sk g => Spec.base_term.t_sk g
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    | Spec.base_term.t_att a _ => match a with end
    | Spec.base_term.t_fk k _ => match k with end
    | Spec.base_term.t_gen g => match g with end
    end.

  (* The image of the labelled null y of delta_M(J1) (p = (y, its type),
     an entry of its presentation's labelled nulls; y is a generator of
     J1's type algebra): J1's representative of y (delta_inst.v
     delta_reprT, CQL src().reprT(Term.Sk(y))), translated by h
     (base_transform.v tf_apply, CQL Transform.trans), read in J2's
     algebra (delta_inst.v delta_intoY with J2's tables and type
     algebra, CQL h.dst().algebra().intoY), then cast (dt_convert).
     CQL: DeltaTransform.sks,
     `h.dst().algebra().intoY(h.reprT(sk1)).convert()`. *)
  Definition delta_trans_sk (h : tr) (J1 : tables1) (J2 : tables2) (A2 : ta2)
      (p : ygen1 * Ty) : run (ygen1 * tmD2) :=
    let y := fst p in
    dt_bind (dt_of_src (Spec.delta_inst.delta_reprT V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen1 Sk1 Obj J1
                          (Spec.base_term.t_sk y)))
      (fun a =>
         match Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec h a with
         | inr m => dtr_stop (dts_missing m)
         | inl b =>
             dt_bind (dt_of_dst (Spec.delta_inst.delta_intoY V Ty Sym En1 Fk1
                                   Att1 En2 Fk2 Att2 Gen2 Sk2 Obj
                                   Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
                                   Sk2_eq_dec A2 J2 b))
               (fun v => dtr_ok (y, dt_convert v))
         end).

  (* ---------------------------------------------------------------- *)
  (* Delta on a transform.                                             *)
  (* ---------------------------------------------------------------- *)

  (* Delta along M of h: J1 -> J2, where J1, A1 are the saturated
     tables and type algebra of h's source and J2, A2 those of h's
     target. Order, as CQL's constructor and validate(true): build
     delta_M(J1), then delta_M(J2), then the image of every generator
     of delta_M(J1) in its presentation's order, then the image of
     every labelled null of delta_M(J1) in its presentation's order.
     The first step that fails is reported. *)
  Definition delta_trans (M : mp) (h : tr) (J1 : tables1) (A1 : ta1)
      (J2 : tables2) (A2 : ta2) : run out :=
    dt_bind (dt_of_src (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen1 Sk1 Obj
                          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                          Gen1_eq_dec Sk1_eq_dec Obj_eq_dec M J1 A1))
      (fun o1 =>
    dt_bind (dt_of_dst (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen2 Sk2 Obj
                          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                          Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                          Gen2_eq_dec Sk2_eq_dec Obj_eq_dec M J2 A2))
      (fun o2 =>
    let P1 := Spec.delta_inst.dlo_pres o1 in
    let P2 := Spec.delta_inst.dlo_pres o2 in
    dt_bind (dt_map (delta_trans_gen h J1 J2) (Spec.base_instance.inst_gens P1))
      (fun gs =>
    dt_bind (dt_map (delta_trans_sk h J1 J2 A2) (Spec.base_instance.inst_sks P1))
      (fun ss =>
       dtr_ok (mk_delta_trans_out o1 o2
                 (Spec.base_transform.Build_transform P1 P2 gs ss)))))).

  (* Delta along M of h, from h's presentations: saturate h's source
     with decider d1 and step limit fuel1 and build its type algebra,
     then the same for h's target with d2 and fuel2, then delta_trans.
     A saturation that does not finish within its step limit stops with
     dts_sat_src / dts_sat_dst (ss_out_of_steps), never with a made-up
     answer. CQL: the algebras of h.src() and h.dst() are those of the
     saturation (owned by base-saturate; here base_saturate.v
     saturate_inst and base_talg.v talg_of, the type algebra read off
     the instance's collage). *)
  Definition delta_trans_sat
      (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
      (fuel1 : nat)
      (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
      (fuel2 : nat) (M : mp) (h : tr) : run out :=
    let I1 := Spec.base_transform.tf_src h in
    let I2 := Spec.base_transform.tf_dst h in
    match Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen1_eq_dec
            d1 fuel1 I1 with
    | Spec.base_saturate.run_stop w => dtr_stop (dts_sat_src w)
    | Spec.base_saturate.run_ok J1 =>
    match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
            (Spec.base_instance.inst_sch I1)
            (Spec.base_collage.inst_collage I1) J1 with
    | Spec.base_talg.ta_stop w => dtr_stop (dts_talg_src w)
    | Spec.base_talg.ta_ok A1 =>
    match Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen2_eq_dec
            d2 fuel2 I2 with
    | Spec.base_saturate.run_stop w => dtr_stop (dts_sat_dst w)
    | Spec.base_saturate.run_ok J2 =>
    match Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
            (Spec.base_instance.inst_sch I2)
            (Spec.base_collage.inst_collage I2) J2 with
    | Spec.base_talg.ta_stop w => dtr_stop (dts_talg_dst w)
    | Spec.base_talg.ta_ok A2 => delta_trans M h J1 A1 J2 A2
    end end end end.

End DeltaTrans.
