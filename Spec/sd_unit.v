(* Piece sd-unit: the unit of Sigma and Delta.
   Given a mapping M from a schema S to a schema T and an instance
   presentation I (meant to be over S), compute the transform
   I -> delta_M(sigma_M(I)) the way CQL's SigmaDeltaUnitTransform does:
     - sigma_M(I) as tables (sigma_tables.v; CQL: J = new
       SigmaInstance<>(F, I, options));
     - delta_M of those tables and that type algebra (delta_inst.v; CQL:
       K = new DeltaInstance<>(F, J));
     - a generator g of I, of entity e (its entry in I), goes to the
       generator (e, x) of delta_M(sigma_M(I)), x the row of sigma_M(I)
       that g became (CQL: gens = Term.Gen(new Pair<>(t,
       J.algebra().intoX(F.trans(Term.Gen(gen1))))), and F.trans keeps
       a generator, intoX of a generator is nf, nf of a generator is
       gen);
     - a labelled null s of I goes to the value of s in the type
       algebra of sigma_M(I), read as a term of delta_M(sigma_M(I))
       (CQL: sks = J.algebra().intoY(F.trans(Term.Sk(sk1))).convert(),
       and F.trans keeps a labelled null, intoY of a labelled null is
       sk).
   Every step that can fail gives an error value, never a made-up
   answer: sigma that stops (out of steps included), delta that stops,
   a generator with no row, a labelled null with no value.
   Not here: refusing I on the wrong schema (sd-unit-check); that the
   result respects the equations (sd-valid); naturality (sd-natural);
   how sigma_M(I) and delta_M(J) are computed (sigma-tables,
   delta-inst); simplification of the type algebra.
   Sources: paper Prop. `Sigmadef`; Lean
   `sigmaAdj`; CQL TransExpSigmaDeltaUnit, SigmaDeltaUnitTransform,
   Transform, Mapping.trans, Algebra.intoX / intoY / nf, InitialAlgebra.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.base_transform Spec.sigma_pres
  Spec.sigma_tables Spec.delta_inst.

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
   (M's source); En2, Fk2, Att2 those of T (M's target); Gen, Sk the
   generators and labelled nulls of I (also those of sigma_M(I)).

   sdu_sigma why      sigma_M(I) has no tables: its presentation could
                      not be built, the divergence pre-check refused,
                      saturation stopped (for instance ran out of
                      steps), or the type algebra could not be built
                      (sigma_tables.v; CQL: new SigmaInstance throws or
                      does not finish)
   sdu_delta why      delta_M of sigma_M(I) stopped (delta_inst.v; CQL:
                      new DeltaInstance throws)
   sdu_no_row g       the tables of sigma_M(I) give no row for the
                      generator g of I (CQL: InitialAlgebra.nf0 returns
                      -1)
   sdu_no_sk_value s  the labelled null s of I is not a generator of
                      the type algebra of sigma_M(I) (CQL:
                      J.algebra().sk(s)) *)
Inductive sd_unit_stop (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| sdu_sigma (why : Spec.sigma_tables.sigma_tables_stop
                     V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| sdu_delta (why : Spec.delta_inst.delta_stop
                     V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| sdu_no_row (g : Gen)
| sdu_no_sk_value (s : Sk).

(* What a finished run hands back.
     sdu_out_sigma  sigma_M(I) as tables (sigma_tables.v).  CQL: J
     sdu_out_delta  delta_M(sigma_M(I)) (delta_inst.v).  CQL: K = dst()
     sdu_out_trans  the unit: tf_src = I (CQL: src() returns I),
                    tf_dst = the presentation of sdu_out_delta,
                    tf_gens = the image of every generator of I, in the
                    order of I's generators, each once (its first
                    entry), tf_sks = the image of every labelled null
                    of I, in the order of I's labelled nulls, each once
                    (its first entry).  CQL: gens(), sks() *)
Record sd_unit_out (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type := mk_sd_unit_out {
  sdu_out_sigma : Spec.sigma_tables.sigma_tables_out
                    V Ty Sym En2 Fk2 Att2 Gen Sk Obj;
  sdu_out_delta : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj;
  sdu_out_trans : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen Sk
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj
}.

Inductive sd_unit_result (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
  : Type :=
| sdu_ok (o : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
| sdu_stop (why : sd_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

Arguments sdu_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.
Arguments sdu_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.
Arguments sdu_no_row {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} g.
Arguments sdu_no_sk_value {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} s.
Arguments mk_sd_unit_out {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _.
Arguments sdu_out_sigma {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sdu_out_delta {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sdu_out_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _.
Arguments sdu_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} o.
Arguments sdu_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} why.

Section SdUnit.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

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
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation pres1 :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation col2 :=
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation dec2 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj col2).
  Local Abbreviation tables :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation ta := (Spec.base_talg.talg V Ty Sym Sk Att2 Obj).
  Local Abbreviation ttm := (Spec.base_talg.talg_term V Ty Sym Sk Att2 Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation ygen := (Spec.base_talg.talg_gen Sk Att2).
  (* A term of delta_M(sigma_M(I))'s presentation: the images live here. *)
  Local Abbreviation tmK := (Spec.base_term.term V Ty Sym Fk1 Att1 row ygen Obj).
  Local Abbreviation stop :=
    (sd_unit_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation res :=
    (sd_unit_result V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).

  (* ---------------------------------------------------------------- *)
  (* The image of a generator.  CQL: SigmaDeltaUnitTransform.gens.     *)
  (* ---------------------------------------------------------------- *)

  (* The image of the generator g of I whose entity in I is e (p =
     (g, e)): the generator (e, x) of delta_M(sigma_M(I)), x the row of
     sigma_M(I)'s tables for g.  CQL: `(gen1, t) -> Term.Gen(new
     Pair<>(t, J.algebra().intoX(F.trans(Term.Gen(gen1)))))`, t being
     the entity I records for gen1 (Transform.trans:
     `src().gens().get(term.gen())`); F.trans(Gen g) = Gen g; intoX
     (Gen g) = nf(Gen g) = gen(g), the row saturation recorded for g
     (base_saturate.v sat_gen). No row: stop, where CQL's nf0 would
     give -1. *)
  Definition sd_unit_gen (J : tables) (p : Gen * En1)
      : (Gen * tmK) + stop :=
    match Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec J (fst p) with
    | Some x => inl (fst p, Spec.base_term.t_gen (snd p, x))
    | None => inr (sdu_no_row (fst p))
    end.

  (* ---------------------------------------------------------------- *)
  (* The image of a labelled null.  CQL: SigmaDeltaUnitTransform.sks.  *)
  (* ---------------------------------------------------------------- *)

  (* CQL: `.convert()`, a cast: a term of sigma_M(I)'s type algebra
     read as a term of delta_M(sigma_M(I))'s presentation, whose
     labelled nulls are that type algebra's generators. Every part is
     kept as it is; a type-algebra term has no foreign keys, attributes
     or generators. *)
  Fixpoint sd_unit_convert (y : ttm) {struct y} : tmK :=
    match y with
    | Spec.base_term.t_var v => Spec.base_term.t_var v
    | Spec.base_term.t_sym f args =>
        let fix go (ts : list ttm) : list tmK :=
          match ts with
          | [] => []
          | u :: us => sd_unit_convert u :: go us
          end in
        Spec.base_term.t_sym f (go args)
    | Spec.base_term.t_sk g => Spec.base_term.t_sk g
    | Spec.base_term.t_obj o ty => Spec.base_term.t_obj o ty
    | Spec.base_term.t_att a _ => match a with end
    | Spec.base_term.t_fk k _ => match k with end
    | Spec.base_term.t_gen g => match g with end
    end.

  (* The image of the labelled null s of I (p = (s, its type)): the
     value of s in sigma_M(I)'s type algebra A, cast.  CQL: `(sk1, t)
     -> J.algebra().intoY(F.trans(Term.Sk(sk1))).convert()`;
     F.trans(Sk s) = Sk s; intoY(Sk s) = sk(s), the value of s in the
     type algebra (base_talg.v talg_sk_value: the generator inl s when
     it is one of A's generators). Not a generator: stop.  CQL
     simplifies the type algebra (talg_reduction); we do not, so where
     CQL prints a constant we give the null, equal to it in A. *)
  Definition sd_unit_sk (A : ta) (p : Sk * Ty) : (Sk * tmK) + stop :=
    match Spec.base_talg.talg_sk_value Att2_eq_dec Sk_eq_dec A (fst p) with
    | Some v => inl (fst p, sd_unit_convert v)
    | None => inr (sdu_no_sk_value (fst p))
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint sd_unit_map {X Y : Type} (f : X -> Y + stop) (l : list X)
      : list Y + stop :=
    match l with
    | [] => inl []
    | a :: l' =>
        match f a with
        | inr w => inr w
        | inl b =>
            match sd_unit_map f l' with
            | inr w => inr w
            | inl bs => inl (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The unit.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* The unit of Sigma and Delta along M at I. o, d and fuel are passed
     to sigma_tables unchanged: o the two divergence options, d the
     entity-side decider over T, fuel the step limit of saturation
     (CQL: the unit's options, passed to new SigmaInstance<>(F, I,
     options)).
     Order: sigma_M(I), then delta_M of it, then the image of every
     generator of I (in I's order, each generator once, at its first
     entry), then the image of every labelled null of I (likewise). The
     first step that stops is reported. *)
  Definition sd_unit (o : Spec.base_diverge_guard.diverge_opts) (d : dec2)
      (fuel : nat) (M : mp) (I : pres1) : res :=
    match Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
            Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
            Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec o d fuel M I with
    | Spec.sigma_tables.sgt_stop w => sdu_stop (sdu_sigma w)
    | Spec.sigma_tables.sgt_ok so =>
        let J := Spec.sigma_tables.sgt_out_tables so in
        let A := Spec.sigma_tables.sgt_out_talg so in
        match Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A with
        | Spec.delta_inst.dl_stop w => sdu_stop (sdu_delta w)
        | Spec.delta_inst.dl_ok K =>
            match sd_unit_map (sd_unit_gen J)
                    (Spec.base_saturate.first_keys Gen_eq_dec
                       (Spec.base_instance.inst_gens I)) with
            | inr w => sdu_stop w
            | inl gs =>
                match sd_unit_map (sd_unit_sk A)
                        (Spec.base_saturate.first_keys Sk_eq_dec
                           (Spec.base_instance.inst_sks I)) with
                | inr w => sdu_stop w
                | inl ss =>
                    sdu_ok (mk_sd_unit_out so K
                              (Spec.base_transform.Build_transform I
                                 (Spec.delta_inst.dlo_pres K) gs ss))
                end
            end
        end
    end.

End SdUnit.

Arguments sd_unit_gen {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  Fk2_eq_dec Gen_eq_dec J p.
Arguments sd_unit_convert {V Ty Sym En1 Fk1 Att1 Att2 Sk Obj} y.
Arguments sd_unit_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  Att2_eq_dec Sk_eq_dec A p.
Arguments sd_unit_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj X Y} f l.
Arguments sd_unit {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj}
  V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
  o d fuel M I.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sd_unit.v). Statements only.               *)
(* ------------------------------------------------------------------ *)

(* What the unit's parts are, read off a finished run: its source is I,
   its target is the presentation of delta_M(sigma_M(I)) it computed,
   and every generator g of I, with entity e (its first entry), is sent
   to the generator (e, x) of the target, x the row that the tables of
   sigma_M(I) give for g. *)
Definition sd_unit_gen_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (g : Gen) (e : En1),
    sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M I = sdu_ok o ->
    Spec.base_transform.tf_src (sdu_out_trans o) = I /\
    Spec.base_transform.tf_dst (sdu_out_trans o)
      = Spec.delta_inst.dlo_pres (sdu_out_delta o) /\
    (In (g, e) (Spec.base_saturate.first_keys Gen_eq_dec
                  (Spec.base_instance.inst_gens I)) ->
     exists x,
       Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec
         (Spec.sigma_tables.sgt_out_tables (sdu_out_sigma o)) g = Some x /\
       Spec.base_transform.tf_gen_img Gen_eq_dec (sdu_out_trans o) g
         = Some (Spec.base_term.t_gen
                   (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk1) (Att := Att1)
                   (Sk := Spec.base_talg.talg_gen Sk Att2) (Obj := Obj)
                   (e, x))).

(* Every labelled null s of I is sent to s itself, read as the
   generator inl s of the type algebra of sigma_M(I), which is a
   labelled null of the target. *)
Definition sd_unit_sk_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (s : Sk) (ty : Ty),
    sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv d fuel M I = sdu_ok o ->
    In (s, ty) (Spec.base_saturate.first_keys Sk_eq_dec
                  (Spec.base_instance.inst_sks I)) ->
    Spec.base_transform.tf_sk_img Sk_eq_dec (sdu_out_trans o) s
      = Some (Spec.base_term.t_sk
                (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk1) (Att := Att1)
                (Gen := Spec.delta_inst.delta_row En1) (Obj := Obj)
                (inl s)).
