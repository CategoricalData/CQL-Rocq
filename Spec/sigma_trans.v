(* Piece sigma-trans: Sigma on transforms.
   Given a mapping M from a schema S to a schema T and a transform
   h: I1 -> I2 between two instance presentations (meant to be over S),
   compute the transform Sigma_M(h): Sigma_M(I1) -> Sigma_M(I2) the way
   CQL's SigmaTransform does:
     - source: Sigma_M(I1) as tables (sigma_tables of sigma_tables.v),
       with the options, decider and step limit of the source side
       (CQL: src = new SigmaInstance<>(f, h.src(), options1));
     - target: Sigma_M(I2) as tables, with the target side's own
       options, decider and step limit
       (CQL: dst = new SigmaInstance<>(f, h.dst(), options2));
     - a generator g of Sigma_M(I1) (a generator of I1, same name) goes
       to h's image of g, translated along M
       (CQL: gens = (gen1, t) -> f.trans(h.gens().apply(gen1,...)));
     - a labelled null s of Sigma_M(I1) (a labelled null of I1, same
       name) goes to h's image of s, translated along M
       (CQL: sks = (sk1, t) -> f.trans(h.sks().apply(sk1, t))).
   When building either side stops (presentation error, "may diverge",
   saturation out of steps or refused or undecided, type algebra), the
   answer is that stop, unchanged and tagged with its side. When a
   generator or labelled null has no image under h, or its image does
   not translate along M, the answer is an error value naming it. No
   table and no image is made up.
   Not here: refusing h on the wrong schema (sigma-trans-check);
   checking that the result respects the equations of its source (CQL
   leaves validate(true) commented out; base-transform-check); the
   identity and composition laws (sigma-functor); how Sigma_M(I) is
   built (sigma-pres, sigma-tables).
   Sources: paper Prop. `Sigmadef`, Remark
   `SigmaIpresent`; Lean `Sigma`, `sigmaFun`; CQL SigmaTransform,
   TransExpSigma, Mapping.trans, SigmaInstance.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_diverge_guard Spec.base_transform Spec.sigma_pres
  Spec.sigma_tables.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Why there is no answer.                                             *)
(* ------------------------------------------------------------------ *)

(* Type arguments: V, Ty, Sym, Obj shared; En1, Fk1, Att1 those of S
   (M's source); En2, Fk2, Att2 those of T (M's target); Gen1, Sk1 the
   generators and labelled nulls of I1 (h's source); Gen2, Sk2 those of
   I2 (h's target). Sigma keeps generator and null names, so Sigma_M(I1)
   has Gen1, Sk1 and Sigma_M(I2) has Gen2, Sk2.

   sts_src w        computing Sigma_M(I1) as tables stopped, for the
                    reason w of sigma_tables.v (presentation error,
                    may diverge, saturation stop, type-algebra stop)
                    (CQL: new SigmaInstance<>(f, h.src(), options1))
   sts_dst w        the same for Sigma_M(I2)
                    (CQL: new SigmaInstance<>(f, h.dst(), options2))
   sts_missing m    a generator or labelled null of Sigma_M(I1) has no
                    image under h (CQL: h.gens().apply / h.sks().apply
                    give null)
   sts_gen_trans g te
                    h's image of the generator g does not translate
                    along M; te names the foreign key or attribute
                    without an image (CQL: f.trans throws)
   sts_sk_trans s te
                    the same for the labelled null s *)
Inductive sigma_trans_stop
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
| sts_src (w : Spec.sigma_tables.sigma_tables_stop
                 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj)
| sts_dst (w : Spec.sigma_tables.sigma_tables_stop
                 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj)
| sts_missing (m : Spec.base_transform.tf_missing Gen1 Sk1)
| sts_gen_trans (g : Gen1) (te : Spec.base_translate.trans_error Fk1 Att1)
| sts_sk_trans (s : Sk1) (te : Spec.base_translate.trans_error Fk1 Att1).

(* A computation that gives an A or stops with a reason. *)
Inductive sigma_trans_run
    (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A : Type) : Type :=
| str_ok (a : A)
| str_stop (why : sigma_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                    Gen1 Sk1 Gen2 Sk2 Obj).

Arguments sts_src {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments sts_dst {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} w.
Arguments sts_missing {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} m.
Arguments sts_gen_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} g te.
Arguments sts_sk_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} s te.
Arguments str_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} a.
Arguments str_stop {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A} why.

(* ------------------------------------------------------------------ *)
(* What a finished run hands back.                                     *)
(* ------------------------------------------------------------------ *)

(* sto_src    Sigma_M(I1) as sigma_tables.v computes it (presentation,
              collage, entity-side tables, type algebra).
              CQL: SigmaTransform.src
   sto_dst    Sigma_M(I2), the same.  CQL: SigmaTransform.dst
   sto_trans  the transform between their presentations: tf_src and
              tf_dst are the sgt_out_pres of sto_src and sto_dst;
              tf_gens has one entry per generator entry of
              Sigma_M(I1)'s presentation, in its order; tf_sks one
              entry per labelled-null entry, in its order.
              CQL: SigmaTransform.gens, sks
   The tables of both sides and the transform are what a comparison
   with CQL prints (side src, side dst, and the row and null maps
   computed from sto_trans on those tables). *)
Record sigma_trans_out (V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
  : Type := mk_sigma_trans_out {
  sto_src   : Spec.sigma_tables.sigma_tables_out
                V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Obj;
  sto_dst   : Spec.sigma_tables.sigma_tables_out
                V Ty Sym En2 Fk2 Att2 Gen2 Sk2 Obj;
  sto_trans : Spec.base_transform.transform
                V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
}.

Arguments mk_sigma_trans_out {V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _ _ _.
Arguments sto_src {V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments sto_dst {V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments sto_trans {V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj} _.

Section SigmaTrans.

  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type.

  (* CQL compares all of these with equals (map keys, Term.equals). *)
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation run A :=
    (sigma_trans_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A).
  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  (* h: I1 -> I2, a transform of S-instances. *)
  Local Abbreviation trS :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj).
  (* A term of Sigma_M(I2)'s presentation: the images live here. *)
  Local Abbreviation tmT2 :=
    (Spec.base_instance.inst_term V Ty Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation col1 :=
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj).
  Local Abbreviation col2 :=
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj).
  Local Abbreviation dec1 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj col1).
  Local Abbreviation dec2 :=
    (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj col2).
  Local Abbreviation out :=
    (sigma_trans_out V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj).

  (* ---------------------------------------------------------------- *)
  (* Plumbing.                                                         *)
  (* ---------------------------------------------------------------- *)

  (* Go on with the value, or pass the reason on unchanged. *)
  Definition st_bind {A B : Type} (r : run A) (f : A -> run B) : run B :=
    match r with
    | str_ok a => f a
    | str_stop w => str_stop w
    end.

  (* Apply f to each element in order; the first stop is passed on. *)
  Fixpoint st_map {A B : Type} (f : A -> run B) (l : list A) : run (list B) :=
    match l with
    | [] => str_ok []
    | a :: l' =>
        match f a with
        | str_stop w => str_stop w
        | str_ok b =>
            match st_map f l' with
            | str_stop w => str_stop w
            | str_ok bs => str_ok (b :: bs)
            end
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* The images.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* The image of the generator g of Sigma_M(I1) (p = (g, its entity in
     T), an entry of its presentation's generators): h's image of g
     (its first entry in h), translated along M.
     CQL: gens = (gen1, t) ->
       f.trans(h.gens().apply(gen1, h.src().gens().get(gen1)).convert())
.convert();
     the entity arguments are not used here. *)
  Definition sigma_trans_gen (M : mp) (h : trS) (p : Gen1 * En2)
      : run (Gen1 * tmT2) :=
    let g := fst p in
    match Spec.base_transform.tf_gen_img Gen1_eq_dec h g with
    | None => str_stop (sts_missing (Spec.base_transform.tfm_gen g))
    | Some v =>
        match Spec.base_translate.map_trans_term
                V_eq_dec Fk1_eq_dec Att1_eq_dec M v with
        | Spec.base_translate.tr_err te => str_stop (sts_gen_trans g te)
        | Spec.base_translate.tr_ok u => str_ok (g, u)
        end
    end.

  (* The image of the labelled null s of Sigma_M(I1) (p = (s, its
     type), an entry of its presentation's labelled nulls): h's image
     of s (its first entry in h), translated along M.
     CQL: sks = (sk1, t) -> f.trans(h.sks().apply(sk1, t));
     the type argument is not used here. *)
  Definition sigma_trans_sk (M : mp) (h : trS) (p : Sk1 * Ty)
      : run (Sk1 * tmT2) :=
    let s := fst p in
    match Spec.base_transform.tf_sk_img Sk1_eq_dec h s with
    | None => str_stop (sts_missing (Spec.base_transform.tfm_sk s))
    | Some v =>
        match Spec.base_translate.map_trans_term
                V_eq_dec Fk1_eq_dec Att1_eq_dec M v with
        | Spec.base_translate.tr_err te => str_stop (sts_sk_trans s te)
        | Spec.base_translate.tr_ok u => str_ok (s, u)
        end
    end.

  (* ---------------------------------------------------------------- *)
  (* Sigma on a transform.                                             *)
  (* ---------------------------------------------------------------- *)

  (* Sigma along M of h: I1 -> I2.
     o1, d1, fuel1: the two divergence options, the entity-side decider
       over T and the step limit for the source side (CQL: options1,
       the first option block of `sigma F t {..} {..}`);
     o2, d2, fuel2: the same for the target side (CQL: options2, the
       second block).
     Order, as CQL's constructor: Sigma_M(I1) as tables, then
     Sigma_M(I2) as tables, then the image of every generator of
     Sigma_M(I1) in its presentation's order, then the image of every
     labelled null of Sigma_M(I1) in its presentation's order. The
     first step that stops is reported. *)
  Definition sigma_trans
      (o1 : Spec.base_diverge_guard.diverge_opts) (d1 : dec1) (fuel1 : nat)
      (o2 : Spec.base_diverge_guard.diverge_opts) (d2 : dec2) (fuel2 : nat)
      (M : mp) (h : trS) : run out :=
    match Spec.sigma_tables.sigma_tables
            V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
            Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h) with
    | Spec.sigma_tables.sgt_stop w => str_stop (sts_src w)
    | Spec.sigma_tables.sgt_ok s1 =>
    match Spec.sigma_tables.sigma_tables
            V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
            En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
            Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h) with
    | Spec.sigma_tables.sgt_stop w => str_stop (sts_dst w)
    | Spec.sigma_tables.sgt_ok s2 =>
    let P1 := Spec.sigma_tables.sgt_out_pres s1 in
    let P2 := Spec.sigma_tables.sgt_out_pres s2 in
    st_bind (st_map (sigma_trans_gen M h) (Spec.base_instance.inst_gens P1))
      (fun gs =>
    st_bind (st_map (sigma_trans_sk M h) (Spec.base_instance.inst_sks P1))
      (fun ss =>
       str_ok (mk_sigma_trans_out s1 s2
                 (Spec.base_transform.Build_transform P1 P2 gs ss))))
    end end.

End SigmaTrans.

Arguments st_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B} _ _.
Arguments st_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj A B} _ _.
Arguments sigma_trans_gen {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec Gen1_eq_dec M h p.
Arguments sigma_trans_sk {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Fk1_eq_dec Att1_eq_dec Sk1_eq_dec M h p.
Arguments sigma_trans {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec
  En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
  Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/sigma_trans.v.                    *)
(* ------------------------------------------------------------------ *)

(* What a finished answer is, exactly: Sigma_M of h's source as tables
   (source-side options, decider, step limit), Sigma_M of h's target as
   tables (target-side ones), and the transform between their
   presentations whose generator entries are, in order, the generators
   of Sigma_M(I1)'s presentation each with h's image translated along
   M, and whose labelled-null entries are, in order, the labelled nulls
   of that presentation each with h's image translated along M. *)
Definition sigma_trans_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : sigma_trans_out V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj),
    sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = str_ok o
    <->
    (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
        Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
       = Spec.sigma_tables.sgt_ok (sto_src o) /\
     Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
        Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
       = Spec.sigma_tables.sgt_ok (sto_dst o) /\
     Spec.base_transform.tf_src (sto_trans o)
       = Spec.sigma_tables.sgt_out_pres (sto_src o) /\
     Spec.base_transform.tf_dst (sto_trans o)
       = Spec.sigma_tables.sgt_out_pres (sto_dst o) /\
     Forall2
       (fun (p : Gen1 * En2)
            (q : Gen1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2
                          Gen2 Sk2 Obj) =>
          fst q = fst p /\
          exists v,
            Spec.base_transform.tf_gen_img Gen1_eq_dec h (fst p) = Some v /\
            Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
              = Spec.base_translate.tr_ok (snd q))
       (Spec.base_instance.inst_gens
          (Spec.sigma_tables.sgt_out_pres (sto_src o)))
       (Spec.base_transform.tf_gens (sto_trans o)) /\
     Forall2
       (fun (p : Sk1 * Ty)
            (q : Sk1 * Spec.base_instance.inst_term V Ty Sym Fk2 Att2
                         Gen2 Sk2 Obj) =>
          fst q = fst p /\
          exists v,
            Spec.base_transform.tf_sk_img Sk1_eq_dec h (fst p) = Some v /\
            Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
              = Spec.base_translate.tr_ok (snd q))
       (Spec.base_instance.inst_sks
          (Spec.sigma_tables.sgt_out_pres (sto_src o)))
       (Spec.base_transform.tf_sks (sto_trans o))).

(* A stop while computing Sigma_M of h's source is passed on unchanged,
   whatever its reason (presentation error, may diverge, saturation out
   of steps / refused / undecided, type algebra): the answer is
   sts_src w exactly when that computation stops with w. *)
Definition sigma_trans_src_stop_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (w : Spec.sigma_tables.sigma_tables_stop
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Obj),
    sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = str_stop (sts_src w)
    <->
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
        Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
      = Spec.sigma_tables.sgt_stop w.

(* The same for h's target, which is computed after the source: the
   answer is sts_dst w exactly when the source side finished and the
   target side stops with w. *)
Definition sigma_trans_dst_stop_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (w : Spec.sigma_tables.sigma_tables_stop
                V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen2 Sk2 Obj),
    sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = str_stop (sts_dst w)
    <->
    ((exists s1,
        Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
        Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
          = Spec.sigma_tables.sgt_ok s1) /\
     Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
        Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
       = Spec.sigma_tables.sgt_stop w).

(* CQL's rule, read off a finished answer: every generator g of h's
   source is sent to h's image of g translated along M
   (CQL: f.trans(h.gens().apply(gen1,...))). *)
Definition sigma_trans_gen_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : sigma_trans_out V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (g : Gen1),
    sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = str_ok o ->
    In g (map fst (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h))) ->
    exists v u,
      Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some v /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = Spec.base_translate.tr_ok u /\
      Spec.base_transform.tf_gen_img Gen1_eq_dec (sto_trans o) g = Some u.

(* The same for labelled nulls (CQL: f.trans(h.sks().apply(sk1, t))). *)
Definition sigma_trans_sk_img : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (o : sigma_trans_out V Ty Sym En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj)
         (s : Sk1),
    sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = str_ok o ->
    In s (map fst (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h))) ->
    exists v u,
      Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some v /\
      Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v = Spec.base_translate.tr_ok u /\
      Spec.base_transform.tf_sk_img Sk1_eq_dec (sto_trans o) s = Some u.

(* An image error is reported only for something that really failed: a
   generator or labelled null of h's source with no image under h, or
   one whose image gives that translation error. (Stops of the two
   sides are described exactly by the two _stop_iff statements.) *)
Definition sigma_trans_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                Gen1 Sk1 Gen2 Sk2 Obj)
         (e : sigma_trans_stop V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Ty_eq_dec
      Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M h
      = str_stop e ->
    match e with
    | sts_missing (Spec.base_transform.tfm_gen g) =>
        In g (map fst (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h))) /\
        Spec.base_transform.tf_gen_img Gen1_eq_dec h g = None
    | sts_missing (Spec.base_transform.tfm_sk s) =>
        In s (map fst (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h))) /\
        Spec.base_transform.tf_sk_img Sk1_eq_dec h s = None
    | sts_gen_trans g te =>
        In g (map fst (Spec.base_instance.inst_gens (Spec.base_transform.tf_src h))) /\
        exists v,
          Spec.base_transform.tf_gen_img Gen1_eq_dec h g = Some v /\
          Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
            = Spec.base_translate.tr_err te
    | sts_sk_trans s te =>
        In s (map fst (Spec.base_instance.inst_sks (Spec.base_transform.tf_src h))) /\
        exists v,
          Spec.base_transform.tf_sk_img Sk1_eq_dec h s = Some v /\
          Spec.base_translate.map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M v
            = Spec.base_translate.tr_err te
    | sts_src _ => True
    | sts_dst _ => True
    end.
