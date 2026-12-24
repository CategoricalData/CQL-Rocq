(* Piece base-transform-id-comp: the identity transform on an instance
   presentation, and the composite of two transforms.
     - tf_id I: I -> I sends each generator of I to itself and each
       labelled null of I to itself.  CQL: identity I (IdentityTransform).
     - tf_comp t u, for t: I -> J and u: J -> K, is the transform
       I -> K whose image of a source name is t's image with u's images
       put in for J's generators and labelled nulls.  CQL: [ t; u ]
       (ComposeTransform: "Compose two morphism from left to right").
       It refuses when t's target is not u's source, and when an image
       it needs is missing; it returns an error value then.
     - ttf, ttf_id, ttf_comp: the same with each transform carrying the
       instance expressions CQL types it with (source, target).
       ttf_comp first compares t's target expression with u's source
       expression, as CQL's typing does (for instance variables, by
       name), then runs tf_comp.
   Then the laws, as named propositions (no proofs here): what the
   identity and the composite hold, that composing needs t's target to
   be u's source, the two unit laws and associativity.
   Equality of transforms used by the laws (tf_same): same source, same
   target, and the same image for every declared source generator and
   labelled null.
   Not here: `include I J`, checking the shape of a transform or that it
   respects equations (CQL validates neither the identity nor the
   composite).
   Sources: paper
   `def:context_morphism`, `def:presented_algebra`, `inst_collage`; Lean
   `CtxHom.id`, `CtxHom.comp`, `Cxt.category`, `AlgPres.category`; CQL
   `TransExpId`, `IdentityTransform`, `TransExpCompose`,
   `ComposeTransform`, `Transform.trans`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_transform.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* The identity transform.                                             *)
(* ------------------------------------------------------------------ *)

Section TransformId.

  Variables V Ty En Sym Fk Att Gen Sk Obj : Type.

  (* The identity transform on I: source and target are I; each
     generator g of I (an entry of inst_gens I) has image t_gen g, each
     labelled null s of I has image t_sk s. One entry per entry of I,
     in I's order.
     CQL: IdentityTransform(I, Optional.empty()):
       gens = (gen, t) -> Term.Gen(gen), sks = (sk, t) -> Term.Sk(sk),
       src() = dst() = I. *)
  Definition tf_id (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj :=
    Build_transform I I
      (map (fun p : Gen * En => (fst p, t_gen (fst p))) (inst_gens I))
      (map (fun p : Sk * Ty => (fst p, t_sk (fst p))) (inst_sks I)).

End TransformId.

Arguments tf_id {V Ty En Sym Fk Att Gen Sk Obj} _.

(* ------------------------------------------------------------------ *)
(* Composition.                                                        *)
(* ------------------------------------------------------------------ *)

(* Why composing t: I -> J with u: J' -> K can fail.
     tce_mismatch       t's target J is not u's source J'.
                        CQL: "Anomaly: in compose transform, dst of t1
                        is... but src of t2 is...".
     tce_no_image m     m names a generator (tfm_gen) or labelled null
                        (tfm_sk) of I that has no image in t.
     tce_bad_image m m' t's image of the source name m holds the name
                        m' of J, which has no image in u.
   The first fault found is reported: mismatch first, then the
   generators of I in I's order, then the labelled nulls of I in I's
   order; inside one image, the order of tf_apply (left to right). *)
Inductive tc_error (Gen1 Sk1 Gen2 Sk2 : Type) : Type :=
| tce_mismatch
| tce_no_image  (m : tf_missing Gen1 Sk1)
| tce_bad_image (m : tf_missing Gen1 Sk1) (m' : tf_missing Gen2 Sk2).

Arguments tce_mismatch {Gen1 Sk1 Gen2 Sk2}.
Arguments tce_no_image {Gen1 Sk1 Gen2 Sk2} m.
Arguments tce_bad_image {Gen1 Sk1 Gen2 Sk2} m m'.

Section TransformComp.

  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type.

  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  (* Equality of the middle instance presentations (t's target, u's
     source). CQL compares t1.dst() with t2.src(). *)
  Variable Pres2_eq_dec :
    forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj, {I = J} + {I <> J}.

  Let tf12 : Type := transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.
  Let tf23 : Type := transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj.
  Let tf13 : Type := transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj.
  Let term3 : Type := inst_term V Ty Sym Fk Att Gen3 Sk3 Obj.
  Let err : Type := tc_error Gen1 Sk1 Gen2 Sk2.

  (* The composite's image list for the generators gs (each with its
     entity): for each g, t's image of g with u applied to it.
     CQL: gens = (gen1, t) -> t2.trans(t1.gens().apply(gen1, t)). *)
  Fixpoint tc_gens (t : tf12) (u : tf23) (gs : list (Gen1 * En))
    : list (Gen1 * term3) + err :=
    match gs with
    | [] => inl []
    | (g, _) :: gs' =>
        match tf_gen_img Gen1_eq_dec t g with
        | None => inr (tce_no_image (tfm_gen g))
        | Some v =>
            match tf_apply Gen2_eq_dec Sk2_eq_dec u v with
            | inr m' => inr (tce_bad_image (tfm_gen g) m')
            | inl w =>
                match tc_gens t u gs' with
                | inl l => inl ((g, w) :: l)
                | inr e => inr e
                end
            end
        end
    end.

  (* The same for the labelled nulls ss (each with its type).
     CQL: sks = (sk1, t) -> t2.trans(t1.sks().apply(sk1, t)). *)
  Fixpoint tc_sks (t : tf12) (u : tf23) (ss : list (Sk1 * Ty))
    : list (Sk1 * term3) + err :=
    match ss with
    | [] => inl []
    | (s, _) :: ss' =>
        match tf_sk_img Sk1_eq_dec t s with
        | None => inr (tce_no_image (tfm_sk s))
        | Some v =>
            match tf_apply Gen2_eq_dec Sk2_eq_dec u v with
            | inr m' => inr (tce_bad_image (tfm_sk s) m')
            | inl w =>
                match tc_sks t u ss' with
                | inl l => inl ((s, w) :: l)
                | inr e => inr e
                end
            end
        end
    end.

  (* The composite of t: I -> J and u: J -> K, a transform I -> K, or
     the first fault. One entry per generator and labelled null of I,
     in I's order.
     CQL: [ t; u ], ComposeTransform(t1 = t, t2 = u): src() = t1.src(),
     dst() = t2.dst(). *)
  Definition tf_comp (t : tf12) (u : tf23) : tf13 + err :=
    if Pres2_eq_dec (tf_dst t) (tf_src u) then
      match tc_gens t u (inst_gens (tf_src t)) with
      | inr e => inr e
      | inl gs =>
          match tc_sks t u (inst_sks (tf_src t)) with
          | inr e => inr e
          | inl ss => inl (Build_transform (tf_src t) (tf_dst u) gs ss)
          end
      end
    else inr tce_mismatch.

End TransformComp.

Arguments tc_gens {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj} _ _ _ _ _ _.
Arguments tc_sks {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj} _ _ _ _ _ _.
Arguments tf_comp {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj} _ _ _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* What the laws are stated with.                                      *)
(* ------------------------------------------------------------------ *)

Section LawWords.

  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.

  Let tf : Type := transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  (* Every generator and labelled null of the term t is declared in the
     lists gs, ss. A variable and an external value hold none. *)
  Definition tm_names_in (gs : list (Gen2 * En)) (ss : list (Sk2 * Ty))
      (t : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj) : Prop :=
    term_fold (X := Prop)
      (fun _ => True)
      (fun _ _ => True)
      (fun _ ps => fold_right and True ps)
      (fun _ p => p)
      (fun _ p => p)
      (fun g => has_key gs g)
      (fun s => has_key ss s)
      t.

  (* Every generator and labelled null of T's source has an image. *)
  Definition tf_total (T : tf) : Prop :=
    (forall g, has_key (inst_gens (tf_src T)) g ->
       exists v, tf_gen_img Gen1_eq_dec T g = Some v) /\
    (forall s, has_key (inst_sks (tf_src T)) s ->
       exists v, tf_sk_img Sk1_eq_dec T s = Some v).

  (* The image of every generator and labelled null of T's source uses
     only generators and labelled nulls declared in T's target. *)
  Definition tf_names_in_dst (T : tf) : Prop :=
    (forall g v, has_key (inst_gens (tf_src T)) g ->
       tf_gen_img Gen1_eq_dec T g = Some v ->
       tm_names_in (inst_gens (tf_dst T)) (inst_sks (tf_dst T)) v) /\
    (forall s v, has_key (inst_sks (tf_src T)) s ->
       tf_sk_img Sk1_eq_dec T s = Some v ->
       tm_names_in (inst_gens (tf_dst T)) (inst_sks (tf_dst T)) v).

  (* T and T' are the same transform: same source, same target, and
     the same image (or the same lack of one) for every generator and
     labelled null declared in the source. *)
  Definition tf_same (T T' : tf) : Prop :=
    tf_src T = tf_src T' /\ tf_dst T = tf_dst T' /\
    (forall g, has_key (inst_gens (tf_src T)) g ->
       tf_gen_img Gen1_eq_dec T g = tf_gen_img Gen1_eq_dec T' g) /\
    (forall s, has_key (inst_sks (tf_src T)) s ->
       tf_sk_img Sk1_eq_dec T s = tf_sk_img Sk1_eq_dec T' s).

End LawWords.

Arguments tm_names_in {V Ty En Sym Fk Att Gen2 Sk2 Obj} _ _ _.
Arguments tf_total {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _.
Arguments tf_names_in_dst {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _.
Arguments tf_same {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _ _.

(* ------------------------------------------------------------------ *)
(* Transforms as CQL types them: with their instance expressions.       *)
(* ------------------------------------------------------------------ *)

(* CQL checks the middle of [ t; u ] twice. At typing
   (TransExpCompose.type) it compares the instance expressions
   "l.second.equals(r.first)": the expression naming t's target and
   the one naming u's source. For instance variables that is equality
   of the variable names (InstExpVar.equals); expressions of different
   kinds are never equal ("getClass() != obj.getClass()"). Only after
   that does evaluation (ComposeTransform) compare the instances
   themselves, which tf_comp models by comparing presentations.
   A transform as CQL types it is therefore a pair of instance
   expressions (source, target) together with the transform. The
   expressions are values of a type IE with a decider given by the
   caller (encoding 12 of statement.md).
     ttf_src_exp  the expression of the source.  CQL: type(G).first
     ttf_dst_exp  the expression of the target.  CQL: type(G).second
     ttf_tf       the transform.                 CQL: eval(...) *)
Record ttf (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type) : Type :=
  Build_ttf {
    ttf_src_exp : IE;
    ttf_dst_exp : IE;
    ttf_tf      : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj
  }.

Arguments ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : clear implicits.
Arguments Build_ttf {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _ _ _.
Arguments ttf_src_exp {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments ttf_dst_exp {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.
Arguments ttf_tf {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj} _.

(* The identity on the instance named by the expression e, whose
   presentation is I. CQL: identity e, TransExpId.type returns
   "new Pair<>(inst, inst)": e is both source and target expression. *)
Definition ttf_id {IE V Ty En Sym Fk Att Gen Sk Obj : Type}
    (e : IE) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
    : ttf IE V Ty En Sym Fk Att Gen Sk Gen Sk Obj :=
  Build_ttf e e (tf_id I).

Section TypedComp.

  Variables IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type.

  (* Equality of instance expressions. CQL: InstExp.equals. *)
  Variable IE_eq_dec : forall x y : IE, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Pres2_eq_dec :
    forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj, {I = J} + {I <> J}.

  (* [ t; u ] as CQL runs it: first the typing check on expressions
     (unequal: tce_mismatch, before anything is evaluated), then
     tf_comp on the transforms (the evaluation check on the middle
     presentations, then the images). The composite's expressions are
     t's source and u's target.
     CQL: TransExpCompose.type: "if (!l.second.equals(r.first))" throws;
     else "return new Pair<>(l.first, r.second)"; eval0 builds
     "new ComposeTransform<>(t1.eval(env, false), t2.eval(env, false))". *)
  Definition ttf_comp
      (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
      (u : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
      : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj
        + tc_error Gen1 Sk1 Gen2 Sk2 :=
    if IE_eq_dec (ttf_dst_exp t) (ttf_src_exp u) then
      match tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec
              (ttf_tf t) (ttf_tf u) with
      | inl c => inl (Build_ttf (ttf_src_exp t) (ttf_dst_exp u) c)
      | inr e => inr e
      end
    else inr tce_mismatch.

End TypedComp.

Arguments ttf_comp {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj}
  _ _ _ _ _ _ _ _.

(* Two typed transforms are the same: same source and target
   expressions, and tf_same on the transforms. *)
Definition ttf_same {IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (T T' : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) : Prop :=
  ttf_src_exp T = ttf_src_exp T' /\ ttf_dst_exp T = ttf_dst_exp T' /\
  tf_same Gen1_eq_dec Sk1_eq_dec (ttf_tf T) (ttf_tf T').

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved in Proofs/base_transform_id_comp.v).     *)
(* ------------------------------------------------------------------ *)


(* The identity's images. Its source and target are I; a generator g
   declared in I has image t_gen g, a labelled null s declared in I has
   image t_sk s; a name not declared in I has no image. *)
Definition tf_id_images : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj),
    tf_src (tf_id I) = I /\ tf_dst (tf_id I) = I /\
    (forall g, has_key (inst_gens I) g ->
       tf_gen_img Gen_eq_dec (tf_id I) g = Some (t_gen g)) /\
    (forall g, ~ has_key (inst_gens I) g ->
       tf_gen_img Gen_eq_dec (tf_id I) g = None) /\
    (forall s, has_key (inst_sks I) s ->
       tf_sk_img Sk_eq_dec (tf_id I) s = Some (t_sk s)) /\
    (forall s, ~ has_key (inst_sks I) s ->
       tf_sk_img Sk_eq_dec (tf_id I) s = None).

(* Composing needs t's target to be u's source: a composite exists only
   then. *)
Definition tf_comp_needs_match : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
         (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj),
    tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
      = inl c ->
    tf_dst t = tf_src u.

(* The mismatch refusal is given exactly when t's target is not u's
   source. *)
Definition tf_comp_mismatch_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj),
    tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
      = inr tce_mismatch
    <-> tf_dst t <> tf_src u.

(* What a composite holds: source t's source, target u's target, and for
   each generator and labelled null declared in the source, t's image
   with u applied to it. *)
Definition tf_comp_images : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
         (c : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj),
    tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
      = inl c ->
    tf_src c = tf_src t /\ tf_dst c = tf_dst u /\
    (forall g, has_key (inst_gens (tf_src t)) g ->
       exists v w, tf_gen_img Gen1_eq_dec t g = Some v /\
                   tf_apply Gen2_eq_dec Sk2_eq_dec u v = inl w /\
                   tf_gen_img Gen1_eq_dec c g = Some w) /\
    (forall s, has_key (inst_sks (tf_src t)) s ->
       exists v w, tf_sk_img Sk1_eq_dec t s = Some v /\
                   tf_apply Gen2_eq_dec Sk2_eq_dec u v = inl w /\
                   tf_sk_img Sk1_eq_dec c s = Some w).

(* When composing succeeds: t's target is u's source, every declared
   source name has an image in t and in u, and t's images use only
   names declared in its target. Then the composite exists, every
   declared source name has an image in it, and if u's images use only
   names declared in u's target, so do the composite's. *)
Definition tf_comp_defined : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj),
    tf_dst t = tf_src u ->
    tf_total Gen1_eq_dec Sk1_eq_dec t ->
    tf_names_in_dst Gen1_eq_dec Sk1_eq_dec t ->
    tf_total Gen2_eq_dec Sk2_eq_dec u ->
    exists c,
      tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
        = inl c /\
      tf_total Gen1_eq_dec Sk1_eq_dec c /\
      (tf_names_in_dst Gen2_eq_dec Sk2_eq_dec u ->
       tf_names_in_dst Gen1_eq_dec Sk1_eq_dec c).

(* Left unit law: the identity on t's source, then t, is t. Holds when
   every declared source name has an image in t. *)
Definition tf_comp_id_left : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Pres1_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_total Gen1_eq_dec Sk1_eq_dec t ->
    exists c,
      tf_comp Gen1_eq_dec Sk1_eq_dec Gen1_eq_dec Sk1_eq_dec Pres1_eq_dec
              (tf_id (tf_src t)) t = inl c /\
      tf_same Gen1_eq_dec Sk1_eq_dec c t.

(* Right unit law: t, then the identity on t's target, is t. Holds when
   every declared source name has an image in t and t's images use only
   names declared in its target. *)
Definition tf_comp_id_right : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_total Gen1_eq_dec Sk1_eq_dec t ->
    tf_names_in_dst Gen1_eq_dec Sk1_eq_dec t ->
    exists c,
      tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec
              t (tf_id (tf_dst t)) = inl c /\
      tf_same Gen1_eq_dec Sk1_eq_dec c t.

(* Associativity: for t: I -> J, u: J -> K, v: K -> L, whenever the
   four composites [t; u], [[t; u]; v], [u; v], [t; [u; v]] all
   exist, the two ways round give the same transform. (They all exist
   under the hypotheses of tf_comp_defined, for t, u and v.) *)
Definition tf_comp_assoc : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Gen4 Sk4 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (Pres3_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen3 Sk3 Obj,
                           {I = J} + {I <> J})
         (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : transform V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
         (v : transform V Ty En Sym Fk Att Gen3 Sk3 Gen4 Sk4 Obj)
         (tu : transform V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
         (uv : transform V Ty En Sym Fk Att Gen2 Sk2 Gen4 Sk4 Obj)
         (l r : transform V Ty En Sym Fk Att Gen1 Sk1 Gen4 Sk4 Obj),
    tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
      = inl tu ->
    tf_comp Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec Pres3_eq_dec tu v
      = inl l ->
    tf_comp Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Pres3_eq_dec u v
      = inl uv ->
    tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t uv
      = inl r ->
    tf_same Gen1_eq_dec Sk1_eq_dec l r.

(* ------------------------------------------------------------------ *)
(* Propositions on the typed composite ttf_comp.                       *)
(* ------------------------------------------------------------------ *)

(* The typing check: if t's target expression is not u's source
   expression, [ t; u ] is refused with tce_mismatch, whatever the
   transforms are. *)
Definition ttf_comp_typing : Prop :=
  forall (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (IE_eq_dec : forall x y : IE, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj),
    ttf_dst_exp t <> ttf_src_exp u ->
    ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
             Pres2_eq_dec t u = inr tce_mismatch.

(* Past the typing check, [ t; u ] is tf_comp on the transforms, the
   composite carrying t's source expression and u's target expression;
   tf_comp's errors are passed on unchanged. *)
Definition ttf_comp_eval : Prop :=
  forall (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (IE_eq_dec : forall x y : IE, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj),
    ttf_dst_exp t = ttf_src_exp u ->
    ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
             Pres2_eq_dec t u
    = match tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec
              (ttf_tf t) (ttf_tf u) with
      | inl c => inl (Build_ttf (ttf_src_exp t) (ttf_dst_exp u) c)
      | inr e => inr e
      end.

(* The mismatch refusal is given exactly when the expressions differ
   or, failing that, the middle presentations differ. *)
Definition ttf_comp_mismatch_iff : Prop :=
  forall (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (IE_eq_dec : forall x y : IE, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj),
    ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
             Pres2_eq_dec t u = inr tce_mismatch
    <-> (ttf_dst_exp t <> ttf_src_exp u \/
         tf_dst (ttf_tf t) <> tf_src (ttf_tf u)).

(* Left unit law, typed: identity on t's source expression and source
   presentation, then t, is t. Holds when every declared source name
   has an image in t. *)
Definition ttf_comp_id_left : Prop :=
  forall (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (IE_eq_dec : forall x y : IE, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Pres1_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj,
                           {I = J} + {I <> J})
         (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_total Gen1_eq_dec Sk1_eq_dec (ttf_tf t) ->
    exists c,
      ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen1_eq_dec Sk1_eq_dec
               Pres1_eq_dec (ttf_id (ttf_src_exp t) (tf_src (ttf_tf t))) t
        = inl c /\
      ttf_same Gen1_eq_dec Sk1_eq_dec c t.

(* Right unit law, typed: t, then the identity on t's target expression
   and target presentation, is t. Holds when every declared source name
   has an image in t and t's images use only names of its target. *)
Definition ttf_comp_id_right : Prop :=
  forall (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
         (IE_eq_dec : forall x y : IE, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_total Gen1_eq_dec Sk1_eq_dec (ttf_tf t) ->
    tf_names_in_dst Gen1_eq_dec Sk1_eq_dec (ttf_tf t) ->
    exists c,
      ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
               Pres2_eq_dec t (ttf_id (ttf_dst_exp t) (tf_dst (ttf_tf t)))
        = inl c /\
      ttf_same Gen1_eq_dec Sk1_eq_dec c t.

(* Associativity, typed: whenever the four composites [t; u],
   [[t; u]; v], [u; v], [t; [u; v]] all exist, the two ways round
   give the same typed transform. *)
Definition ttf_comp_assoc : Prop :=
  forall (IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Gen4 Sk4 Obj : Type)
         (IE_eq_dec : forall x y : IE, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Pres2_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj,
                           {I = J} + {I <> J})
         (Pres3_eq_dec : forall I J : inst_pres V Ty En Sym Fk Att Gen3 Sk3 Obj,
                           {I = J} + {I <> J})
         (t : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
         (v : ttf IE V Ty En Sym Fk Att Gen3 Sk3 Gen4 Sk4 Obj)
         (tu : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
         (uv : ttf IE V Ty En Sym Fk Att Gen2 Sk2 Gen4 Sk4 Obj)
         (l r : ttf IE V Ty En Sym Fk Att Gen1 Sk1 Gen4 Sk4 Obj),
    ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
             Pres2_eq_dec t u = inl tu ->
    ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec
             Pres3_eq_dec tu v = inl l ->
    ttf_comp IE_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec
             Pres3_eq_dec u v = inl uv ->
    ttf_comp IE_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
             Pres2_eq_dec t uv = inl r ->
    ttf_same Gen1_eq_dec Sk1_eq_dec l r.
