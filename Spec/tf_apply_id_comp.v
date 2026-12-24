(* Piece tf-apply-id-comp: applying the identity transform and a
   composite transform to a term.
     - Applying tf_id I to a term, when it succeeds, gives the term
       back; and it does succeed when every generator and labelled null
       of the term is declared in I.
       Lean: Term.subst_id, "Substitution is unital: t[x:= x] = t".
       CQL: IdentityTransform, gens = (gen, t) -> Term.Gen(gen),
       sks = (sk, t) -> Term.Sk(sk), read by Transform.trans.
     - When tf_comp t u = inl c, applying c to a term, when it succeeds,
       gives what applying t and then u gives; and for a term whose
       generators and labelled nulls are all declared in t's source,
       applying c does succeed, as do t and then u, with the same
       answer.
       Lean: Term.subst_subst, "(t.subst tau).subst sigma =
       t.subst (sigma.comp tau)". CQL: ComposeTransform,
       gens = (gen1, t) -> t2.trans(t1.gens().apply(gen1, t)), "Compose
       two morphism from left to right": t first, then u.
   Only named propositions here, no proofs and no new definitions; they
   speak of the tf_apply (base_transform.v) and the tf_id,
   tf_comp, tm_names_in (base_transform_id_comp.v), written with their
   full names.*)

From Stdlib Require Import List.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_transform Spec.base_transform_id_comp.

(* ------------------------------------------------------------------ *)
(* Propositions (to be proved in Proofs/tf_apply_id_comp.v).           *)
(* ------------------------------------------------------------------ *)

(* Applying the identity on I to a term x, when it succeeds, gives x
   back. (It fails, with the first undeclared name, on a term holding a
   generator or labelled null not declared in I; see the next
   proposition for when it succeeds.) *)
Definition tf_apply_id : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (x y : Spec.base_instance.inst_term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
      (Spec.base_transform_id_comp.tf_id I) x = inl y ->
    y = x.

(* Applying the identity on I to a term x whose generators and labelled
   nulls are all declared in I succeeds and gives x. *)
Definition tf_apply_id_total : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (I : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (x : Spec.base_instance.inst_term V Ty Sym Fk Att Gen Sk Obj),
    Spec.base_transform_id_comp.tm_names_in
      (Spec.base_instance.inst_gens I) (Spec.base_instance.inst_sks I) x ->
    Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec
      (Spec.base_transform_id_comp.tf_id I) x = inl x.

(* When the composite c of t and u exists, applying c to a term x, when
   it succeeds with y, is applying t and then u: applying t to x
   succeeds with some x', and applying u to x' succeeds with y. *)
Definition tf_apply_comp : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec :
            forall I J : Spec.base_instance.inst_pres
                           V Ty En Sym Fk Att Gen2 Sk2 Obj,
              {I = J} + {I <> J})
         (t : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
         (x : Spec.base_instance.inst_term V Ty Sym Fk Att Gen1 Sk1 Obj)
         (y : Spec.base_instance.inst_term V Ty Sym Fk Att Gen3 Sk3 Obj),
    Spec.base_transform_id_comp.tf_comp
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
      = inl c ->
    Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec c x = inl y ->
    exists x',
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t x = inl x' /\
      Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u x' = inl y.

(* When the composite c of t and u exists, and every generator and
   labelled null of the term x is declared in t's source: applying t to
   x succeeds with some x', applying u to x' succeeds with some y, and
   applying c to x succeeds with the same y. *)
Definition tf_apply_comp_total : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj : Type)
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Pres2_eq_dec :
            forall I J : Spec.base_instance.inst_pres
                           V Ty En Sym Fk Att Gen2 Sk2 Obj,
              {I = J} + {I <> J})
         (t : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (u : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform
                V Ty En Sym Fk Att Gen1 Sk1 Gen3 Sk3 Obj)
         (x : Spec.base_instance.inst_term V Ty Sym Fk Att Gen1 Sk1 Obj),
    Spec.base_transform_id_comp.tf_comp
      Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Pres2_eq_dec t u
      = inl c ->
    Spec.base_transform_id_comp.tm_names_in
      (Spec.base_instance.inst_gens (Spec.base_transform.tf_src t))
      (Spec.base_instance.inst_sks (Spec.base_transform.tf_src t)) x ->
    exists x' y,
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec t x = inl x' /\
      Spec.base_transform.tf_apply Gen2_eq_dec Sk2_eq_dec u x' = inl y /\
      Spec.base_transform.tf_apply Gen1_eq_dec Sk1_eq_dec c x = inl y.
