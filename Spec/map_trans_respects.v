(* Piece map-trans-respects: translation along a well-formed mapping keeps
   sorts, is total on well-sorted terms, and keeps provable equality.
   A bridge lemma with no paper item of its own. Its sources are the
   specs it connects and the paper's reading of a schema mapping
   as a morphism of presentations (def:ASig*, def:APr: "F(t) ~=_{E'}
   F(t') for each equation t = t' of E"; Remark collagefunctor: "a
   schema mapping acts as identity on the Type-side of the collages";
   Lean `Term.translate`, whose type keeps the sort, and
   `Provable.translateV`, which keeps provable equality, for any
   context).

   Given a mapping M: S -> T (S = map_src M, T = map_dst M), a schema
   term t over S (no generators, no labelled nulls) and a context G over
   S whose entities all have images (its image context G2: the same
   variables in the same order, types kept, each entity e replaced by
   its image):
     (a) map_trans_sorted: if t has sort s in G over S, then the
         translation of t along M is defined (tr_ok u), s has an image
         s2 (a type is kept, an entity goes to its image), and u has
         sort s2 in G2 over T;
     (b) map_trans_provable: if t and t' are provably equal in G over
         S and translate to u and u', then u and u' are provably equal
         in G2 over T.
   Sorts and provable equality are those of sigma-types-iff, with every
   external value a constant (vals_sort, vals_eq over sch_col).
   (c), (d) map_trans_sorted_obs, map_trans_eq_obs: the same for the
   one-variable context (v: c) and type-sorted terms, written exactly
   as sigma-types-iff's bridges br_tr_sorted and br_tr_eq ask.
   Hypotheses, each a conjunct of sigma_types_setting: map_wf (shape),
   one typeside, and, for (b) and (d), map_respects_eqs with
   target_equal.
   Not here: translating instances (sigma-pres), saturation and type
   algebras, the unit map (br_commute), the other form of the equation
   condition (sigma-pointwise's lit_provable).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_mapping_check Spec.base_mapping_eqs
  Spec.base_talg Spec.sigma_types_iff.

Set Warnings "-register-all".


(* ------------------------------------------------------------------ *)
(* Images of sorts and of contexts along M.                            *)
(* ------------------------------------------------------------------ *)

Section Images.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj : Type}.

  Variable En1_eq_dec : forall x y : En1, {x = y} + {x <> y}.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

  (* The image of a sort along M (paper: F_col on objects of the
     collage, the identity on the type side): a type is kept; an entity
     goes to its image (map_en_img). None when the entity has no
     image. *)
  Definition sort_img (M : mp) (s : Ty + En1) : option (Ty + En2) :=
    match s with
    | inl ty => Some (inl ty)
    | inr e =>
        match map_en_img En1_eq_dec M e with
        | Some e2 => Some (inr e2)
        | None => None
        end
    end.

  (* The image of a context along M (paper Remark SigmaIpresent:
     F(Gamma) = (x1: F_col(s1),..., xn: F_col(sn))): the same
     variables in the same order, each sort replaced by its image.
     None when some entity of the context has no image. *)
  Fixpoint ctx_img (M : mp) (G : dp_ctx V Ty En1) {struct G}
      : option (dp_ctx V Ty En2) :=
    match G with
    | [] => Some []
    | (x, s) :: G' =>
        match sort_img M s, ctx_img M G' with
        | Some s2, Some G2 => Some ((x, s2) :: G2)
        | _, _ => None
        end
    end.

End Images.

Arguments sort_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} En1_eq_dec M s.
Arguments ctx_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj} En1_eq_dec M G.

(* ------------------------------------------------------------------ *)
(* (a) Translation keeps sorts and is total on well-sorted terms, in   *)
(*     any context whose entities have images.                         *)
(* ------------------------------------------------------------------ *)

Definition map_trans_sorted : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_wf java_tys obj_test fk_var M ->
    sch_ts (map_src M) = sch_ts (map_dst M) ->
    forall (G : dp_ctx V Ty En1) (G2 : dp_ctx V Ty En2)
           (t : sch_term V Ty Sym Fk1 Att1 Obj) (s : Ty + En1),
      ctx_img En1_eq_dec M G = Some G2 ->
      vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Obj_eq_dec En1_eq_dec (sch_col (map_src M)) G t = Some s ->
      exists (u : sch_term V Ty Sym Fk2 Att2 Obj) (s2 : Ty + En2),
        map_trans_term (Gen := Empty_set) (Sk := Empty_set)
          V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok u
        /\ sort_img En1_eq_dec M s = Some s2
        /\ vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
             Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
             Obj_eq_dec En2_eq_dec (sch_col (map_dst M)) G2 u = Some s2.

(* ------------------------------------------------------------------ *)
(* (b) Translation keeps provable equality, in any context whose       *)
(*     entities have images.                                           *)
(* ------------------------------------------------------------------ *)

Definition map_trans_provable : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_wf java_tys obj_test fk_var M ->
    sch_ts (map_src M) = sch_ts (map_dst M) ->
    map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      (target_equal V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec Obj_eq_dec M) M ->
    forall (G : dp_ctx V Ty En1) (G2 : dp_ctx V Ty En2)
           (t t' : sch_term V Ty Sym Fk1 Att1 Obj)
           (u u' : sch_term V Ty Sym Fk2 Att2 Obj),
      ctx_img En1_eq_dec M G = Some G2 ->
      map_trans_term (Gen := Empty_set) (Sk := Empty_set)
        V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok u ->
      map_trans_term (Gen := Empty_set) (Sk := Empty_set)
        V_eq_dec Fk1_eq_dec Att1_eq_dec M t' = tr_ok u' ->
      vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Obj_eq_dec En1_eq_dec (sch_col (map_src M)) G t t' ->
      vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Spec.base_talg.empty_set_eq_dec Spec.base_talg.empty_set_eq_dec
        Obj_eq_dec En2_eq_dec (sch_col (map_dst M)) G2 u u'.

(* ------------------------------------------------------------------ *)
(* (c), (d) The two bridges of sigma-types-iff, word for word after    *)
(* unfolding its abbreviations trS, sortS, sortT, eqS, eqT: the        *)
(* context (v: c) over S, (v: c2) over T, c2 the image of c, and     *)
(* terms of a type tau.                                                *)
(* ------------------------------------------------------------------ *)

(* br_tr_sorted: translation is total on observables and keeps the
   type. *)
Definition map_trans_sorted_obs : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_wf java_tys obj_test fk_var M ->
    sch_ts (map_src M) = sch_ts (map_dst M) ->
    forall (c : En1) (c2 : En2) (v : V) (tau : Ty)
           (t : sch_term V Ty Sym Fk1 Att1 Obj),
      map_en_img En1_eq_dec M c = Some c2 ->
      obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Obj_eq_dec En1_eq_dec (map_src M) v c t = Some (inl tau) ->
      exists u,
        map_trans_term (Gen := Empty_set) (Sk := Empty_set)
          V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok u
        /\ obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
             Obj_eq_dec En2_eq_dec (map_dst M) v c2 u = Some (inl tau).

(* br_tr_eq: translation keeps provable equality of observables. *)
Definition map_trans_eq_obs : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V)
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj),
    map_wf java_tys obj_test fk_var M ->
    sch_ts (map_src M) = sch_ts (map_dst M) ->
    map_respects_eqs V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      (target_equal V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
         Att2_eq_dec Obj_eq_dec M) M ->
    forall (c : En1) (c2 : En2) (v : V) (tau : Ty)
           (t t' : sch_term V Ty Sym Fk1 Att1 Obj)
           (u u' : sch_term V Ty Sym Fk2 Att2 Obj),
      map_en_img En1_eq_dec M c = Some c2 ->
      obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Obj_eq_dec En1_eq_dec (map_src M) v c t = Some (inl tau) ->
      obs_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Obj_eq_dec En1_eq_dec (map_src M) v c t' = Some (inl tau) ->
      map_trans_term (Gen := Empty_set) (Sk := Empty_set)
        V_eq_dec Fk1_eq_dec Att1_eq_dec M t = tr_ok u ->
      map_trans_term (Gen := Empty_set) (Sk := Empty_set)
        V_eq_dec Fk1_eq_dec Att1_eq_dec M t' = tr_ok u' ->
      obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Obj_eq_dec En1_eq_dec (map_src M) v c t t' ->
      obs_equal V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
        Obj_eq_dec En2_eq_dec (map_dst M) v c2 u u'.
