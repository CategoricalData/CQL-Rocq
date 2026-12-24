(* Piece sigma-pres: Sigma on presentations.
   Given a mapping M from a source schema S to a target schema T and an
   instance presentation I (meant to be over S), the presentation of
   Sigma_M(I) over T:
     - its schema is M's target;
     - the same generators, each with the image under M of its entity;
     - the same labelled nulls, with the same types;
     - each equation of I, both sides translated along M
       (map_trans_term of base_translate.v).
   When a generator's entity has no image in M, or a side of an
   equation does not translate, the answer is an error value, naming
   what failed; no presentation is made up.
   Not here: the check that I is over M's source schema; saturation and
   the tables; consistency; transforms; options.
   Sources: paper Remark `SigmaIpresent`;
   Lean `AlgPresentation.mapK`, `remark_7_5`; CQL `SigmaInstance`
   constructor, `InstExpSigma.eval0`, `Mapping.trans`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_typeside
  Spec.base_term_type Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance.

Section SigmaPres.

  (* V, Ty, Sym, En1, Fk1, Att1, En2, Fk2, Att2, Obj as in
     base_mapping.v; Gen, Sk the generators and labelled nulls of the
     instance, kept unchanged. *)
  Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.

  Local Abbreviation mp := (mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation eq1 := (inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation eq2 := (inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj).
  Local Abbreviation pres1 := (inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation pres2 := (inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj).

  (* Why there is no presentation. *)
  Inductive sigma_error : Type :=
  | se_no_en_image (g : Gen) (e : En1)
      (* the generator g has entity e, and e has no entry in map_ens
         (CQL: F.ens.get(e) is null) *)
  | se_eq_lhs (q : eq1) (te : trans_error Fk1 Att1)
      (* the left side of the equation q does not translate *)
  | se_eq_rhs (q : eq1) (te : trans_error Fk1 Att1).
      (* the left side of q translates, its right side does not *)

  (* The answer. *)
  Inductive sigma_result : Type :=
  | sp_ok (J : pres2)
  | sp_err (e : sigma_error).

  (* The generators: each entry (g, e) becomes (g, image of e), in the
     same order.  CQL: col.gens().put(gen, F.ens.get(I.gens().get(gen))).
     The first entry whose entity has no image is reported. *)
  Fixpoint sigma_gens (M : mp) (l : list (Gen * En1)) {struct l}
    : sum (list (Gen * En2)) sigma_error :=
    match l with
    | [] => inl []
    | (g, e) :: l' =>
        match map_en_img En1_eq_dec M e with
        | None => inr (se_no_en_image g e)
        | Some e' =>
            match sigma_gens M l' with
            | inr err => inr err
            | inl gs => inl ((g, e') :: gs)
            end
        end
    end.

  (* One equation: both sides translated, left first.
     CQL: aa = F.trans(a); bb = F.trans(b). *)
  Definition sigma_eq (M : mp) (q : eq1) : sum eq2 sigma_error :=
    match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) with
    | tr_err te => inr (se_eq_lhs q te)
    | tr_ok a =>
        match map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) with
        | tr_err te => inr (se_eq_rhs q te)
        | tr_ok b => inl (Build_inst_eq a b)
        end
    end.

  (* The equations, in the same order, repeats kept.
     CQL: I.eqs((a, b) ->... l.add(new Pair<>(aa, bb))).
     The first equation that fails is reported. *)
  Fixpoint sigma_eqs (M : mp) (l : list eq1) {struct l}
    : sum (list eq2) sigma_error :=
    match l with
    | [] => inl []
    | q :: l' =>
        match sigma_eq M q with
        | inr err => inr err
        | inl q' =>
            match sigma_eqs M l' with
            | inr err => inr err
            | inl qs => inl (q' :: qs)
            end
        end
    end.

  (* Sigma along M of the presentation I.
     Schema: M's target (CQL: schema() returns F.dst).
     Labelled nulls: unchanged (CQL: col.sks().put(k, v) for each
     entry of I.sks()).
     Generators first, then equations: an error in the generators is
     reported before one in the equations.
     The schema of I is not read; checking it is M's source belongs to
     another piece. *)
  Definition sigma_pres (M : mp) (I : pres1) : sigma_result :=
    match sigma_gens M (inst_gens I) with
    | inr err => sp_err err
    | inl gs =>
        match sigma_eqs M (inst_eqs I) with
        | inr err => sp_err err
        | inl qs => sp_ok (Build_inst_pres (map_dst M) gs (inst_sks I) qs)
        end
    end.

End SigmaPres.

Arguments se_no_en_image {V Ty Sym En1 Fk1 Att1 Gen Sk Obj} g e.
Arguments se_eq_lhs {V Ty Sym En1 Fk1 Att1 Gen Sk Obj} q te.
Arguments se_eq_rhs {V Ty Sym En1 Fk1 Att1 Gen Sk Obj} q te.
Arguments sp_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} J.
Arguments sp_err {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} e.
Arguments sigma_gens
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _.
Arguments sigma_eq
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _.
Arguments sigma_eqs
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _.
Arguments sigma_pres
  {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} _ _ _ _ _ _.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/sigma_pres.v). Statements only.            *)
(* ------------------------------------------------------------------ *)

(* What a successful answer is, exactly: J is over M's target, has the
   labelled nulls of I unchanged, the generators of I in order with
   each entity replaced by its image, and the equations of I in order
   with both sides translated along M. *)
Definition sigma_pres_ok_iff : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
    sigma_pres V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_ok J
    <->
    (inst_sch J = map_dst M /\
     inst_sks J = inst_sks I /\
     Forall2
       (fun (p : Gen * En1) (p' : Gen * En2) =>
          fst p' = fst p /\ map_en_img En1_eq_dec M (snd p) = Some (snd p'))
       (inst_gens I) (inst_gens J) /\
     Forall2
       (fun (q : inst_eq V Ty Sym Fk1 Att1 Gen Sk Obj)
            (q' : inst_eq V Ty Sym Fk2 Att2 Gen Sk Obj) =>
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q)
            = tr_ok (ieq_lhs q') /\
          map_trans_term V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q)
            = tr_ok (ieq_rhs q'))
       (inst_eqs I) (inst_eqs J)).

(* An error is reported only for something that really failed: a
   generator of I whose entity has no image, or an equation of I whose
   side gives that translation error. *)
Definition sigma_pres_error_true : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (e : sigma_error V Ty Sym En1 Fk1 Att1 Gen Sk Obj),
    sigma_pres (En2 := En2) (Fk2 := Fk2) (Att2 := Att2)
      V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec M I = sp_err e ->
    match e with
    | se_no_en_image g en =>
        In (g, en) (inst_gens I) /\ map_en_img En1_eq_dec M en = None
    | se_eq_lhs q te =>
        In q (inst_eqs I) /\
        map_trans_term (Fk2 := Fk2) (Att2 := Att2)
          V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_lhs q) = tr_err te
    | se_eq_rhs q te =>
        In q (inst_eqs I) /\
        map_trans_term (Fk2 := Fk2) (Att2 := Att2)
          V_eq_dec Fk1_eq_dec Att1_eq_dec M (ieq_rhs q) = tr_err te
    end.
