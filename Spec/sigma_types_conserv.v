(* Piece sigma-types-conserv: for a cartesian mapping M, translation
   along M of closed type-sorted terms of an instance I is conservative
   into Sigma_M I.

   In the setting of sigma-types-iff (M a well-formed mapping between
   schemas over one typeside, every source equation provable in the
   target after translation, both deciders answering rightly), with I a
   well-formed instance of M's source whose runs finish (I saturated to
   the tables TI with type algebra AI; Sigma along M of I finished with
   the answer o, whose presentation is J), and with M cartesian
   (sigma-types-iff's map_cartesian):
     closed terms t, t' of I's collage of one type tau (sort inl tau in
     the empty context, their own external values declared), whose
     translations u, u' along M are both defined, and such that u, u'
     are provably equal in J's collage (some finite set of external
     values declared as constants), are provably equal in I's collage
     (some finite set of external values declared as constants).

   No source states this; it is the term-level step that gives the
   injective clause of sigma-types-iff's unit_t_iso (paper
   7-migration.tex, Proposition prop:sigma_preserves_when; Lean
   sigma_preserves_typeAlgebras_iff, P7_12.lean).
   The sorts, the provable equalities and the translation are those of
   the spec sigma_types_iff.v (vals_sort, vals_eq) and of
   base_translate.v (map_trans_term).

   Not here: how it is proved; translation keeping provable equality
   (the converse direction); fullness of translation; CQL's own
   "conservative over the typeside" check (require_consistency).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_instance_check Spec.base_mapping
  Spec.base_collage Spec.base_decide Spec.base_saturate Spec.base_talg
  Spec.base_translate Spec.base_diverge_guard Spec.sigma_tables
  Spec.sigma_types_iff.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* At one instance. I's closed terms are read over inst_collage I, those
   of Sigma_M I over inst_collage J, J the presentation that the
   finished run o hands back; both in the empty context.
     csort1 t = Some (inl tau)   t is a closed term of I of type tau
     tr t = tr_ok u              t translates along M to u
     ceq2 u u'                   u, u' provably equal over J
     ceq1 t t'                   t, t' provably equal over I *)
Definition sigma_types_conserv_at
    {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec : forall x y : V, {x = y} + {x <> y})
    (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
    (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
    (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
    (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
    (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
    (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj) : Prop :=
  let J := sgt_out_pres o in
  let csort1 := Spec.sigma_types_iff.vals_sort V_eq_dec Ty_eq_dec Sym_eq_dec
                  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En1_eq_dec (inst_collage I) [] in
  let ceq1 := Spec.sigma_types_iff.vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En1_eq_dec (inst_collage I) [] in
  let ceq2 := Spec.sigma_types_iff.vals_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                En2_eq_dec (inst_collage J) [] in
  let tr := Spec.base_translate.map_trans_term (Gen := Gen) (Sk := Sk)
              V_eq_dec Fk1_eq_dec Att1_eq_dec M in
  forall (t t' : term V Ty Sym Fk1 Att1 Gen Sk Obj) u u' tau,
    csort1 t = Some (inl tau) -> csort1 t' = Some (inl tau) ->
    tr t = tr_ok u -> tr t' = tr_ok u' ->
    ceq2 u u' -> ceq1 t t'.

(* For every mapping M and instance I in the setting of sigma-types-iff,
   with I's runs finished and M cartesian. *)
Definition sigma_types_conserv : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (V_eq_dec : forall x y : V, {x = y} + {x <> y})
         (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
         (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
         (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (fk_var : V) (dv : diverge_opts)
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                       (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                       (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (fuelI fuelJ : nat)
         (TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (AI : talg V Ty Sym Sk Att1 Obj)
         (o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    Spec.sigma_types_iff.sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    inst_wf java_tys obj_test I ->
    inst_sch I = map_src M ->
    Spec.sigma_types_iff.runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv dI dJ fuelI fuelJ M I TI AI o ->
    Spec.sigma_types_iff.map_cartesian V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    sigma_types_conserv_at V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec M I o.
