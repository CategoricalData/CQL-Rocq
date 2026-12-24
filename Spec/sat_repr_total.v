(* Piece sat-repr-total: every row of the saturated tables has a
   representative.
   A bridge fact about the definitions of base_saturate.v:
   every row id that Spec.base_saturate.sat_en lists for some entity,
   and every row id of Spec.base_saturate.sat_rows, has a
   representative term under Spec.base_saturate.sat_repr (the answer
   is Some, never None).
   Stated for every table, not only for tables saturation produced:
   sat_en and sat_repr both read the one list sat_rows, so the fact
   needs no hypothesis on how the table was built.
   CQL: InitialAlgebra.add puts a new row's id into ens and its term
   into reprs together, so repr(en, x) is non-null for every x of
   en(en).
   Not here: what the representative is (its sort, its generators, that
   it is provably equal to the terms of its row: base-saturate-correct,
   Spec.base_saturate.saturate_nfs_established).*)

From Stdlib Require Import List.
From CqlCoq Require Import Spec.base_term Spec.base_saturate.

Set Warnings "-register-all".

(* Every row id listed for an entity en has a representative. The form
   in which Pi reads rows: Spec.pi_inst.pi_choices takes row ids from
   sat_en, and Spec.pi_inst.pi_gen_imgs / pi_talg_value ask sat_repr
   for each of them. *)
Definition sat_repr_total : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (En_eq_dec : forall x y : En, {x = y} + {x <> y})
         (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (en : En) (x : nat),
    In x (Spec.base_saturate.sat_en En_eq_dec T en) ->
    exists u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_saturate.sat_repr T x = Some u.

(* Every row id of sat_rows, whatever its entity, has a representative. *)
Definition sat_repr_total_rows : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         (T : Spec.base_saturate.sat_tables V Ty En Sym Fk Att Gen Sk Obj)
         (x : nat),
    In x (map fst (Spec.base_saturate.sat_rows T)) ->
    exists u : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj,
      Spec.base_saturate.sat_repr T x = Some u.
