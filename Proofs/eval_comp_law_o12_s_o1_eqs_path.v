(* Step ecl_o12_o1_eqs of eval-comp-law, part path. Reading a schema equation side in the view:
   - a side of a type sort has no value (None);
   - a side of an entity sort b, read at a row r that meets P at the
     equation's entity, has a value z meeting P b, once each foreign key
     step carries P forward. Nothing here is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.eval_comp_law.
From CqlCoq Require Import Spec.base_schema Spec.base_schema_check
  Spec.base_saturate.
From CqlCoq Require Import Proofs.eval_comp_law_o12_iface.
From CqlCoq Require Proofs.base_term_type Proofs.eval_comp_law_o12_s_o1_fks.

Set Warnings "-register-all".

Lemma o1eqs_maps_single {K X : Type} (x : K) (v : X) x' v' :
  maps_to [(x, v)] x' v' -> x' = x /\ v' = v.
Proof.
  intros (l1 & l2 & E & _).
  destruct l1 as [|p l1]; cbn in E.
  - injection E as -> -> _. split; reflexivity.
  - injection E as _ E. destruct l1; discriminate E.
Qed.

Lemma o1eqs_maps_nil {K X : Type} (x : K) (v : X) : ~ maps_to [] x v.
Proof.
  intros (l1 & l2 & E & _). destruct l1; discriminate E.
Qed.

Section Path.
  Context {V Ty En Sym Fk Att Obj Cls Att' R Val : Type}.
  Context (obj_test : Cls -> Obj -> obj_verdict)
          (D : term_decls Ty En Sym Fk Att Empty_set Empty_set Cls)
          (view : ecl_view En Fk Att' R Val)
          (P : En -> R -> Prop) (x : V) (en : En) (r : R).

  Local Abbreviation sem :=
    (@ecl_o12_sem V Ty Sym Fk Att Empty_set Empty_set Obj En Att' R Val view
       (fun _ => Some r) (fun g : Empty_set => match g with end)).

  Lemma o1eqs_ty_none :
    forall (t : term V Ty Sym Fk Att Empty_set Empty_set Obj) ty,
      has_sort obj_test D [] [(x, en)] t (s_ty ty) -> sem t = None.
  Proof.
    intros t ty H. inversion H; subst; try reflexivity.
    exfalso. eapply o1eqs_maps_nil. eassumption.
  Qed.

  Lemma o1eqs_path
      (Hstep : forall k a b r0, maps_to (td_fks D) k (a, b) -> P a r0 ->
                 exists z, vw_fk view r0 k = Some z /\ P b z)
      (Hr : P en r) :
    forall (t : term V Ty Sym Fk Att Empty_set Empty_set Obj) b,
      has_sort obj_test D [] [(x, en)] t (s_en b) ->
      exists z, sem t = Some z /\ P b z.
  Proof.
    induction t as [x'|f args|a arg IH|k arg IH|g|s|o ty]; intros b H;
      inversion H; subst.
    - match goal with Hm : maps_to [(x, en)] _ _ |- _ =>
        destruct (o1eqs_maps_single _ _ _ _ Hm) as [_ ->] end.
      exists r. split; [reflexivity | exact Hr].
    - match goal with Ha : has_sort _ _ _ _ arg (s_en ?e1),
                      Hm : maps_to _ k (?e1, b) |- _ =>
        destruct (IH e1 Ha) as (z0 & Ez0 & Pz0);
        destruct (Hstep k e1 b z0 Hm Pz0) as (z & Ez & Pz) end.
      exists z. split; [|exact Pz].
      unfold ecl_o12_sem in *. cbn [term_fold]. rewrite Ez0. exact Ez.
    - destruct g.
  Qed.
End Path.

(* The two sides of an equation of a well-formed schema, read at a row r
   of the view at the equation's entity: either both have no value, or
   both have a value among the rows of one entity b, and both sides are
   of sort b. *)
Lemma o1eqs_sides {V Ty En Sym Fk Att Obj Cls Att' R Val : Type}
    (Fk_eq_dec : forall x y : Fk, {x = y} + {x <> y})
    (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
    (S : schema V Ty En Sym Fk Att Obj) (view : ecl_view En Fk Att' R Val)
    (eq : sch_eq V Ty En Sym Fk Att Obj) (r : R) :
  sch_wf java_tys obj_test S -> In eq (sch_eqs S) ->
  (forall k a b r0, key_lookup Fk_eq_dec k (sch_fks S) = Some (a, b) ->
     In a (sch_ens S) -> In r0 (vw_rows view a) ->
     exists z, vw_fk view r0 k = Some z /\ In z (vw_rows view b)) ->
  In r (vw_rows view (sch_eq_en eq)) ->
  let sem := @ecl_o12_sem V Ty Sym Fk Att Empty_set Empty_set Obj En Att' R Val view
               (fun _ => Some r) (fun g : Empty_set => match g with end) in
  (sem (sch_eq_lhs eq) = None /\ sem (sch_eq_rhs eq) = None)
  \/ exists b zl zr, sem (sch_eq_lhs eq) = Some zl /\ sem (sch_eq_rhs eq) = Some zr
       /\ In zl (vw_rows view b) /\ In zr (vw_rows view b)
       /\ sch_has_sort java_tys obj_test S eq (sch_eq_lhs eq) (s_en b)
       /\ sch_has_sort java_tys obj_test S eq (sch_eq_rhs eq) (s_en b).
Proof.
  intros Hwf Heq Hfk Hr sem.
  destruct Hwf as (_ & Hagree & _ & _ & Hfks & Heqs).
  destruct (Heqs eq Heq) as (Hen & s & Hl & Hrr).
  unfold sch_has_sort, eq_ctxt, eq_ctxe in Hl, Hrr.
  set (P := fun a z => In a (sch_ens S) /\ In z (vw_rows view a)).
  assert (Hstep : forall k a b r0, maps_to (td_fks (sch_decls java_tys S)) k (a, b) ->
            P a r0 -> exists z, vw_fk view r0 k = Some z /\ P b z).
  { intros k a b r0 Hm [Ha Hr0]. cbn [sch_decls td_fks] in Hm.
    pose proof (Proofs.base_term_type.maps_to_lookup Fk_eq_dec _ _ _ Hm) as Hl0.
    rewrite <- Proofs.eval_comp_law_o12_s_o1_fks.o1fks_kl_assoc in Hl0.
    destruct (Hfk k a b r0 Hl0 Ha Hr0) as (z & Ez & Hz).
    pose proof (Proofs.eval_comp_law_o12_s_o1_fks.o1fks_kl_in _ _ _ _ Hl0) as Hin.
    exists z. split; [exact Ez|]. split; [exact (proj1 (Hfks _ _ _ Hin))|exact Hz]. }
  destruct s as [ty|b].
  - left. split.
    + exact (o1eqs_ty_none obj_test _ view _ _ r _ ty Hl).
    + exact (o1eqs_ty_none obj_test _ view _ _ r _ ty Hrr).
  - right.
    destruct (o1eqs_path obj_test _ view P _ _ r Hstep (conj Hen Hr) _ b Hl)
      as (zl & El & _ & Pl).
    destruct (o1eqs_path obj_test _ view P _ _ r Hstep (conj Hen Hr) _ b Hrr)
      as (zr & Er & _ & Pr).
    exists b, zl, zr. repeat split; assumption.
Qed.
