(* Step ecl_pth_side_value (Proofs/eval_comp_law_path_iface.v), part
   shape. An entity-sorted term with no
   variables over declarations with no type-side sorts is a path
   k1 (k2 (... (g))) over a declared generator g, its keys chained
   through the foreign keys of the declarations. Nothing is assumed. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type.
From CqlCoq Require Proofs.sort_with_check_agree Proofs.base_term_type.
From CqlCoq Require Import Proofs.eval_comp_law_s_w2_rhs.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.

(* The keys ks (outside-in) go from entity e0 to entity en through
   the foreign keys fks. *)
Fixpoint ecl_pth_side_value_chain {Fk En : Type} (fks : list (Fk * (En * En)))
    (ens : list En) (ks : list Fk) (e0 en : En) : Prop :=
  match ks with
  | [] => e0 = en
  | k :: ks' => exists e1, maps_to fks k (e1, en) /\ In e1 ens
                  /\ ecl_pth_side_value_chain fks ens ks' e0 e1
  end.

Lemma ecl_pth_side_value_shape {V Ty En Sym Fk Att Gen Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Gen Cls) :
  forall (t : term V Ty Sym Fk Att Gen Gen Obj) en,
    has_sort obj_test D [] [] t (s_en en) ->
    exists ks g e0, t = w2_wrap ks (t_gen g) /\ maps_to (td_gens D) g e0
      /\ ecl_pth_side_value_chain (td_fks D) (td_ens D) ks e0 en
      /\ In en (td_ens D).
Proof.
  induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros en H;
    inversion H; subst.
  - match goal with Hm : maps_to [] _ _ |- _ =>
      destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - match goal with Ha : has_sort _ _ _ _ arg _ |- _ =>
      destruct (IH _ Ha) as (ks & g & e0 & -> & Hg & Hc) end.
    assert (Hc' : ecl_pth_side_value_chain (td_fks D) (td_ens D) ks e0 en1 /\ In en1 (td_ens D))
      by exact Hc. clear Hc. rename Hc' into Hc.
    exists (k :: ks), g, e0. split; [reflexivity|]. split; [exact Hg|].
    split; [|assumption].
    cbn. eexists. split; [eassumption|]. split; [|exact (proj1 Hc)].
    exact (proj2 Hc).
  - exists [], g, en. split; [reflexivity|]. split; [assumption|].
    split; [reflexivity|assumption].
Qed.

Print Assumptions ecl_pth_side_value_shape.
