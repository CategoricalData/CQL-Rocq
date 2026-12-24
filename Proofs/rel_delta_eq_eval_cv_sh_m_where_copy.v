(* Helper for rdec_sh_m_where (piece rel-delta-eq-eval): reading a
   term renamed by ce_term_map (ce_copy j t) in an rsh_ev model is reading
   the term itself with the renaming folded into the generator and null
   readings. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term.
From CqlCoq Require Spec.eval_coeval_pres.
From CqlCoq Require Proofs.base_term.
From CqlCoq Require Import Proofs.rel_delta_eq_eval_cv_sh_iface.
Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section Copy.
  Context {V Ty Sym Fk Att G K G' K' Obj R K2 : Type}.
  Variable gv : G' -> option R.
  Variable kv : K' -> option (term V Ty Sym Empty_set Empty_set Empty_set K2 Obj).
  Variable fkf : Fk -> R -> option R.
  Variable attf : Att -> R -> option (term V Ty Sym Empty_set Empty_set Empty_set K2 Obj).
  Variable rho : V -> (R + term V Ty Sym Empty_set Empty_set Empty_set K2 Obj)%type.
  Variable fg : G -> G'.
  Variable fs : K -> K'.

  Local Notation MAP := (@Spec.eval_coeval_pres.ce_term_map V Ty Sym Fk Att G K Fk Att G' K' Obj
                           (fun k => k) (fun a => a) fg fs).
  Local Notation EV1 := (rsh_ev gv kv fkf attf rho).
  Local Notation EV0 := (rsh_ev (fun x => gv (fg x)) (fun x => kv (fs x)) fkf attf rho).

  Lemma mw_ev_map : forall u : term V Ty Sym Fk Att G K Obj, EV1 (MAP u) = EV0 u.
  Proof.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att G K Obj
      (fun u => EV1 (MAP u) = EV0 u) _ _ _ _ _ _ _).
    - intros x. reflexivity.
    - intros f args HF. cbn [Spec.eval_coeval_pres.ce_term_map rsh_ev].
      match goal with |- match ?a with _ => _ end = match ?b with _ => _ end =>
        assert (Hab : a = b); [|rewrite Hab; reflexivity] end.
      induction HF as [|u us Hu Hus IH]; [reflexivity|].
      cbn. rewrite Hu. destruct (EV0 u) as [[r|w]|]; try reflexivity.
      rewrite IH. reflexivity.
    - intros a arg H. cbn [Spec.eval_coeval_pres.ce_term_map rsh_ev]. rewrite H. reflexivity.
    - intros k arg H. cbn [Spec.eval_coeval_pres.ce_term_map rsh_ev]. rewrite H. reflexivity.
    - intros g. reflexivity.
    - intros s. reflexivity.
    - intros o ty. reflexivity.
  Qed.
End Copy.

(* The instance used by m_where: ce_copy j t. *)
Lemma mw_ev_copy {V Ty Sym Fk1 Att1 En2 Att2 Sk Obj R K2 : Type}
    (gv : Spec.eval_coeval_pres.ce_gen V En2 -> option R)
    (kv : Spec.eval_coeval_pres.ce_sk V En2 Sk Att2 ->
          option (term V Ty Sym Empty_set Empty_set Empty_set K2 Obj))
    (fkf : Fk1 -> R -> option R)
    (attf : Att1 -> R -> option (term V Ty Sym Empty_set Empty_set Empty_set K2 Obj))
    (rho : V -> (R + term V Ty Sym Empty_set Empty_set Empty_set K2 Obj)%type)
    (j : nat) (t : En2) (u : Spec.rel_query.q_term V Ty Sym Fk1 Att1 Obj) :
  rsh_ev gv kv fkf attf rho
    (Spec.eval_coeval_pres.ce_copy V Ty Sym Fk1 Att1 En2 Att2 Sk Obj j t u)
  = rsh_ev (fun x => gv (x, j, t)) (fun x => kv (inl (x, j, t))) fkf attf rho u.
Proof.
  unfold Spec.eval_coeval_pres.ce_copy.
  exact (mw_ev_map gv kv fkf attf rho _ _ u).
Qed.
