(* Piece rel-delta-eq-eval, target rel_delta_eval_finish: small step
   proved directly. An ev_map whose every element finishes, finishes.
   No axioms, nothing admitted. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.eval_inst.

Set Warnings "-register-all".

Lemma rdef_ev_map_ok {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f : A -> Spec.eval_inst.eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  (forall a, In a l -> exists b, f a = Spec.eval_inst.ev_ok b) ->
  exists bs, Spec.eval_inst.ev_map f l = Spec.eval_inst.ev_ok bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as [b Hb].
    destruct IH as [bs Hbs].
    { intros a' Ha'. exact (H a' (or_intror Ha')). }
    exists (b :: bs). cbn [Spec.eval_inst.ev_map]. rewrite Hb, Hbs. reflexivity.
Qed.

Print Assumptions rdef_ev_map_ok.
