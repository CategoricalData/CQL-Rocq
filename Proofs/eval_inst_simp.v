(* Proofs for piece eval-inst-simp. Statement: Spec/eval_inst_simp.v.
   Proves eval_inst_simp_no_defs: with no definitions (ts_defs R = []) and
   ts_talg R = A, eval_inst_simp gives eval_inst's answer on A.
   Plan: every read of a value agrees (ts_value with no definitions is
   talg_gen_mem, Proofs-local lemmas below); the recursive readers agree by
   term induction (base_term's term_induction_proof) and by induction on the
   argument lists; the monadic plumbing agrees by congruence lemmas that take
   pointwise hypotheses (no functional extensionality). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_talg_simplify
  Spec.base_saturate Spec.base_decide Spec.rel_query Spec.eval_inst Spec.eval_inst_simp.
From CqlCoq Require Proofs.base_term.
Import Spec.base_term Spec.base_talg Spec.base_talg_simplify Spec.base_saturate
  Spec.base_decide Spec.rel_query Spec.eval_inst Spec.eval_inst_simp.

(* Local argument conventions of the term constructors, as in the spec files. *)
Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Monadic congruence.                                                 *)
(* ------------------------------------------------------------------ *)

Lemma bind_congr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (r1 r2 : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A)
    (f g : A -> eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B) :
  r1 = r2 -> (forall a, f a = g a) -> ev_bind r1 f = ev_bind r2 g.
Proof.
  intros Hr Hf. subst r2. unfold ev_bind.
  destruct r1 as [a|w]; [apply Hf | reflexivity].
Qed.

Lemma map_congr {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj A B : Type}
    (f g : A -> eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj B)
    (l : list A) :
  (forall x, f x = g x) -> ev_map f l = ev_map g l.
Proof.
  intro H. induction l as [|a l IH]; [reflexivity|].
  cbn [ev_map]. rewrite H. destruct (g a) as [b|w]; [|reflexivity].
  rewrite IH. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Values with no definitions.                                         *)
(* ------------------------------------------------------------------ *)

Lemma ts_mem_eq {Ty Sk Att : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (y : talg_gen Sk Att) (l : list (talg_gen Sk Att * Ty)) :
  ts_mem Att_eq_dec Sk_eq_dec y l = talg_gen_mem Att_eq_dec Sk_eq_dec y l.
Proof.
  unfold ts_mem, ts_gen_eqb.
  induction l as [|[z ty] l IH]; [reflexivity|].
  cbn [existsb fst talg_gen_mem].
  destruct (talg_gen_eq_dec Att_eq_dec Sk_eq_dec y z) as [e|n]; cbn.
  - reflexivity.
  - exact IH.
Qed.

Lemma ts_value_nodefs {V Ty Sym Sk Att Obj : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (R : ts_result V Ty Sym Sk Att Obj) (y : talg_gen Sk Att) :
  ts_defs R = [] ->
  ts_value Att_eq_dec Sk_eq_dec R y
  = (if talg_gen_mem Att_eq_dec Sk_eq_dec y (talg_sks (ts_talg R))
     then Some (t_sk y) else None).
Proof.
  intro H. unfold ts_value. rewrite H. cbn [ts_lookup].
  rewrite ts_mem_eq. reflexivity.
Qed.

Lemma ts_att_value_nodefs {V Ty Sym Sk Att Obj : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (R : ts_result V Ty Sym Sk Att Obj) (A : talg V Ty Sym Sk Att Obj) (x : nat) (a : Att) :
  ts_defs R = [] -> ts_talg R = A ->
  ts_att_value Att_eq_dec Sk_eq_dec R x a = talg_att_value Att_eq_dec Sk_eq_dec A x a.
Proof.
  intros H1 H2. unfold ts_att_value, talg_att_value.
  rewrite (ts_value_nodefs Att_eq_dec Sk_eq_dec R (inr (x, a)) H1), H2. reflexivity.
Qed.

Lemma ts_sk_value_nodefs {V Ty Sym Sk Att Obj : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (R : ts_result V Ty Sym Sk Att Obj) (A : talg V Ty Sym Sk Att Obj) (s : Sk) :
  ts_defs R = [] -> ts_talg R = A ->
  ts_sk_value Att_eq_dec Sk_eq_dec R s = talg_sk_value Att_eq_dec Sk_eq_dec A s.
Proof.
  intros H1 H2. unfold ts_sk_value, talg_sk_value.
  rewrite (ts_value_nodefs Att_eq_dec Sk_eq_dec R (inl s) H1), H2. reflexivity.
Qed.

Lemma eis_att_value_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (R : ts_result V Ty Sym Sk Att1 Obj) (A : talg V Ty Sym Sk Att1 Obj) (x : nat) (a : Att1) :
  ts_defs R = [] -> ts_talg R = A ->
  eis_att_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Att1_eq_dec Sk_eq_dec R x a
  = ev_of_option (talg_att_value Att1_eq_dec Sk_eq_dec A x a) (es_no_att_value x a).
Proof.
  intros H1 H2. unfold eis_att_value.
  rewrite (ts_att_value_nodefs Att1_eq_dec Sk_eq_dec R A x a H1 H2). reflexivity.
Qed.

Lemma eis_sk_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (R : ts_result V Ty Sym Sk Att1 Obj) (A : talg V Ty Sym Sk Att1 Obj) (s : Sk) :
  ts_defs R = [] -> ts_talg R = A ->
  eis_sk_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Att1_eq_dec Sk_eq_dec R s
  = ev_of_option (talg_sk_value Att1_eq_dec Sk_eq_dec A s) (es_no_sk_value s).
Proof.
  intros H1 H2. unfold eis_sk_value.
  rewrite (ts_sk_value_nodefs Att1_eq_dec Sk_eq_dec R A s H1 H2). reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* intoY: the value reads of I.                                        *)
(* ------------------------------------------------------------------ *)

(* The list walk of eis_intoY and of ev_intoY agree when the elements do. *)
Lemma intoY_list_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {R : ts_result V Ty Sym Sk Att1 Obj} {A : talg V Ty Sym Sk Att1 Obj}
    (H1 : ts_defs R = []) (H2 : ts_talg R = A) (l : list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :
  Forall (fun u => eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T R u
                  = ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A u) l ->
  (let fix go (ts : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
         : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             (list (talg_term V Ty Sym Sk Att1 Obj)) :=
     match ts with
     | [] => ev_ok []
     | u :: us =>
         ev_bind (eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T R u) (fun u' =>
           ev_bind (go us) (fun us' => ev_ok (u' :: us')))
     end in go l)
  = (let fix go (ts : list (term V Ty Sym Fk1 Att1 Gen Sk Obj))
         : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             (list (talg_term V Ty Sym Sk Att1 Obj)) :=
     match ts with
     | [] => ev_ok []
     | u :: us =>
         ev_bind (ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A u) (fun u' =>
           ev_bind (go us) (fun us' => ev_ok (u' :: us')))
     end in go l).
Proof.
  induction l as [|u us IH]; intro HF.
  - reflexivity.
  - inversion HF as [|x l0 Hu Hus]; subst.
    cbn.
    apply bind_congr; [exact Hu|].
    intro u'. apply bind_congr; [apply IH; exact Hus|].
    intro. reflexivity.
Qed.

Lemma intoY_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {R : ts_result V Ty Sym Sk Att1 Obj} {A : talg V Ty Sym Sk Att1 Obj}
    (H1 : ts_defs R = []) (H2 : ts_talg R = A) (t : term V Ty Sym Fk1 Att1 Gen Sk Obj) :
  eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T R t
  = ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A t.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 Gen Sk Obj
    (fun t => eis_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T R t
              = ev_intoY V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec T A t)
    _ _ _ _ _ _ _ t).
  - intros x. reflexivity.
  - intros f args IH. cbn [eis_intoY ev_intoY].
    apply bind_congr; [apply intoY_list_eq; assumption|].
    intro. reflexivity.
  - intros a arg _. cbn [eis_intoY ev_intoY].
    apply bind_congr; [reflexivity|].
    intro x. apply eis_att_value_eq; assumption.
  - intros k arg _. reflexivity.
  - intros g. reflexivity.
  - intros s. apply eis_sk_eq; assumption.
  - intros o ty. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* trans2: the images of foreign keys in a row.                        *)
(* ------------------------------------------------------------------ *)

Lemma trans2_list_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {R : ts_result V Ty Sym Sk Att1 Obj} {A : talg V Ty Sym Sk Att1 Obj}
    {r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj}
    (H1 : ts_defs R = []) (H2 : ts_talg R = A)
    (t0 : q_term V Ty Sym Fk1 Att1 Obj)
    (l : list (q_term V Ty Sym Fk1 Att1 Obj)) :
  Forall (fun u => eis_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T R r u
                  = ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r u) l ->
  (let fix go (ts : list (q_term V Ty Sym Fk1 Att1 Obj))
         : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             (list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
     match ts with
     | [] => ev_ok []
     | u :: us =>
         ev_bind (eis_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T R r u) (fun c =>
           match c with
           | inr u' => ev_bind (go us) (fun us' => ev_ok (u' :: us'))
           | inl _ => ev_stop (es_bad_query_term t0)
           end)
     end in go l)
  = (let fix go (ts : list (q_term V Ty Sym Fk1 Att1 Obj))
         : eval_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
             (list (term V Ty Sym Fk1 Att1 Gen Sk Obj)) :=
     match ts with
     | [] => ev_ok []
     | u :: us =>
         ev_bind (ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r u) (fun c =>
           match c with
           | inr u' => ev_bind (go us) (fun us' => ev_ok (u' :: us'))
           | inl _ => ev_stop (es_bad_query_term t0)
           end)
     end in go l).
Proof.
  induction l as [|u us IH]; intro HF.
  - reflexivity.
  - inversion HF as [|x l0 Hu Hus]; subst.
    cbn.
    apply bind_congr; [exact Hu|].
    intro c. cbn beta. destruct c as [n|u'].
    + reflexivity.
    + apply bind_congr; [apply IH; exact Hus|].
      intro. reflexivity.
Qed.

Lemma trans2_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {R : ts_result V Ty Sym Sk Att1 Obj} {A : talg V Ty Sym Sk Att1 Obj}
    {r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj}
    (H1 : ts_defs R = []) (H2 : ts_talg R = A) (t : q_term V Ty Sym Fk1 Att1 Obj) :
  eis_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T R r t
  = ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t.
Proof.
  refine (Proofs.base_term.term_induction_proof V Ty Sym Fk1 Att1 V V Obj
    (fun t => eis_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T R r t
              = ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t)
    _ _ _ _ _ _ _ t).
  - intros x. reflexivity.
  - intros f args IH. cbn [eis_trans2 ev_trans2].
    apply bind_congr; [apply trans2_list_eq; assumption|].
    intro. reflexivity.
  - intros a arg IH. cbn [eis_trans2 ev_trans2].
    apply bind_congr; [exact IH|].
    intro c. cbn beta. destruct c as [n|x].
    + rewrite (eis_att_value_eq Att1_eq_dec Sk_eq_dec R A n a H1 H2). reflexivity.
    + reflexivity.
  - intros k arg IH. cbn [eis_trans2 ev_trans2].
    apply bind_congr; [exact IH|].
    intro c. cbn beta. destruct c; reflexivity.
  - intros g. reflexivity.
  - intros s. reflexivity.
  - intros o ty. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Foreign keys and attributes of the result.                          *)
(* ------------------------------------------------------------------ *)

Lemma eis_fk_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {En2_eq_dec : forall x y : En2, {x = y} + {x <> y}}
    {Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}
    {T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {R : ts_result V Ty Sym Sk Att1 Obj} {A : talg V Ty Sym Sk Att1 Obj}
    (H1 : ts_defs R = []) (H2 : ts_talg R = A) (k : Fk2) (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  eis_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T R k r
  = eval_fk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Sk_eq_dec Q T A k r.
Proof.
  unfold eis_fk, eval_fk.
  destruct (q_fk_transform En2_eq_dec Fk2_eq_dec Q k) as [t|m]; [|reflexivity].
  apply bind_congr; [reflexivity|]. intro ends. cbv zeta beta.
  apply bind_congr; [reflexivity|]. intro b2. cbv zeta beta.
  apply bind_congr.
  - apply map_congr. intro v. cbv zeta beta.
    apply bind_congr; [reflexivity|]. intro u.
    apply bind_congr; [apply trans2_eq; assumption|].
    intro c. reflexivity.
  - intro cells. reflexivity.
Qed.

Lemma eis_att_eq {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
    {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {Q : query V Ty En1 Sym Fk1 Att1 En2 Fk2 Att2 Obj}
    {T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {R : ts_result V Ty Sym Sk Att1 Obj} {A : talg V Ty Sym Sk Att1 Obj}
    (H1 : ts_defs R = []) (H2 : ts_talg R = A) (a : Att2) (r : eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
  eis_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T R a r
  = eval_att V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A a r.
Proof.
  unfold eis_att, eval_att.
  apply bind_congr; [reflexivity|]. intro ret.
  apply bind_congr; [reflexivity|]. intro _x.
  apply bind_congr; [reflexivity|]. intro l.
  apply intoY_eq; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* The main equality.                                                  *)
(* ------------------------------------------------------------------ *)

Lemma eval_inst_simp_no_defs_proof : eval_inst_simp_no_defs.
Proof.
  unfold eval_inst_simp_no_defs.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Q T A R q H1 H2.
  unfold eval_inst_simp, eval_inst.
  apply bind_congr; [reflexivity|]. intro es. cbv zeta beta.
  apply bind_congr.
  - apply map_congr. intro r. cbv beta.
    apply map_congr. intro k. cbv beta.
    apply bind_congr; [apply eis_fk_eq; assumption|].
    intro y. reflexivity.
  - intro fks. cbv beta.
    apply bind_congr.
    + apply map_congr. intro r. cbv beta.
      apply map_congr. intro a. cbv beta.
      apply bind_congr; [apply eis_att_eq; assumption|].
      intro v. reflexivity.
    + intro atts. rewrite H2. reflexivity.
Qed.
