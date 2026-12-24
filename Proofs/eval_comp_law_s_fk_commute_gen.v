(* Step ecl_s_fk_commute of eval-comp-law, part gen.
   Generic facts about ev_trans2 on foreign-key paths: substitution
   through a transform (tf_apply), renaming (qc_rename), and paths from
   typing. Nothing here is assumed. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_instance Spec.base_saturate Spec.base_talg
  Spec.rel_query Spec.eval_inst Spec.base_transform.
From CqlCoq Require Spec.eval_query_comp.
From CqlCoq Require Proofs.sort_with_check_agree.
From CqlCoq Require Import Proofs.eval_comp_law_loop.
Module E := Spec.eval_inst.

Set Warnings "-register-all".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* A foreign-key path k1 (k2 (... (g))) whose generator g satisfies P. *)
Fixpoint ecl_fkc_path {V Ty Sym Fk Att Gen Sk Obj : Type} (P : Gen -> Prop)
    (t : term V Ty Sym Fk Att Gen Sk Obj) : Prop :=
  match t with
  | t_gen g => P g
  | t_fk _ a => ecl_fkc_path P a
  | _ => False
  end.

Lemma ecl_fkc_path_mono {V Ty Sym Fk Att Gen Sk Obj : Type} (P P' : Gen -> Prop) :
  (forall g, P g -> P' g) ->
  forall t : term V Ty Sym Fk Att Gen Sk Obj, ecl_fkc_path P t -> ecl_fkc_path P' t.
Proof.
  intros HP t. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty]; cbn; auto.
Qed.

(* An entity-sorted term with no variables is a path over the declared
   generators. *)
Lemma ecl_fkc_sort_path {V Ty En Sym Fk Att Gen Sk Obj Cls : Type}
    (obj_test : Cls -> Obj -> obj_verdict)
    (D : term_decls Ty En Sym Fk Att Gen Sk Cls) :
  forall (u : term V Ty Sym Fk Att Gen Sk Obj) en,
    has_sort obj_test D [] [] u (s_en en) ->
    ecl_fkc_path (fun g => exists en', maps_to (td_gens D) g en') u.
Proof.
  induction u as [x|f args|a arg IH|k arg IH|g|s|o ty]; intros en H;
    inversion H; subst; cbn.
  - match goal with Hm : maps_to [] _ _ |- _ =>
      destruct (Proofs.sort_with_check_agree.swc_maps_nil _ _ Hm) end.
  - eapply IH. eassumption.
  - eexists. eassumption.
Qed.

(* One foreign-key step carries a forward implication up. *)
Lemma ecl_fkc_fk_step {V Ty Sym En1 Fk1 Att1 Gen Sk Obj Ea Fa Aa Eb Fb Ab : Type}
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec
    (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) (A : talg V Ty Sym Sk Att1 Obj)
    (z : E.eval_row V Ty Ea Sym Fk1 Att1 Gen Sk Obj)
    (r : E.eval_row V Ty Eb Sym Fk1 Att1 Gen Sk Obj) (k : Fk1)
    (a a' : q_term V Ty Sym Fk1 Att1 Obj) c :
  (forall c0, E.ev_trans2 V Ty Sym En1 Fk1 Att1 Ea Fa Aa Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A z a = E.ev_ok c0 ->
     E.ev_trans2 V Ty Sym En1 Fk1 Att1 Eb Fb Ab Gen Sk Obj
       V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r a' = E.ev_ok c0) ->
  E.ev_trans2 V Ty Sym En1 Fk1 Att1 Ea Fa Aa Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A z (t_fk k a) = E.ev_ok c ->
  E.ev_trans2 V Ty Sym En1 Fk1 Att1 Eb Fb Ab Gen Sk Obj
    V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r (t_fk k a') = E.ev_ok c.
Proof.
  intros H Hz. cbn [E.ev_trans2] in Hz |- *.
  apply ecl_bind_inv in Hz as [c0 [H0 Hz]].
  rewrite (H c0 H0). cbn [E.ev_bind].
  destruct c0 as [n|u]; [|discriminate Hz].
  destruct (sat_fk Fk1_eq_dec T k n) as [m|]; cbn in Hz |- *;
    [injection Hz as <-; reflexivity|discriminate Hz].
Qed.

Section Trans2.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
    (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
    (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}).
  Context (T : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
          (A : talg V Ty Sym Sk Att1 Obj).

  Local Abbreviation tr2 := (E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
     V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A).
  Local Abbreviation qtm := (q_term V Ty Sym Fk1 Att1 Obj).

  (* Substitution: z's cell at each generator g is r's value of g's
     image; then z's value of a path is r's value of its image. *)
  Lemma ecl_fkc_subst (h : transform V Ty En1 Sym Fk1 Att1 V V V V Obj)
      (P : V -> Prop) (z r : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj) :
    (forall g u c, P g -> tf_gen_img V_eq_dec h g = Some u ->
       tr2 z (t_gen g) = E.ev_ok c -> tr2 r u = E.ev_ok c) ->
    forall (t t' : qtm) c, ecl_fkc_path P t ->
      tf_apply V_eq_dec V_eq_dec h t = inl t' ->
      tr2 z t = E.ev_ok c -> tr2 r t' = E.ev_ok c.
  Proof.
    intros Hg t. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty];
      intros t' c Hp Ha Hz; cbn in Hp; try contradiction.
    - cbn [tf_apply] in Ha.
      destruct (tf_apply V_eq_dec V_eq_dec h arg) as [a'|m] eqn:Ea; [|discriminate Ha].
      injection Ha as <-.
      exact (ecl_fkc_fk_step V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A z r k arg a' c
        (fun c0 H0 => IH a' c0 Hp eq_refl H0) Hz).
    - cbn [tf_apply] in Ha.
      destruct (tf_gen_img V_eq_dec h g) as [u|] eqn:Eu; [|discriminate Ha].
      injection Ha as <-. exact (Hg g u c Hp Eu Hz).
  Qed.

  (* tf_apply sends a path to a path when every image is one. *)
  Lemma ecl_fkc_apply_path (h : transform V Ty En1 Sym Fk1 Att1 V V V V Obj)
      (P P' : V -> Prop) :
    (forall g u, P g -> tf_gen_img V_eq_dec h g = Some u -> ecl_fkc_path P' u) ->
    forall (t t' : qtm), ecl_fkc_path P t ->
      tf_apply V_eq_dec V_eq_dec h t = inl t' -> ecl_fkc_path P' t'.
  Proof.
    intros Hg t. induction t as [x|f args|a arg IH|k arg IH|g|s|o ty];
      intros t' Hp Ha; cbn in Hp; try contradiction.
    - cbn [tf_apply] in Ha.
      destruct (tf_apply V_eq_dec V_eq_dec h arg) as [a'|m] eqn:Ea; [|discriminate Ha].
      injection Ha as <-. cbn. exact (IH a' Hp eq_refl).
    - cbn [tf_apply] in Ha.
      destruct (tf_gen_img V_eq_dec h g) as [u|] eqn:Eu; [|discriminate Ha].
      injection Ha as <-. exact (Hg g u Hp Eu).
  Qed.

  (* Renaming: r's value of the renamed path is s's value of the path,
     when each renamed generator reads in r what the generator reads in
     s. r and s may be rows of different target entities. *)
  Lemma ecl_fkc_rename {En2' Fk2' Att2' EB FB AB EA FA AA Cls : Type}
      (f : V -> V + Spec.eval_query_comp.qc_error V Ty Sym EB FB AB EA FA AA Obj Cls)
      (P : V -> Prop) (s : E.eval_row V Ty En2 Sym Fk1 Att1 Gen Sk Obj)
      (r : E.eval_row V Ty En2' Sym Fk1 Att1 Gen Sk Obj) :
    (forall g w c, P g -> f g = inl w ->
       E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2' Fk2' Att2' Gen Sk Obj
         V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r (t_gen w) = E.ev_ok c ->
       tr2 s (t_gen g) = E.ev_ok c) ->
    forall (t t' : qtm) c, ecl_fkc_path P t ->
      Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls
        false f t = inl t' ->
      E.ev_trans2 V Ty Sym En1 Fk1 Att1 En2' Fk2' Att2' Gen Sk Obj
        V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r t' = E.ev_ok c ->
      tr2 s t = E.ev_ok c.
  Proof.
    intros Hg t. induction t as [x|f0 args|a arg IH|k arg IH|g|s0|o ty];
      intros t' c Hp Ha Hz; cbn in Hp; try contradiction.
    - cbn [Spec.eval_query_comp.qc_rename] in Ha.
      destruct (Spec.eval_query_comp.qc_rename V Ty Sym Fk1 Att1 EB FB AB EA FA AA Obj Cls
                  false f arg) as [a'|m] eqn:Ea; [|discriminate Ha].
      injection Ha as <-.
      exact (ecl_fkc_fk_step V_eq_dec Fk1_eq_dec Att1_eq_dec Sk_eq_dec T A r s k a' arg c
        (fun c0 H0 => IH a' c0 Hp eq_refl H0) Hz).
    - cbn [Spec.eval_query_comp.qc_rename] in Ha.
      destruct (f g) as [w|m] eqn:Ew; [|discriminate Ha].
      injection Ha as <-. exact (Hg g w c Hp Ew Hz).
  Qed.
End Trans2.

Print Assumptions ecl_fkc_subst.
Print Assumptions ecl_fkc_rename.
Print Assumptions ecl_fkc_apply_path.
Print Assumptions ecl_fkc_sort_path.
