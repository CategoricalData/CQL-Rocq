(* Proofs for piece pi-types. Statements: Spec/pi_types.v.
   Proved:
     pi_types_listed  PROVED (pi_types_listed_proof, closed).
     pi_types         PROVED (pi_types_proof, closed): pi_types_of_fixed_gap
                      applied to pi_types_fixed_gap_proof (Part 6), which
                      takes fixed_good (Part 5c) out of Section Listed.
   Nothing here is admitted or assumed; no Prop is taken as an argument.
   What is here, in order:
     Part 1 (Section Listing): run monad (pi_bind_ok, pi_map_ok); invariant
       VI P sorts vs kept by the listing of values; java_all_in.
     Part 2: key lists (key_assoc, fk_unique), talg_gens_in, talg_gens_keys,
       trans_x_sym_ok, nulls_sym.
     Part 3 (Section Listed): Good ty u; good_obj, good_value, good_sym;
       values_good; listed_main; pi_types_listed_proof.
     Part 4 (same section): kl_app, number_in, plan_prefix, plan_split
       (an image of the plan comes from a chosen value or from a plan
       term), choices_in (a chosen value is listed at its null's type),
       elems_in (a row is a kept candidate), FixedGood, and
       types_main: FixedGood -> Good ty v for every attribute value.
       Free nulls are fully done (values_good + delta_null_types_proof for
       the null's type); the inversion of pi_inst down to the null image
       is done.
     Part 5a (Module DF): what Delta's output gives: pres_inv (schema,
       rows at declared entities, row equations in the output), rd_fk_eq,
       rd_att_eq (each fk/att of a row's entity has an equation).
     Part 5b (Section Search): term invariant TI over the search terms of
       pi_apply_all / pi_fix_search (types: image Good; entities: a D
       generator exists and the image normalizes into sat_en), search_TI.
     Part 5c: plan_lookup, plan_fixed, gens_key, gen_imgs_fst, keep_ok
       (pi_keep = ok true -> each equation of D translates and is typed),
       fixed_good: FixedGood.
     Part 6: pi_types_fixed_gap_proof, pi_types_proof.
   FixedGood (proved in Part 5c): in a kept candidate (pi_keep = pi_ok true), if
   every chosen value is Good at its null's type, then the image of a
   null whose first plan entry is a term u is Good at the null's type.
   It uses three facts: the search terms of pi_apply_all
   are sorted in Delta_M(y(t)) (pi-apply-all-sorted), the sort carries
   over to I under the candidate (sort-transport-carriers), trans_x is
   defined on the image (entity subterms land in sat_en IT; sat_fk total:
   saturate_fk_total_proof, sat_en_repr).
   G1 (fk target not in sch_ens), sharpened: the hypotheses of pi_types
   do not exclude it (no schema well-formedness hypothesis). What excludes
   it is pi_keep: the check of Delta's fk/att equations (e.g. A.0.f = G.0,
   case G1; att at an undeclared type, case U4) fails with a translation
   or typing error, which pi_keep turns into pi_fail, so no such
   candidate is kept. This is why FixedGood has pi_keep as a premise:
   without it the Prop is false in the U4/G1 situations (the candidate is
   built before the check runs). *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_talg Spec.base_term_type
  Spec.pi_inst Spec.pi_types.

From CqlCoq Require Import Spec.base_decide Spec.base_schema Spec.base_instance
  Spec.base_collage Spec.base_saturate.
From CqlCoq Require Spec.base_sig Spec.base_typeside.
From CqlCoq Require Import Proofs.base_saturate Proofs.base_saturate_roundtrip
  Proofs.base_term_type.

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1. The listing of values keeps an invariant.                   *)
(* ------------------------------------------------------------------ *)

Section Listing.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
        (cls_enum : Cls -> option (list Obj)).
Context (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
        (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
        (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
        (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
        (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}).

Local Abbreviation PR A :=
  (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A).
Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation dpI := (built V Ty En1 Sym Fk1 Att1 Gen Sk Obj).

(* Every entry of vs is at a type of sorts, and each of its values
   satisfies P at that type. *)
Definition VI (P : Ty -> tmI -> Prop) (sorts : list Ty)
    (vs : list (Ty * list tmI)) : Prop :=
  forall ty l, In (ty, l) vs -> In ty sorts /\ Forall (P ty) l.

Lemma pi_bind_ok {A B : Type} (r : PR A) (f : A -> PR B) (b : B) :
  pi_bind V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls r f = pi_ok b ->
  exists a, r = pi_ok a /\ f a = pi_ok b.
Proof.
  destruct r as [a|w]; cbn; intro H.
  - exists a. split; [reflexivity|exact H].
  - discriminate H.
Qed.

Lemma pi_map_ok {A B : Type} (f : A -> PR B) (l : list A) (bs : list B) :
  pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls f l = pi_ok bs ->
  Forall2 (fun a b => f a = pi_ok b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; cbn; intros bs H.
  - injection H as <-. constructor.
  - destruct (f a) as [b|w] eqn:Ef; [|discriminate H].
    destruct (pi_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls f l)
      as [bs'|w] eqn:Em; [|discriminate H].
    injection H as <-. constructor; [exact Ef|apply IH; reflexivity].
Qed.

Lemma vals_get_in (ty : Ty) (vs : list (Ty * list tmI)) (l : list tmI) :
  pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec ty vs
    = pi_ok l -> In (ty, l) vs.
Proof.
  unfold pi_vals_get. destruct (key_lookup Ty_eq_dec ty vs) as [l'|] eqn:E;
    intro H; [|discriminate H].
  injection H as <-. exact (key_lookup_in _ _ _ _ _ _ E).
Qed.

Lemma vals_set_in (ty : Ty) (l : list tmI) (vs : list (Ty * list tmI))
    (ty' : Ty) (l' : list tmI) :
  In (ty', l') (pi_vals_set V Ty Sym Fk1 Att1 Gen Sk Obj Ty_eq_dec ty l vs) ->
  (ty' = ty /\ l' = l) \/ In (ty', l') vs.
Proof.
  unfold pi_vals_set. intro H. apply in_map_iff in H.
  destruct H as [[a b] [E Hin]]. cbn in E.
  destruct (Ty_eq_dec a ty) as [Ea|N]; injection E as E1 E2; subst.
  - left. split; reflexivity.
  - right. exact Hin.
Qed.

Lemma add_all_in (dp : dpI) (us l : list tmI) (c : bool) (r : list tmI * bool) :
  pi_add_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls dp us l c
    = pi_ok r ->
  forall u, In u (fst r) -> In u l \/ In u us.
Proof.
  revert l c. induction us as [|x us IH]; cbn; intros l c H u Hu.
  - injection H as <-. left. exact Hu.
  - apply pi_bind_ok in H. destruct H as [seen [_ H]]. cbv beta in H.
    destruct seen.
    + destruct (IH _ _ H u Hu) as [H1|H1]; [left|right; right]; exact H1.
    + destruct (IH _ _ H u Hu) as [H1|H1].
      * apply in_app_or in H1. destruct H1 as [H1|[H1|[]]].
        -- left. exact H1.
        -- right. left. exact H1.
      * right. right. exact H1.
Qed.

Lemma add_to_VI (P : Ty -> tmI -> Prop) (sorts : list Ty) (dp : dpI) (ty : Ty)
    (us : list tmI) (vs : list (Ty * list tmI)) (r : list (Ty * list tmI) * bool) :
  VI P sorts vs -> (In ty sorts -> Forall (P ty) us) ->
  pi_add_to V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp ty us vs
    = pi_ok r ->
  VI P sorts (fst r).
Proof.
  intros HV Hus H. unfold pi_add_to in H.
  apply pi_bind_ok in H. destruct H as [l [Hl H]].
  apply pi_bind_ok in H. destruct H as [lc [Hlc H]].
  cbn in H. injection H as <-. cbn [fst].
  pose proof (vals_get_in _ _ _ Hl) as Hin.
  destruct (HV _ _ Hin) as [Hs Hf]. specialize (Hus Hs).
  intros ty' l' H'. apply vals_set_in in H'. destruct H' as [[E1 E2]|H'].
  - subst. split; [exact Hs|]. apply Forall_forall. intros u Hu.
    destruct (add_all_in _ _ _ _ _ Hlc u Hu) as [H1|H1].
    + exact (proj1 (Forall_forall _ _) Hf u H1).
    + exact (proj1 (Forall_forall _ _) Hus u H1).
  - exact (HV _ _ H').
Qed.

Lemma add_java_VI (P : Ty -> tmI -> Prop) (sorts : list Ty) (dp : dpI) :
  forall (js : list (Obj * Ty)) (vs r : list (Ty * list tmI)),
  VI P sorts vs ->
  (forall o ty, In (o, ty) js -> In ty sorts -> P ty (t_obj o ty)) ->
  pi_add_java V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp js vs
    = pi_ok r ->
  VI P sorts r.
Proof.
  intro js. induction js as [|[o ty] js IH]; cbn; intros vs r HV Hj H.
  - injection H as <-. exact HV.
  - apply pi_bind_ok in H. destruct H as [vc [Hvc H]].
    apply (IH (fst vc) r); [| |exact H].
    + eapply add_to_VI; [exact HV| |exact Hvc].
      intro Hs. constructor; [apply Hj; [left; reflexivity|exact Hs]|constructor].
    + intros o' ty' Hin Hs. apply Hj; [right; exact Hin|exact Hs].
Qed.

Lemma add_gens_VI (P : Ty -> tmI -> Prop) (sorts : list Ty) (dp : dpI)
    (IT : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj) :
  forall (gs : list (talg_gen Sk Att1 * Ty)) (vs r : list (Ty * list tmI)),
  VI P sorts vs ->
  (forall g ty u, In (g, ty) gs ->
     pi_talg_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT g
       = pi_ok u ->
     In ty sorts -> P ty u) ->
  pi_add_gens V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp IT gs vs
    = pi_ok r ->
  VI P sorts r.
Proof.
  intro gs. induction gs as [|[g ty] gs IH]; cbn; intros vs r HV Hg H.
  - injection H as <-. exact HV.
  - apply pi_bind_ok in H. destruct H as [u [Hu H]].
    apply pi_bind_ok in H. destruct H as [vc [Hvc H]].
    apply (IH (fst vc) r); [| |exact H].
    + eapply add_to_VI; [exact HV| |exact Hvc].
      intro Hs. constructor; [apply (Hg g ty u); [left; reflexivity|exact Hu|exact Hs]
                             |constructor].
    + intros g' ty' u' Hin Hu' Hs. apply (Hg g' ty' u'); [right; exact Hin|exact Hu'|exact Hs].
Qed.

Lemma prod_in (ls : list (list tmI)) (us : list tmI) :
  In us (pi_prod V Ty Sym Fk1 Att1 Gen Sk Obj ls) -> Forall2 (fun u l => In u l) us ls.
Proof.
  revert us. induction ls as [|l ls IH]; cbn; intros us H.
  - destruct H as [<-|[]]. constructor.
  - apply in_flat_map in H. destruct H as [u [Hu H]].
    apply in_map_iff in H. destruct H as [r [<- Hr]].
    constructor; [exact Hu|apply IH; exact Hr].
Qed.

Lemma f2_vals (P : Ty -> tmI -> Prop) (sorts : list Ty) (vs : list (Ty * list tmI))
    (args : list Ty) (ls : list (list tmI)) :
  VI P sorts vs ->
  Forall2 (fun a l =>
    pi_vals_get V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec a vs
      = pi_ok l) args ls ->
  forall us, Forall2 (fun u l => In u l) us ls -> Forall2 (fun u a => P a u) us args.
Proof.
  intros HV H1. induction H1 as [|a l args ls Ha H1 IH]; intros us H2.
  - inversion H2. constructor.
  - inversion H2 as [|u l' us' ls' Hu H2']; subst. constructor.
    + apply vals_get_in in Ha. destruct (HV _ _ Ha) as [_ Hf].
      exact (proj1 (Forall_forall _ _) Hf u Hu).
    + apply IH. exact H2'.
Qed.

Lemma round_VI (P : Ty -> tmI -> Prop) (sorts : list Ty) (dp : dpI) :
  forall (syms : list (Sym * (list Ty * Ty))) (vs : list (Ty * list tmI)) (c : bool)
         (r : list (Ty * list tmI) * bool),
  (forall f args ty us, In (f, (args, ty)) syms -> In ty sorts ->
     Forall2 (fun u a => P a u) us args -> P ty (t_sym f us)) ->
  VI P sorts vs ->
  pi_round V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp syms vs c
    = pi_ok r ->
  VI P sorts (fst r).
Proof.
  intro syms. induction syms as [|[f [args ty]] syms IH]; cbn; intros vs c r Hs HV H.
  - injection H as <-. exact HV.
  - apply pi_bind_ok in H. destruct H as [ls [Hls H]].
    apply pi_bind_ok in H. destruct H as [vc [Hvc H]].
    eapply (IH (fst vc) _ r); [| |exact H].
    + intros f' args' ty' us Hin Hty H2.
      apply (Hs f' args' ty' us); [right; exact Hin|exact Hty|exact H2].
    + eapply add_to_VI; [exact HV| |exact Hvc].
      intro Hty. apply Forall_forall. intros t Ht.
      apply in_map_iff in Ht. destruct Ht as [us [<- Hus]].
      apply (Hs f args ty us); [left; reflexivity|exact Hty|].
      apply (f2_vals P sorts vs args ls HV (pi_map_ok _ _ _ Hls)).
      apply prod_in. exact Hus.
Qed.

Lemma rounds_VI (P : Ty -> tmI -> Prop) (sorts : list Ty) (dp : dpI)
    (syms : list (Sym * (list Ty * Ty))) :
  (forall f args ty us, In (f, (args, ty)) syms -> In ty sorts ->
     Forall2 (fun u a => P a u) us args -> P ty (t_sym f us)) ->
  forall n vs r, VI P sorts vs ->
  pi_rounds V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec dp syms n vs
    = pi_ok r ->
  VI P sorts r.
Proof.
  intros Hs n. induction n as [|n IH]; cbn; intros vs r HV H.
  - discriminate H.
  - apply pi_bind_ok in H. destruct H as [vc [Hvc H]].
    pose proof (round_VI P sorts dp syms vs false vc Hs HV Hvc) as HV'.
    destruct (snd vc).
    + exact (IH _ _ HV' H).
    + injection H as <-. exact HV'.
Qed.

Lemma test_values_ok (ty : Ty) (c : Cls) (os r : list Obj) :
  pi_test_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls obj_test ty c os
    = pi_ok r ->
  forall o, In o r -> obj_test c o = obj_ok.
Proof.
  revert r. induction os as [|o os IH]; cbn; intros r H x Hx.
  - injection H as <-. destruct Hx.
  - destruct (obj_test c o) eqn:Eo; cbn in H; try discriminate H.
    apply pi_bind_ok in H. destruct H as [rest [Hr H]].
    cbn in H. injection H as <-.
    destruct Hx as [<-|Hx]; [exact Eo|exact (IH _ Hr x Hx)].
Qed.

Lemma f2_in_r {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B) (y : B) :
  Forall2 R xs ys -> In y ys -> exists x, In x xs /\ R x y.
Proof.
  intro H. induction H as [|x y' xs ys Hxy H IH]; intro Hy; [destruct Hy|].
  destruct Hy as [<-|Hy].
  - exists x. split; [left; reflexivity|exact Hxy].
  - destruct (IH Hy) as [x' [Hx' Hr]]. exists x'. split; [right; exact Hx'|exact Hr].
Qed.

Lemma java_all_in (tys : list Ty) (js : list (Obj * Ty)) (o : Obj) (ty : Ty) :
  pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum Ty_eq_dec tys = pi_ok js ->
  In (o, ty) js ->
  exists c, key_lookup Ty_eq_dec ty java_tys = Some c /\ obj_test c o = obj_ok.
Proof.
  unfold pi_java_all. intro H. apply pi_bind_ok in H. destruct H as [ls [Hls H]].
  cbn in H. injection H as <-. intro Hin.
  apply in_concat in Hin. destruct Hin as [l [Hl Hin]].
  destruct (f2_in_r _ _ _ _ (pi_map_ok _ _ _ Hls) Hl) as [ty0 [_ Hty0]].
  apply pi_bind_ok in Hty0. destruct Hty0 as [os [Hos E]].
  cbn in E. injection E as <-.
  apply in_map_iff in Hin. destruct Hin as [o' [E Ho']].
  injection E as E1 E2. subst.
  unfold pi_java_values in Hos.
  destruct (key_lookup Ty_eq_dec ty java_tys) as [c|] eqn:Ek.
  - destruct (cls_enum c) as [os'|]; [|discriminate Hos].
    exists c. split; [reflexivity|]. exact (test_values_ok _ _ _ _ Hos o Ho').
  - injection Hos as <-. destruct Ho'.
Qed.

End Listing.

(* ------------------------------------------------------------------ *)
(* Part 2. Key lists and the generators of the type algebra.           *)
(* ------------------------------------------------------------------ *)

Lemma key_assoc {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  key_lookup dec k l = assoc_lookup dec k l.
Proof.
  induction l as [|[k' v] l IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma fk_unique {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v1 v2 : X) :
  In (k, v1) (first_keys dec l) -> In (k, v2) (first_keys dec l) -> v1 = v2.
Proof.
  intros H1 H2. apply first_keys_key in H1. apply first_keys_key in H2.
  rewrite H1 in H2. injection H2 as E. exact E.
Qed.

Lemma atts_from_in {V Ty En Sym Fk Att Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Ad : forall x y : Att, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) (en : En) (a : Att) (ty : Ty) :
  In (a, ty) (atts_from Ed Ad sc en) -> In (a, (en, ty)) (first_keys Ad (sch_atts sc)).
Proof.
  unfold atts_from. intro H. apply in_map_iff in H.
  destruct H as [[a' [en' ty']] [E Hin]]. cbn in E. injection E as E1 E2. subst.
  apply filter_In in Hin. destruct Hin as [Hin Hf]. cbn in Hf.
  destruct (Ed en' en) as [<-|N]; [exact Hin|discriminate Hf].
Qed.

Lemma talg_gens_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Ad : forall x y : Att, {x = y} + {x <> y})
    (Sd : forall x y : Sk, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (g : talg_gen Sk Att) (ty : Ty) :
  In (g, ty) (talg_gens Ed Ad Sd sc C T) ->
  (exists s, g = inl s /\ In (s, ty) (first_keys Sd (col_sks C)))
  \/ (exists x a en, g = inr (x, a) /\ In en (sch_ens sc)
        /\ In x (sat_en Ed T en) /\ In (a, (en, ty)) (first_keys Ad (sch_atts sc))).
Proof.
  unfold talg_gens. intro H. apply in_app_or in H. destruct H as [H|H].
  - left. apply in_map_iff in H. destruct H as [[s ty'] [E Hin]].
    cbn in E. injection E as E1 E2. subst. exists s. split; [reflexivity|exact Hin].
  - right. apply in_flat_map in H. destruct H as [en [Hen H]].
    apply in_flat_map in H. destruct H as [x [Hx H]].
    apply in_map_iff in H. destruct H as [[a ty'] [E Hin]].
    cbn in E. injection E as E1 E2. subst.
    exists x, a, en. split; [reflexivity|]. split; [exact Hen|].
    split; [exact Hx|]. exact (atts_from_in _ _ _ _ _ _ Hin).
Qed.

Lemma talg_gens_keys {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Ad : forall x y : Att, {x = y} + {x <> y})
    (Sd : forall x y : Sk, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) (C : collage V Ty En Sym Fk Att Gen Sk Obj)
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) :
  keys_agree (talg_gens Ed Ad Sd sc C T).
Proof.
  intros k v1 v2 H1 H2. apply talg_gens_in in H1. apply talg_gens_in in H2.
  destruct H1 as [[s1 [E1 Hs1]]|[x1 [a1 [en1 [E1 [_ [_ Ha1]]]]]]];
    destruct H2 as [[s2 [E Hs2]]|[x2 [a2 [en2 [E [_ [_ Ha2]]]]]]];
    subst k; try discriminate E.
  - injection E as <-. exact (fk_unique _ _ _ _ _ Hs1 Hs2).
  - injection E as <- <-. pose proof (fk_unique _ _ _ _ _ Ha1 Ha2) as E.
    injection E as _ E. exact E.
Qed.

Lemma trans_x_sym_ok {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Fd : forall x y : Fk, {x = y} + {x <> y})
    (Gd : forall x y : Gen, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (f : Sym)
    (us : list (term V Ty Sym Fk Att Gen Sk Obj))
    (ws : list (talg_term V Ty Sym Sk Att Obj)) :
  Forall2 (fun u w => trans_x Fd Gd T u = ta_ok w) us ws ->
  trans_x Fd Gd T (t_sym f us) = ta_ok (t_sym f ws).
Proof.
  intro H. induction H as [|u w us ws Hu H IH]; [reflexivity|].
  cbn [trans_x] in IH |- *. rewrite Hu.
  match type of IH with context [match ?X with _ => _ end] =>
    destruct X eqn:E; [|discriminate IH] end.
  injection IH as <-. reflexivity.
Qed.

Lemma nulls_sym {V Ty Sym Sk Att Obj : Type} (f : Sym)
    (ws : list (talg_term V Ty Sym Sk Att Obj)) :
  pi_types_nulls (t_sym f ws) = concat (map pi_types_nulls ws).
Proof. reflexivity. Qed.

(* ------------------------------------------------------------------ *)
(* Part 3. pi_types_listed.                                            *)
(* ------------------------------------------------------------------ *)

(* Required here, not at the top: Proofs.pi_stops (pulled in by
   Proofs.delta_null_types) makes pi_bind's and pi_map's type arguments
   implicit, which Part 1 writes out. *)
From CqlCoq Require Proofs.delta_null_types Spec.base_typeside_check Spec.delta_inst
  Spec.base_transform
  Spec.base_mapping.
From CqlCoq Require Proofs.delta_inst_valid Proofs.base_transform_check
  Spec.base_transform_check Spec.base_transform_shape.

(* ------------------------------------------------------------------ *)
(* Part 5a. Facts about Delta's presentation (used by Part 5).         *)
(* ------------------------------------------------------------------ *)

Module DF.
Import Spec.delta_inst Spec.base_mapping.

Lemma f2_in_l {A B : Type} (R : A -> B -> Prop) (xs : list A) (ys : list B) (x : A) :
  Forall2 R xs ys -> In x xs -> exists y, In y ys /\ R x y.
Proof.
  intro H. induction H as [|a b xs ys Hab H IH]; intro Hx; [destruct Hx|].
  destruct Hx as [<-|Hx].
  - exists b. split; [left; reflexivity|exact Hab].
  - destruct (IH Hx) as [y [Hy Hr]]. exists y. split; [right; exact Hy|exact Hr].
Qed.

Section DE.
Context (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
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
    (J : sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (A : talg V Ty Sym Sk Att2 Obj).

Local Notation RD r en := (delta_row_data V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
            V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
            Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A r en).

Lemma pres_inv out :
  delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
    = dl_ok out ->
  inst_sch (dlo_pres out) = map_src M
  /\ (forall r en, In (r, en) (inst_gens (dlo_pres out)) ->
        In en (sch_ens (map_src M)) /\ fst r = en)
  /\ (forall r en, In (r, en) (inst_gens (dlo_pres out)) ->
        exists d, RD r en = dl_ok d
          /\ forall e, In e (snd d) -> In e (inst_eqs (dlo_pres out))).
Proof.
  intro H. unfold delta_inst, dl_bind in H.
  unfold delta_rows, dl_bind in H.
  destruct (dl_map _ (sch_ens _)) as [ls|w] eqn:Hl; [|discriminate].
  cbn in H.
  destruct (dl_map _ (concat ls)) as [data|w] eqn:Hd; [|discriminate].
  cbn in H.
  destruct (dl_map _ (talg_eqs A)) as [e1|w] eqn:He; [|discriminate].
  cbn in H.
  destruct (dl_map _ (talg_sks A)) as [e2|w] eqn:Hs; [|discriminate].
  cbn in H. injection H as <-. cbn [dlo_pres inst_sch inst_gens inst_eqs].
  pose proof (Proofs.delta_inst_valid.delta_rows_aux V Ty Sym En1 Fk1 Att1 En2 Fk2
    Att2 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J _ _ Hl) as HR.
  apply Proofs.delta_inst_valid.dl_map_forall2 in Hd.
  split; [reflexivity|]. split.
  - intros r en Hin. apply HR in Hin. destruct Hin as [Hen [en2 [x [_ [_ ->]]]]].
    split; [exact Hen|reflexivity].
  - intros r en Hin. destruct (f2_in_l _ _ _ _ Hd Hin) as [d [Hdin Hrd]].
    exists d. split; [exact Hrd|].
    intros e Hein. apply in_or_app. right. apply in_or_app. left.
    apply in_flat_map. exists d. split; [exact Hdin|exact Hein].
Qed.

Lemma rd_fk_eq r en d fk dst :
  RD r en = dl_ok d ->
  In (fk, dst) (fks_from En1_eq_dec Fk1_eq_dec (map_src M) en) ->
  exists y e1,
    key_lookup Fk1_eq_dec fk (sch_fks (map_src M)) = Some (e1, fst y)
    /\ In (Build_inst_eq (t_fk fk (t_gen r)) (t_gen y)) (snd d).
Proof.
  intros H Hin. unfold delta_row_data in H.
  apply Proofs.delta_inst_valid.dl_bind_ok in H. destruct H as [fks [Hf H]].
  apply Proofs.delta_inst_valid.dl_bind_ok in H. destruct H as [atts [Ha H]].
  cbv beta zeta in H. injection H as <-. cbn [snd].
  apply Proofs.delta_inst_valid.dl_map_forall2 in Hf.
  destruct (f2_in_l _ _ _ _ Hf Hin) as [b [Hb Hfb]]. cbv beta in Hfb. cbn [fst] in Hfb.
  apply Proofs.delta_inst_valid.dl_bind_ok in Hfb. destruct Hfb as [y [Hy E]].
  injection E as <-.
  destruct (Proofs.delta_inst_valid.delta_fk_spec V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Fk1_eq_dec Fk2_eq_dec M J fk r y Hy)
    as [q [p [y0 [e1 [_ [_ [Hk _]]]]]]].
  exists y, e1. split; [exact Hk|].
  apply in_or_app. left. apply in_flat_map. exists (fk, y). split; [exact Hb|].
  cbn [fst snd]. unfold delta_eq_if, delta_term_eqb. cbn. left. reflexivity.
Qed.

Lemma rd_att_eq r en d att ty :
  RD r en = dl_ok d ->
  In (att, ty) (atts_from En1_eq_dec Att1_eq_dec (map_src M) en) ->
  exists e, In (Build_inst_eq (t_att att (t_gen r)) e) (snd d).
Proof.
  intros H Hin. unfold delta_row_data in H.
  apply Proofs.delta_inst_valid.dl_bind_ok in H. destruct H as [fks [Hf H]].
  apply Proofs.delta_inst_valid.dl_bind_ok in H. destruct H as [atts [Ha H]].
  cbv beta zeta in H. injection H as <-. cbn [snd].
  apply Proofs.delta_inst_valid.dl_map_forall2 in Ha.
  destruct (f2_in_l _ _ _ _ Ha Hin) as [b [Hb Hab]]. cbv beta in Hab. cbn [fst] in Hab.
  apply Proofs.delta_inst_valid.dl_bind_ok in Hab. destruct Hab as [v [_ Hab]].
  apply Proofs.delta_inst_valid.dl_bind_ok in Hab. destruct Hab as [e [Hemb E]].
  injection E as <-.
  exists e. apply in_or_app. right. apply in_flat_map. exists ((att, v), e).
  split; [exact Hb|]. cbn [fst snd]. unfold delta_eq_if, delta_term_eqb.
  destruct e; try (cbn; left; reflexivity).
  exfalso.
  destruct v; cbn in Hemb; try discriminate Hemb;
    try (match type of Hemb with context [match ?a with end] => destruct a end);
    try (apply Proofs.delta_inst_valid.dl_bind_ok in Hemb;
         destruct Hemb as [? [_ Hemb]]; discriminate Hemb).
Qed.

End DE.

Lemma in_fks_from {V Ty En Sym Fk Att Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Fd : forall x y : Fk, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) (fk : Fk) (src dst : En) :
  In (fk, (src, dst)) (first_keys Fd (sch_fks sc)) ->
  In (fk, dst) (fks_from Ed Fd sc src).
Proof.
  intro H. unfold fks_from. apply in_map_iff. exists (fk, (src, dst)).
  split; [reflexivity|]. apply filter_In. split; [exact H|]. cbn.
  destruct (Ed src src); [reflexivity|contradiction].
Qed.

Lemma in_atts_from {V Ty En Sym Fk Att Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (Ad : forall x y : Att, {x = y} + {x <> y})
    (sc : schema V Ty En Sym Fk Att Obj) (a : Att) (en : En) (ty : Ty) :
  In (a, (en, ty)) (first_keys Ad (sch_atts sc)) ->
  In (a, ty) (atts_from Ed Ad sc en).
Proof.
  intro H. unfold atts_from. apply in_map_iff. exists (a, (en, ty)).
  split; [reflexivity|]. apply filter_In. split; [exact H|]. cbn.
  destruct (Ed en en); [reflexivity|contradiction].
Qed.

Lemma sat_en_rows {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (x : nat) (en : En) :
  In x (sat_en Ed T en) -> exists tx, In (x, (en, tx)) (sat_rows T).
Proof.
  unfold sat_en. intro H. apply in_map_iff in H. destruct H as [[x0 tx] [E Hin]].
  cbn in E. subst x0. exists tx. exact (rows_of_in _ _ _ _ _ Hin).
Qed.

Lemma rows_sat_en {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Ed : forall x y : En, {x = y} + {x <> y})
    (T : sat_tables V Ty En Sym Fk Att Gen Sk Obj) (y : nat) (en : En) tx :
  In (y, (en, tx)) (sat_rows T) -> In y (sat_en Ed T en).
Proof.
  intro H. unfold sat_en, rows_of. apply in_map_iff. exists (y, tx).
  split; [reflexivity|]. apply in_map_iff. exists (y, (en, tx)).
  split; [reflexivity|]. apply filter_In. split; [exact H|]. cbn.
  destruct (Ed en en); [reflexivity|contradiction].
Qed.

End DF.

Section Listed.
Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type}.
Context (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
        (cls_enum : Cls -> option (list Obj)).
Context (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
        (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
        (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
        (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
        (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
        (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
        (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
        (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
        (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
        (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
        (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
        (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}).
Context (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
        (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
        (fuel size : nat)
        (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
        (IP : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
        (IT : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
        (A : talg V Ty Sym Sk Att1 Obj).
Context (HS :
  saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP = run_ok IT).
Context (HTA :
  talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IP) (inst_collage IP) IT = ta_ok A).

Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation Dcl := (pi_types_decls (sch_ts (inst_sch IP)) java_tys A).
Local Abbreviation sorts := (pi_tys V Ty Sym En1 Fk1 Att1 Gen Sk Obj IP).

Lemma talg_sks_A :
  talg_sks A = talg_gens En1_eq_dec Att1_eq_dec Sk_eq_dec (inst_sch IP)
                 (inst_collage IP) IT.
Proof.
  pose proof HTA as H. unfold talg_of in H.
  match type of H with context [match ?X with _ => _ end] =>
    destruct X; [|discriminate H] end.
  match type of H with context [match ?X with _ => _ end] =>
    destruct X; [|discriminate H] end.
  injection H as <-. reflexivity.
Qed.

Lemma talg_sks_keys : keys_agree (talg_sks A).
Proof. rewrite talg_sks_A. apply talg_gens_keys. Qed.

(* A value u listed at ty is good: read into A it is a term of type ty
   whose labelled nulls are generators of A. *)
Definition Good (ty : Ty) (u : tmI) : Prop :=
  exists w : talg_term V Ty Sym Sk Att1 Obj,
    trans_x Fk1_eq_dec Gen_eq_dec IT u = ta_ok w
    /\ has_sort obj_test Dcl [] [] w (s_ty ty)
    /\ (forall g, In g (pi_types_nulls w) -> In g (map fst (talg_sks A))).

Lemma good_gen (g : talg_gen Sk Att1) (ty : Ty) :
  In (g, ty) (talg_sks A) -> In ty sorts ->
  has_sort obj_test Dcl [] [] (t_sk g : talg_term V Ty Sym Sk Att1 Obj) (s_ty ty)
  /\ (forall g', In g' (pi_types_nulls (t_sk g : talg_term V Ty Sym Sk Att1 Obj)) ->
                 In g' (map fst (talg_sks A))).
Proof.
  intros Hg Hs. split.
  - eapply hs_sk; [|exact Hs]. unfold pi_types_decls. cbn [td_sks].
    apply (proj2 (maps_to_iff_in_proof _ _ (talg_gen_eq_dec Att1_eq_dec Sk_eq_dec)
                    _ _ _ talg_sks_keys)).
    exact Hg.
  - intros g' Hg'. cbn in Hg'. destruct Hg' as [<-|[]].
    apply in_map_iff. exists (g, ty). split; [reflexivity|exact Hg].
Qed.

Lemma good_obj (o : Obj) (ty : Ty) (c : Cls) :
  key_lookup Ty_eq_dec ty java_tys = Some c -> obj_test c o = obj_ok ->
  In ty sorts -> Good ty (t_obj o ty).
Proof.
  intros Ek Eo Hty. exists (t_obj o ty). split; [reflexivity|]. split.
  - eapply hs_obj; [|exact Eo|exact Hty]. unfold pi_types_decls. cbn [td_java_tys].
    apply (assoc_lookup_correct_proof _ _ Ty_eq_dec). rewrite <- key_assoc. exact Ek.
  - intros g Hg. cbn in Hg. destruct Hg.
Qed.

Lemma good_value (g : talg_gen Sk Att1) (ty : Ty) (u : tmI) :
  In (g, ty) (pi_talg_gens V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec Att1_eq_dec
                Sk_eq_dec IP IT) ->
  pi_talg_value V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT g = pi_ok u ->
  In ty sorts -> Good ty u.
Proof.
  intros Hin Hu Hty.
  assert (Hin2 : In (g, ty) (talg_gens En1_eq_dec Att1_eq_dec Sk_eq_dec (inst_sch IP)
                               (inst_collage IP) IT)) by exact Hin.
  assert (Hin' : In (g, ty) (talg_sks A)) by (rewrite talg_sks_A; exact Hin2).
  destruct (good_gen _ _ Hin' Hty) as [Hs Hn].
  destruct g as [s|[x a]]; cbn in Hu.
  - injection Hu as <-. exists (t_sk (inl s)). split; [reflexivity|].
    split; [exact Hs|exact Hn].
  - destruct (sat_repr IT x) as [r|] eqn:Er; [|discriminate Hu].
    injection Hu as <-.
    destruct (talg_gens_in _ _ _ _ _ _ _ _ Hin2)
      as [[s [E _]]|[x' [a' [en [E [_ [Hx _]]]]]]]; [discriminate E|].
    injection E as E1 E2. subst x' a'.
    destruct (sat_en_repr En1_eq_dec Fk1_eq_dec Gen_eq_dec (inst_sch IP) dI fuel
                (inst_collage IP) IT HS x en Hx) as [r' [Er' Hnf]].
    rewrite Er in Er'. injection Er' as <-.
    exists (t_sk (inr (x, a))). split.
    + cbn [trans_x]. rewrite Hnf. reflexivity.
    + split; [exact Hs|exact Hn].
Qed.

Lemma goods_f2 (us : list tmI) (args : list Ty) :
  Forall2 (fun u a => Good a u) us args ->
  exists ws : list (talg_term V Ty Sym Sk Att1 Obj),
    Forall2 (fun u w => trans_x Fk1_eq_dec Gen_eq_dec IT u = ta_ok w) us ws
    /\ Forall2 (fun w a => has_sort obj_test Dcl [] [] w (s_ty a)) ws args
    /\ (forall g, In g (concat (map pi_types_nulls ws)) ->
                  In g (map fst (talg_sks A))).
Proof.
  intro H. induction H as [|u a us args [w [Hw [Hs Hn]]] H IH].
  - exists []. split; [constructor|]. split; [constructor|].
    intros g Hg. cbn in Hg. destruct Hg.
  - destruct IH as [ws [H1 [H2 H3]]]. exists (w :: ws).
    split; [constructor; assumption|]. split; [constructor; assumption|].
    intros g Hg. cbn in Hg. apply in_app_or in Hg.
    destruct Hg as [Hg|Hg]; [exact (Hn g Hg)|exact (H3 g Hg)].
Qed.

Lemma good_sym (f : Sym) (args : list Ty) (ty : Ty) (us : list tmI) :
  In (f, (args, ty)) (first_keys Sym_eq_dec
    (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts (inst_sch IP))))) ->
  In ty sorts -> Forall2 (fun u a => Good a u) us args -> Good ty (t_sym f us).
Proof.
  intros Hf Hty H. destruct (goods_f2 _ _ H) as [ws [H1 [H2 H3]]].
  exists (t_sym f ws). split; [exact (trans_x_sym_ok _ _ _ _ _ _ H1)|]. split.
  - eapply hs_sym; [|exact H2|exact Hty]. unfold pi_types_decls. cbn [td_sig].
    apply (assoc_lookup_correct_proof _ _ Sym_eq_dec). rewrite <- key_assoc.
    exact (first_keys_key _ _ _ _ _ _ Hf).
  - intros g Hg. rewrite nulls_sym in Hg. exact (H3 g Hg).
Qed.

Lemma values_good (dp : built V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
    (js : list (Obj * Ty)) (vs : list (Ty * list tmI)) :
  pi_java_all V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum Ty_eq_dec sorts = pi_ok js ->
  pi_values V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec Sym_eq_dec
    En1_eq_dec Att1_eq_dec Sk_eq_dec fuel IP IT dp js = pi_ok vs ->
  VI Good sorts vs.
Proof.
  intros Hjs H. unfold pi_values in H. cbv zeta in H.
  apply pi_bind_ok in H. destruct H as [vs1 [H1 H]].
  apply pi_bind_ok in H. destruct H as [vs2 [H2 H]].
  eapply rounds_VI; [| |exact H].
  - intros f args ty us Hf Hty Hus. exact (good_sym f args ty us Hf Hty Hus).
  - eapply add_gens_VI; [| |exact H2].
    + eapply add_java_VI; [| |exact H1].
      * intros ty l Hin. apply in_map_iff in Hin. destruct Hin as [ty' [E Hin]].
        injection E as E1 E2. subst. split; [exact Hin|constructor].
      * intros o ty Hin Hty.
        destruct (java_all_in _ _ _ _ _ _ _ _ Hjs Hin) as [c [Ek Eo]].
        exact (good_obj o ty c Ek Eo Hty).
    + intros g ty u Hin Hu Hty. exact (good_value g ty u Hin Hu Hty).
Qed.

Lemma listed_main
    (o : pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (vs : list (Ty * list tmI)) (ty : Ty) (us : list tmI) (u : tmI) :
  pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
  po_values o = Some vs -> In (ty, us) vs -> In u us ->
  exists w,
    trans_x Fk1_eq_dec Gen_eq_dec IT u = ta_ok w
    /\ pi_types_sort obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Att1_eq_dec Sk_eq_dec
         (sch_ts (inst_sch IP)) java_tys A w = type_ok (s_ty ty)
    /\ (forall g, In g (pi_types_nulls w) -> In g (map fst (talg_sks A))).
Proof.
  intros HP Hv Hin Hu.
  unfold pi_inst in HP. rewrite HS in HP. unfold pi_of_tables in HP.
  apply pi_bind_ok in HP. destruct HP as [pres [_ HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [js [Hjs HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [ovs [Hovs HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [parts [_ HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [fks [_ HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [atts [_ HP]]. cbv beta zeta in HP.
  injection HP as <-. cbn in Hv. subst ovs.
  revert Hjs Hovs.
  match goal with |- context [if ?b then _ else _] => destruct b end;
    intros Hjs Hovs; [|discriminate Hovs].
  apply pi_bind_ok in Hovs. destruct Hovs as [vs' [Hvs E]].
  cbn in E. injection E as <-.
  destruct (values_good _ _ _ Hjs Hvs ty us Hin) as [_ Hf].
  destruct (proj1 (Forall_forall _ _) Hf u Hu) as [w [Hw [Hs Hn]]].
  exists w. split; [exact Hw|]. split; [|exact Hn].
  unfold pi_types_sort. apply term_type_correct_proof. exact Hs.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 4. pi_types, reduced to the fixed nulls (FixedGood).           *)
(* ------------------------------------------------------------------ *)

Local Abbreviation ydec := (pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation PR4 X :=
  (pi_run V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls X).

Lemma kl_app {K X : Type} (dec : forall x y : K, {x = y} + {x <> y}) (k : K)
    (l1 l2 : list (K * X)) :
  key_lookup dec k (l1 ++ l2)
  = match key_lookup dec k l1 with Some x => Some x | None => key_lookup dec k l2 end.
Proof.
  induction l1 as [|[k' x] l1 IH]; cbn; [reflexivity|].
  destruct (dec k k'); [reflexivity|exact IH].
Qed.

Lemma number_in {X : Type} (n : nat) (l : list X) (i : nat) (x : X) :
  In (i, x) (pi_number n l) -> In x l.
Proof.
  revert n. induction l as [|y l IH]; cbn; intros n H; [destruct H|].
  destruct H as [E|H].
  - injection E as _ <-. left. reflexivity.
  - right. exact (IH _ H).
Qed.

Lemma plan_prefix t D gens ch pl :
  forall acc sks,
  pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec
    Att2_eq_dec t D IP gens ch pl acc = pi_ok sks ->
  exists rest, sks = acc ++ rest.
Proof.
  induction pl as [|[g [u|]] pl IH]; intros acc sks H; cbn [pi_apply_plan] in H.
  - injection H as <-. exists []. rewrite app_nil_r. reflexivity.
  - match type of H with context [match ?X with _ => _ end] =>
      destruct X as [w|m]; [|discriminate H] end.
    destruct (IH _ _ H) as [rest E]. exists ((g, w) :: rest).
    rewrite E, <- app_assoc. reflexivity.
  - match type of H with context [match ?X with _ => _ end] =>
      destruct X as [iv|]; [|discriminate H] end.
    destruct (IH _ _ H) as [rest E]. exists ((g, snd iv) :: rest).
    rewrite E, <- app_assoc. reflexivity.
Qed.

(* Where the image of a null g comes from: the starting list, a chosen
   value (the first plan entry for g says free), or a plan term (the
   first plan entry for g has a term). *)
Lemma plan_split t D gens ch pl :
  forall acc sks,
  pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec
    Att2_eq_dec t D IP gens ch pl acc = pi_ok sks ->
  forall g v, key_lookup ydec g sks = Some v ->
  key_lookup ydec g acc = Some v
  \/ (exists iv, key_lookup ydec g pl = Some None
                 /\ key_lookup ydec g ch = Some iv /\ v = snd iv)
  \/ (exists u, key_lookup ydec g pl = Some (Some u)).
Proof.
  induction pl as [|[g0 ou] pl IH]; intros acc sks H g v Hv.
  - cbn [pi_apply_plan] in H. injection H as <-. left. exact Hv.
  - destruct (key_lookup ydec g acc) as [w|] eqn:Ea.
    + left. destruct (plan_prefix _ _ _ _ _ _ _ H) as [rest E]. subst sks.
      rewrite kl_app, Ea in Hv. exact Hv.
    + right. pose proof H as H0. cbn [pi_apply_plan] in H. destruct ou as [u|].
      * destruct (ydec g g0) as [<-|ne].
        -- right. exists u. cbn [key_lookup].
           destruct (ydec g g) as [_|n]; [reflexivity|contradiction].
        -- match type of H with context [match ?X with _ => _ end] =>
             destruct X as [w|m]; [|discriminate H] end.
           destruct (IH _ _ H g v Hv) as [Hacc|[Hfr|Hfx]].
           ++ rewrite kl_app, Ea in Hacc. cbn [key_lookup] in Hacc.
              destruct (ydec g g0); [contradiction|discriminate Hacc].
           ++ left. cbn [key_lookup]. destruct (ydec g g0); [contradiction|exact Hfr].
           ++ right. cbn [key_lookup]. destruct (ydec g g0); [contradiction|exact Hfx].
      * match type of H with context [match ?X with _ => _ end] =>
          destruct X as [iv|] eqn:Ec; [|discriminate H] end.
        destruct (ydec g g0) as [<-|ne].
        -- left. exists iv. cbn [key_lookup].
           destruct (ydec g g) as [_|n]; [|contradiction].
           split; [reflexivity|]. split; [exact Ec|].
           destruct (plan_prefix _ _ _ _ _ _ _ H) as [rest E]. subst sks.
           rewrite !kl_app, Ea in Hv. cbn [key_lookup] in Hv.
           destruct (ydec g g) as [_|n]; [|contradiction].
           injection Hv as <-. reflexivity.
        -- destruct (IH _ _ H g v Hv) as [Hacc|[Hfr|Hfx]].
           ++ rewrite kl_app, Ea in Hacc. cbn [key_lookup] in Hacc.
              destruct (ydec g g0); [contradiction|discriminate Hacc].
           ++ left. cbn [key_lookup]. destruct (ydec g g0); [contradiction|exact Hfr].
           ++ right. cbn [key_lookup]. destruct (ydec g g0); [contradiction|exact Hfx].
Qed.

(* A chosen value of a null g is one of the listed values of g's type. *)
Lemma choices_in t D (vs : list (Ty * list tmI)) fs :
  forall ncs,
  pi_null_choices V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec
    Att2_eq_dec t D vs fs = pi_ok ncs ->
  forall ch, In ch ncs -> forall g iv, In (g, iv) ch ->
  exists ty l, key_lookup ydec g (inst_sks D) = Some ty
               /\ In (ty, l) vs /\ In (snd iv) l.
Proof.
  induction fs as [|g0 fs IH]; intros ncs H ch Hch g iv Hin;
    cbn [pi_null_choices] in H.
  - injection H as <-. destruct Hch as [<-|[]]. destruct Hin.
  - match type of H with context [match ?X with _ => _ end] =>
      destruct X as [ty0|] eqn:Ek; [|discriminate H] end.
    apply pi_bind_ok in H. destruct H as [l [Hl H]].
    apply pi_bind_ok in H. destruct H as [rest [Hr H]].
    injection H as <-. apply in_flat_map in Hch. destruct Hch as [iv0 [Hiv0 Hch]].
    apply in_map_iff in Hch. destruct Hch as [c [<- Hc]].
    destruct Hin as [E|Hin].
    + injection E as <- <-. exists ty0, l. split; [exact Ek|].
      split; [eapply vals_get_in; exact Hl|].
      destruct iv0 as [i x]. exact (number_in _ _ _ _ Hiv0).
    + exact (IH _ Hr _ Hc _ _ Hin).
Qed.

Lemma elems_in t dp D pl :
  forall cs es,
  pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec t dp D IP IT pl cs = pi_ok es ->
  forall alpha, In alpha es ->
  exists a ch T, In (a, ch) cs
    /\ pi_candidate V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec
         Att2_eq_dec t D IP IT pl a ch = pi_ok T
    /\ pi_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
         Att2_eq_dec Gen_eq_dec Sk_eq_dec t dp T = pi_ok true
    /\ pe_tf alpha = T.
Proof.
  induction cs as [|[a ch] cs IH]; intros es H alpha Hal; cbn [pi_elems] in H.
  - injection H as <-. destruct Hal.
  - apply pi_bind_ok in H. destruct H as [T [HT H]].
    apply pi_bind_ok in H. destruct H as [keep [Hk H]].
    apply pi_bind_ok in H. destruct H as [rest [Hr H]].
    injection H as <-. destruct keep.
    + destruct Hal as [<-|Hal].
      * exists a, ch, T. split; [left; reflexivity|].
        split; [exact HT|]. split; [exact Hk|reflexivity].
      * destruct (IH _ Hr _ Hal) as [a' [ch' [T' [H1 H2]]]].
        exists a', ch', T'. split; [right; exact H1|exact H2].
    + destruct (IH _ Hr _ Hal) as [a' [ch' [T' [H1 H2]]]].
      exists a', ch', T'. split; [right; exact H1|exact H2].
Qed.

(* THE GAP. A null of Delta_M(y(t)) that the plan fixes (its first plan
   entry is a term u) gets, in a kept candidate, an image that is Good
   at the null's type -- given that every chosen free-null value is Good
   at its null's type. This is facts 11 + 13 + 17 of statement.md
   (pi-apply-all-sorted, sort-transport-carriers, trans_x defined on
   search-term images). The check pi_keep is a premise on purpose: by examples U4 / G1 the plan can fix a null by a term whose image is
   ill typed (an attribute of S at an undeclared type, or an fk into an
   entity outside sch_ens); only the check of Delta's equations rejects
   such a candidate, so without pi_keep this Prop would be false. *)
Definition FixedGood : Prop :=
  forall (t : En2) YT DO pl a ch gens sks dp g u ty v,
    inst_sch IP = Spec.base_mapping.map_src M ->
    Spec.base_typeside_check.ts_wf java_tys obj_test (sch_ts (inst_sch IP)) ->
    pi_types_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec dY ->
    saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP = run_ok IT ->
    talg_of V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec (inst_sch IP) (inst_collage IP) IT = ta_ok A ->
    pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Obj_eq_dec dY fuel size M t = pi_ok (YT, (DO, pl)) ->
    In t (sch_ens (Spec.base_mapping.map_dst M)) ->
    In a (pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT
            (inst_gens (Spec.delta_inst.dlo_pres DO))) ->
    pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a = pi_ok gens ->
    pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec
      Att2_eq_dec t (Spec.delta_inst.dlo_pres DO) IP gens ch pl [] = pi_ok sks ->
    pi_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec t dp
      (Spec.base_transform.Build_transform (Spec.delta_inst.dlo_pres DO) IP gens sks) = pi_ok true ->
    (forall g' iv ty', In (g', iv) ch ->
       key_lookup ydec g' (inst_sks (Spec.delta_inst.dlo_pres DO)) = Some ty' ->
       Good ty' (snd iv)) ->
    key_lookup ydec g pl = Some (Some u) ->
    key_lookup ydec g (inst_sks (Spec.delta_inst.dlo_pres DO)) = Some ty ->
    key_lookup ydec g sks = Some v ->
    Good ty v.

Lemma types_main (HFix : FixedGood)
    (o : pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
    (key : En2 * nat) (vals : list (Att2 * tmI)) (att : Att2) (ty : Ty) (v : tmI) :
  inst_sch IP = Spec.base_mapping.map_src M ->
  Spec.base_typeside_check.ts_wf java_tys obj_test (sch_ts (inst_sch IP)) ->
  pi_types_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
    Att2_eq_dec pi_unit_eq_dec empty_set_eq_dec Obj_eq_dec En2_eq_dec dY ->
  pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP = pi_ok o ->
  In (key, vals) (po_atts o) -> In (att, v) vals ->
  In (att, ty) (atts_from En2_eq_dec Att2_eq_dec (Spec.base_mapping.map_dst M) (fst key)) ->
  Good ty v.
Proof.
  intros Hsch Hts HdY HP Hkey Hv Hty.
  unfold pi_inst in HP. rewrite HS in HP. unfold pi_of_tables in HP.
  apply pi_bind_ok in HP. destruct HP as [pres [Hpres HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [js [Hjs HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [ovs [Hovs HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [parts [Hparts HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [fks [_ HP]]. cbv beta zeta in HP.
  apply pi_bind_ok in HP. destruct HP as [atts [Hatts HP]]. cbv beta zeta in HP.
  injection HP as <-. cbn [po_atts] in Hkey.
  set (vs := match ovs with Some vs => vs | None => [] end) in *.
  assert (HVI : VI Good sorts vs).
  { subst vs. revert Hjs Hovs.
    match goal with |- context [if ?b then _ else _] => destruct b end;
      intros Hjs Hovs.
    - apply pi_bind_ok in Hovs. destruct Hovs as [vs' [Hvs E]].
      cbn in E. injection E as <-. exact (values_good _ _ _ Hjs Hvs).
    - injection Hovs as <-. intros ty0 l0 []. }
  (* the row and the attribute *)
  unfold pi_att_table in Hatts. apply pi_bind_ok in Hatts.
  destruct Hatts as [ls [Hls E]]. injection E as <-.
  apply in_concat in Hkey. destruct Hkey as [l1 [Hl1 Hkey]].
  apply pi_map_ok in Hls. destruct (f2_in_r _ _ _ _ Hls Hl1) as [P [HPin HPl]].
  apply pi_map_ok in HPl. destruct (f2_in_r _ _ _ _ HPl Hkey) as [[j alpha] [Hja Hjv]].
  cbv beta in Hjv. apply pi_bind_ok in Hjv. destruct Hjv as [vals' [Hvals E]].
  injection E as Ek Ev. subst key vals'. cbn [fst snd] in Hty.
  apply pi_map_ok in Hvals. destruct (f2_in_r _ _ _ _ Hvals Hv) as [[att' tyA] [_ Hone]].
  unfold pi_att_one in Hone. cbv zeta in Hone.
  match type of Hone with context [match ?X with _ => _ end] =>
    destruct X as [xg|] eqn:Exg; [|discriminate Hone] end.
  match type of Hone with context [match ?X with _ => _ end] =>
    destruct X as [v0|] eqn:Esk; [|discriminate Hone] end.
  injection Hone as E1 E2. cbn [fst] in E1. subst att' v0.
  (* the part *)
  apply pi_map_ok in Hparts. destruct (f2_in_r _ _ _ _ Hparts HPin) as [tp [Htp Hpart]].
  apply pi_map_ok in Hpres. destruct (f2_in_r _ _ _ _ Hpres Htp) as [t [Ht Hpt]].
  apply pi_bind_ok in Hpt. destruct Hpt as [pr [Hprep E]]. injection E as <-.
  destruct pr as [YT [DO pl]].
  unfold pi_part_of in Hpart. cbv zeta in Hpart. cbn [fst snd] in Hpart.
  apply pi_bind_ok in Hpart. destruct Hpart as [ncs [Hncs Hpart]].
  apply pi_bind_ok in Hpart. destruct Hpart as [es [Hes E]]. injection E as <-.
  cbn [pp_en pp_ytab pp_elems] in Hty, Exg, Hja, Esk.
  apply number_in in Hja.
  destruct (elems_in _ _ _ _ _ _ Hes _ Hja) as [a [ch [T [Hach [Hcand [Hkeep ET]]]]]].
  cbn [fst snd] in Esk. rewrite ET in Esk.
  apply in_flat_map in Hach. destruct Hach as [a' [Ha Hach]].
  apply in_map_iff in Hach. destruct Hach as [ch' [E Hch]]. injection E as -> ->.
  unfold pi_candidate in Hcand. apply pi_bind_ok in Hcand.
  destruct Hcand as [gens [Hgens Hcand]]. apply pi_bind_ok in Hcand.
  destruct Hcand as [sks [Hsks E]]. injection E as <-.
  unfold Spec.base_transform.tf_sk_img in Esk. cbn [Spec.base_transform.tf_sks] in Esk. rewrite <- key_assoc in Esk.
  (* the type of the null *)
  pose proof (CqlCoq.Proofs.delta_null_types.delta_null_types_proof V Ty Sym En1
    Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel
    size M t YT DO pl Hprep) as [_ [HD2 _]].
  destruct (HD2 xg att ty Exg Hty) as [_ Hdt].
  destruct (Hdt ydec) as [Hkl _].
  (* chosen values are Good *)
  assert (Hch_good : forall g' iv ty', In (g', iv) ch ->
            key_lookup ydec g' (inst_sks (Spec.delta_inst.dlo_pres DO)) = Some ty' ->
            Good ty' (snd iv)).
  { intros g' iv ty' Hin Hk'.
    destruct (choices_in _ _ _ _ _ Hncs _ Hch _ _ Hin) as [ty0 [l [Hk0 [Hl Hiv]]]].
    rewrite Hk0 in Hk'. injection Hk' as <-.
    destruct (HVI _ _ Hl) as [_ Hf]. exact (proj1 (Forall_forall _ _) Hf _ Hiv). }
  destruct (plan_split _ _ _ _ _ _ _ Hsks _ _ Esk) as [Hacc|[[iv [_ [Hiv ->]]]|[u Hu]]].
  - discriminate Hacc.
  - exact (Hch_good _ iv ty (key_lookup_in _ _ _ _ _ _ Hiv) Hkl).
  - exact (HFix t YT DO pl a ch gens sks _ _ u ty v Hsch Hts HdY HS HTA Hprep Ht Ha
             Hgens Hsks Hkeep Hch_good Hu Hkl Esk).
Qed.

(* ------------------------------------------------------------------ *)
(* Part 5b. FixedGood: the search terms are well behaved under every   *)
(* candidate that the check keeps.                                     *)
(* ------------------------------------------------------------------ *)

Local Abbreviation rowT := (Spec.delta_inst.delta_row En1).
Local Abbreviation ygenT := (talg_gen Empty_set Att2).
Local Abbreviation tmD := (term V Ty Sym Fk1 Att1 rowT ygenT Obj).
Local Abbreviation rdec := (pi_row_eq_dec En1_eq_dec).

Lemma f2_impl {X Y : Type} (P Q : X -> Y -> Prop) (xs : list X) (ys : list Y) :
  (forall x y, P x y -> Q x y) -> Forall2 P xs ys -> Forall2 Q xs ys.
Proof.
  intros HPQ H. induction H as [|x y xs ys Hxy H IH]; constructor; [|exact IH].
  exact (HPQ _ _ Hxy).
Qed.

Lemma sort_eqb_eq (a b : Ty + En1) :
  pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec a b = true -> a = b.
Proof.
  destruct a as [x|x], b as [y|y]; cbn; intro H; try discriminate H.
  - destruct (Ty_eq_dec x y) as [<-|_]; [reflexivity|discriminate H].
  - destruct (En1_eq_dec x y) as [<-|_]; [reflexivity|discriminate H].
Qed.

Lemma pi_args_in (l : list (tmD * (Ty + En1))) :
  forall tys us,
  In us (pi_args V Ty Sym En1 Fk1 Att1 Att2 Obj Ty_eq_dec En1_eq_dec l tys) ->
  Forall2 (fun u a => In (u, inl a) l) us tys.
Proof.
  intro tys. induction tys as [|a tys IH]; intros us H; cbn [pi_args] in H.
  - destruct H as [<-|[]]. constructor.
  - apply in_flat_map in H. destruct H as [[s so] [Hp H]]. cbn [fst snd] in H.
    destruct (pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl a)) eqn:E;
      [|destruct H].
    apply in_map_iff in H. destruct H as [r [<- Hr]].
    apply sort_eqb_eq in E. subst so.
    constructor; [exact Hp|apply IH; exact Hr].
Qed.

Lemma pi_new_sub (l ts : list (tmD * (Ty + En1))) p :
  In p (pi_new V Ty Sym En1 Fk1 Att1 Att2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
          En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec l ts) ->
  In p ts.
Proof.
  revert l. induction ts as [|q ts IH]; intros l H; cbn [pi_new] in H; [destruct H|].
  match type of H with context [if ?b then _ else _] => destruct b end.
  - right. exact (IH _ H).
  - destruct H as [<-|H]; [left; reflexivity|right; exact (IH _ H)].
Qed.

Lemma fix_ask_in (t : En2) q (g : ygenT) (ty : Ty) :
  forall (ts : list (tmD * (Ty + En1))) s,
  pi_fix_ask V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls Ty_eq_dec En1_eq_dec
    t q g ty ts = pi_ok (Some s) ->
  In (s, inl ty) ts.
Proof.
  intro ts. induction ts as [|[s0 so] ts IH]; intros s H; cbn [pi_fix_ask] in H.
  - discriminate H.
  - destruct (pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so (inl ty)) eqn:E.
    + destruct (q [] (t_sk g) s0); try discriminate H.
      all: first [ injection H as <-; apply sort_eqb_eq in E; subst so; left; reflexivity
                 | right; exact (IH _ H) ].
    + right. exact (IH _ H).
Qed.

Section Search.
Context (D : inst_pres V Ty En1 Sym Fk1 Att1 rowT ygenT Obj)
        (gens : list (rowT * tmI)).
Context (HDsch : inst_sch D = inst_sch IP).
Context (HDrow : forall r en, In (r, en) (inst_gens D) -> In en (sch_ens (inst_sch IP))).
Context (HDimg : forall r en, In (r, en) (inst_gens D) ->
  exists v x, assoc_lookup rdec r gens = Some v
    /\ talg_nf Fk1_eq_dec Gen_eq_dec IT v = Some x
    /\ In x (sat_en En1_eq_dec IT en)).
Context (HDfk : forall r src fk dst, In (r, src) (inst_gens D) ->
  In (fk, (src, dst)) (first_keys Fk1_eq_dec (sch_fks (inst_sch IP))) ->
  exists r', In (r', dst) (inst_gens D)).
Context (HDatt : forall r src att ty, In (r, src) (inst_gens D) ->
  In (att, (src, ty)) (first_keys Att1_eq_dec (sch_atts (inst_sch IP))) ->
  In ty sorts).
Context (HDsym : forall f args ty,
  In (f, (args, ty)) (first_keys Sym_eq_dec
    (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts (inst_sch IP))))) ->
  In ty sorts).

Local Abbreviation TA acc s :=
  (Spec.base_transform.tf_apply rdec ydec
     (Spec.base_transform.Build_transform D IP gens acc) s).

Definition TI (acc : list (ygenT * tmI)) (s : tmD) (so : Ty + En1) : Prop :=
  match so with
  | inl ty => exists v, TA acc s = inl v /\ Good ty v
  | inr en => (exists r, In (r, en) (inst_gens D))
      /\ exists v x, TA acc s = inl v
           /\ talg_nf Fk1_eq_dec Gen_eq_dec IT v = Some x
           /\ In x (sat_en En1_eq_dec IT en)
  end.

Definition SI (l : list (tmD * (Ty + En1))) : Prop :=
  forall acc s so, In (s, so) l -> TI acc s so.

Lemma tfa_sym acc f (us : list tmD) (vs : list tmI) :
  Forall2 (fun u v => TA acc u = inl v) us vs -> TA acc (t_sym f us) = inl (t_sym f vs).
Proof.
  intro H. induction H as [|u w us ws Hu H IH]; [reflexivity|].
  cbn [Spec.base_transform.tf_apply] in IH |- *. rewrite Hu.
  match type of IH with context [match ?X with _ => _ end] =>
    destruct X eqn:E; [|discriminate IH] end.
  injection IH as <-. reflexivity.
Qed.

Lemma goods_split acc (us : list tmD) (args : list Ty) :
  Forall2 (fun u a => exists v, TA acc u = inl v /\ Good a v) us args ->
  exists vs, Forall2 (fun u v => TA acc u = inl v) us vs
             /\ Forall2 (fun v a => Good a v) vs args.
Proof.
  intro H. induction H as [|u a us args [v [Hv Hg]] H IH].
  - exists []. split; constructor.
  - destruct IH as [vs [H1 H2]]. exists (v :: vs).
    split; constructor; assumption.
Qed.

Lemma apply_all_SI l :
  SI l ->
  SI (pi_apply_all V Ty Sym En1 Fk1 Att1 Att2 Obj Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec D l).
Proof.
  intros HL acc s so H. unfold pi_apply_all in H. cbv zeta in H.
  rewrite HDsch in H.
  apply in_app_or in H. destruct H as [H|H].
  - apply in_map_iff in H. destruct H as [[r en] [E Hin]]. injection E as <- <-.
    unfold TI. split; [exists r; exact Hin|].
    destruct (HDimg _ _ Hin) as [v [x [Hv [Hx Hxs]]]].
    exists v, x. split; [|split; assumption].
    cbn [Spec.base_transform.tf_apply]. unfold Spec.base_transform.tf_gen_img.
    cbn [Spec.base_transform.tf_gens].
    match goal with |- (match ?X with _ => _ end) = _ =>
      replace X with (Some v) by (symmetry; exact Hv) end.
    reflexivity.
  - apply in_app_or in H. destruct H as [H|H].
    + apply in_flat_map in H. destruct H as [[fk [src dst]] [Hk H]].
      cbv beta iota in H.
      apply in_flat_map in H. destruct H as [[s0 so0] [Hp H]]. cbn [fst snd] in H.
      destruct (pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so0 (inr src)) eqn:E;
        [|destruct H].
      destruct H as [E'|[]]. injection E' as <- <-.
      apply sort_eqb_eq in E. subst so0.
      assert (T0 := HL acc s0 (inr src) Hp). unfold TI in T0.
      destruct T0 as [[r Hr] [v [x [Hv [Hx Hxs]]]]].
      unfold TI. split; [exact (HDfk r src fk dst Hr Hk)|].
      destruct (DF.sat_en_rows En1_eq_dec IT x src Hxs) as [tx Hrow].
      destruct (saturate_fk_total_proof V Ty En1 Sym Fk1 Att1 Gen Sk Obj En1_eq_dec
                  Fk1_eq_dec Gen_eq_dec dI fuel (inst_sch IP) (inst_collage IP) IT
                  x src dst tx fk HS Hrow Hk) as [y [tyy [Hy Hyr]]].
      exists (t_fk fk v), y. split.
      * cbn [Spec.base_transform.tf_apply]. rewrite Hv. reflexivity.
      * split; [cbn [talg_nf]; rewrite Hx; exact Hy|].
        exact (DF.rows_sat_en En1_eq_dec IT y dst tyy Hyr).
    + apply in_app_or in H. destruct H as [H|H].
      * apply in_flat_map in H. destruct H as [[att [src ty0]] [Hk H]].
        cbv beta iota in H.
        apply in_flat_map in H. destruct H as [[s0 so0] [Hp H]]. cbn [fst snd] in H.
        destruct (pi_sort_eqb Ty En1 Ty_eq_dec En1_eq_dec so0 (inr src)) eqn:E;
          [|destruct H].
        destruct H as [E'|[]]. injection E' as <- <-.
        apply sort_eqb_eq in E. subst so0.
        assert (T0 := HL acc s0 (inr src) Hp). unfold TI in T0.
        destruct T0 as [[r Hr] [v [x [Hv [Hx Hxs]]]]].
        unfold TI. exists (t_att att v). split.
        -- cbn [Spec.base_transform.tf_apply]. rewrite Hv. reflexivity.
        -- unfold Good. exists (t_sk (inr (x, att))). split.
           ++ cbn [trans_x]. rewrite Hx. reflexivity.
           ++ apply good_gen; [|exact (HDatt r src att ty0 Hr Hk)].
              rewrite talg_sks_A. unfold talg_gens. apply in_or_app. right.
              apply in_flat_map. exists src. split; [exact (HDrow _ _ Hr)|].
              apply in_flat_map. exists x. split; [exact Hxs|].
              apply in_map_iff. exists (att, ty0). split; [reflexivity|].
              exact (DF.in_atts_from En1_eq_dec Att1_eq_dec (inst_sch IP) att src ty0 Hk).
      * apply in_flat_map in H. destruct H as [[f [args ty0]] [Hk H]].
        cbv beta iota in H.
        apply in_map_iff in H. destruct H as [us [E Hus]]. injection E as <- <-.
        unfold TI. apply pi_args_in in Hus.
        assert (H2 : Forall2 (fun u a => exists v, TA acc u = inl v /\ Good a v) us args).
        { apply (f2_impl _ _ _ _ (fun u a0 Hu => HL acc u (inl a0) Hu) Hus). }
        destruct (goods_split _ _ _ H2) as [vs [Hvs Hg]].
        exists (t_sym f vs). split; [exact (tfa_sym _ _ _ _ Hvs)|].
        exact (good_sym f args ty0 vs Hk (HDsym _ _ _ Hk) Hg).
Qed.

Lemma search_TI (t : En2) q (g : ygenT) (ty : Ty) (u : tmD) :
  forall n l, SI l ->
  pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q D g ty n l
    = pi_ok (Some u) ->
  forall acc, TI acc u (inl ty).
Proof.
  intro n. induction n as [|n IH]; intros l HL H acc; cbn [pi_fix_search] in H.
  - discriminate H.
  - cbv zeta in H. apply pi_bind_ok in H. destruct H as [r [Hr H]].
    destruct r as [s|].
    + injection H as <-. apply fix_ask_in in Hr. apply pi_new_sub in Hr.
      exact (apply_all_SI l HL acc _ _ Hr).
    + refine (IH _ _ H acc). intros acc' s so Hin. apply in_app_or in Hin.
      destruct Hin as [Hin|Hin]; [exact (HL _ _ _ Hin)|].
      apply pi_new_sub in Hin. exact (apply_all_SI l HL acc' _ _ Hin).
Qed.

End Search.

Lemma plan_lookup t q D pl g u ty :
  pi_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q size D
    = pi_ok pl ->
  key_lookup ydec g pl = Some (Some u) ->
  key_lookup ydec g (inst_sks D) = Some ty ->
  pi_fix_search V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Obj_eq_dec t q D g ty
    size [] = pi_ok (Some u).
Proof.
  unfold pi_plan. generalize (inst_sks D) as ks. intros ks H.
  apply pi_map_ok in H. revert pl H.
  induction ks as [|[g0 ty0] ks IH]; intros pl H H1 H2;
    inversion H as [|p b ks' pl' Hp Hr E1 E2]; subst.
  - discriminate H1.
  - apply pi_bind_ok in Hp. destruct Hp as [r [Hs E]]. injection E as <-.
    cbn [key_lookup fst snd] in H1, H2, Hs.
    destruct (ydec g g0) as [<-|N].
    + injection H1 as ->. injection H2 as <-. exact Hs.
    + exact (IH _ Hr H1 H2).
Qed.

Lemma plan_fixed t D gens ch :
  forall pl acc0 sks g u v,
  pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls En1_eq_dec
    Att2_eq_dec t D IP gens ch pl acc0 = pi_ok sks ->
  key_lookup ydec g acc0 = None ->
  key_lookup ydec g pl = Some (Some u) ->
  key_lookup ydec g sks = Some v ->
  exists acc, Spec.base_transform.tf_apply rdec ydec
                (Spec.base_transform.Build_transform D IP gens acc) u = inl v.
Proof.
  induction pl as [|[g0 [u0|]] pl IH]; intros acc0 sks g u v H Ha Hp Hs;
    cbn [pi_apply_plan] in H.
  - discriminate Hp.
  - match type of H with context [match ?X with _ => _ end] =>
      destruct X as [w|m] eqn:Ew; [|discriminate H] end.
    cbn [key_lookup] in Hp. destruct (ydec g g0) as [<-|N].
    + injection Hp as <-. exists acc0. rewrite Ew. f_equal.
      destruct (plan_prefix _ _ _ _ _ _ _ H) as [rest E]. subst sks.
      rewrite !kl_app, Ha in Hs. cbn [key_lookup] in Hs.
      destruct (ydec g g) as [_|n]; [|contradiction].
      injection Hs as <-. reflexivity.
    + apply (IH _ _ g u v H); [|exact Hp|exact Hs].
      rewrite kl_app, Ha. cbn [key_lookup].
      destruct (ydec g g0); [contradiction|reflexivity].
  - match type of H with context [match ?X with _ => _ end] =>
      destruct X as [iv|]; [|discriminate H] end.
    cbn [key_lookup] in Hp. destruct (ydec g g0) as [<-|N]; [discriminate Hp|].
    apply (IH _ _ g u v H); [|exact Hp|exact Hs].
    rewrite kl_app, Ha. cbn [key_lookup].
    destruct (ydec g g0); [contradiction|reflexivity].
Qed.

Lemma gens_key (gs : list (rowT * En1)) :
  forall a (gens : list (rowT * tmI)) r v,
  In a (pi_choices V Ty Sym En1 Fk1 Att1 Gen Sk Obj En1_eq_dec IT gs) ->
  Forall2 (fun p q => fst q = fst p) a gens ->
  assoc_lookup rdec r gens = Some v ->
  exists en, In (r, en) gs.
Proof.
  induction gs as [|[r0 e0] gs IH]; intros a gens r v Ha HF Hl;
    cbn [pi_choices] in Ha.
  - destruct Ha as [<-|[]]. inversion HF. subst. discriminate Hl.
  - apply in_flat_map in Ha. destruct Ha as [i [_ Ha]].
    apply in_map_iff in Ha. destruct Ha as [l [<- Hl']].
    inversion HF as [|p q a' gens' Hq Hrest E1 E2]; subst.
    destruct q as [r1 w]. cbn [fst] in Hq. subst r1.
    cbn [assoc_lookup] in Hl. destruct (rdec r r0) as [<-|N].
    + exists e0. left. reflexivity.
    + destruct (IH _ _ _ _ Hl' Hrest Hl) as [en Hen]. exists en. right. exact Hen.
Qed.

Lemma gen_imgs_fst (a : list (rowT * nat)) (gens : list (rowT * tmI)) :
  pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls IT a = pi_ok gens ->
  Forall2 (fun p q => fst q = fst p) a gens.
Proof.
  unfold pi_gen_imgs. intro H. apply pi_map_ok in H.
  refine (f2_impl _ _ _ _ _ H). intros p q Hp.
  cbv beta in Hp. destruct (sat_repr IT (snd p)); [|discriminate Hp].
  injection Hp as <-. reflexivity.
Qed.

Lemma keep_ok t dp (T : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 rowT ygenT Gen Sk Obj) :
  pi_keep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec t dp T = pi_ok true ->
  forall e, In e (inst_eqs (Spec.base_transform.tf_src T)) ->
  exists l r s,
    Spec.base_transform.tf_apply rdec ydec T (ieq_lhs e) = inl l
    /\ Spec.base_transform.tf_apply rdec ydec T (ieq_rhs e) = inl r
    /\ has_sort obj_test (Spec.base_transform_shape.tsh_decls java_tys T) [] [] l s.
Proof.
  intros H e He. unfold pi_keep in H.
  destruct (Spec.base_transform_check.tf_eqs_check java_tys obj_test V_eq_dec
              Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec rdec ydec
              Gen_eq_dec Sk_eq_dec false dp T) eqn:E.
  2: discriminate H.
  2: destruct err; discriminate H.
  destruct (proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
              _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec
              En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec rdec ydec Gen_eq_dec
              Sk_eq_dec dp T)) E e He) as [l [r [s [[Hl Hr] [Hls _]]]]].
  exists l, r, s. split; [exact Hl|]. split; [exact Hr|].
  exact (proj1 (term_type_correct_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) Hls).
Qed.

Lemma fixed_good : FixedGood.
Proof.
  intros t YT DO pl a ch gens sks dp g u ty v Hsch Hts HdY HS' HTA' Hprep Ht Ha
    Hgens Hsks Hkeep Hch Hu Hkl Hv.
  (* the prep: Delta's output and the plan *)
  unfold pi_prep in Hprep. cbv zeta in Hprep.
  match type of Hprep with (match ?X with _ => _ end) = _ =>
    destruct X as [YT0|w]; [|discriminate Hprep] end.
  match type of Hprep with (match ?X with _ => _ end) = _ =>
    destruct X as [YA|w]; [|discriminate Hprep] end.
  match type of Hprep with (match ?X with _ => _ end) = _ =>
    destruct X as [DO0|w] eqn:HD; [|discriminate Hprep] end.
  apply pi_bind_ok in Hprep. destruct Hprep as [pl0 [Hplan E]].
  injection E as E1 E2 E3. subst YT0 DO0 pl0.
  destruct (DF.pres_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)
    as [HDO [Hrows Hrdata]].
  set (D := Spec.delta_inst.dlo_pres DO) in *.
  assert (HDsch : inst_sch D = inst_sch IP) by (rewrite HDO, Hsch; reflexivity).
  assert (HDrow : forall r en, In (r, en) (inst_gens D) -> In en (sch_ens (inst_sch IP))).
  { intros r en Hin. rewrite Hsch. exact (proj1 (Hrows r en Hin)). }
  assert (Hfst : forall r en, In (r, en) (inst_gens D) -> fst r = en).
  { intros r en Hin. exact (proj2 (Hrows r en Hin)). }
  assert (HDimg : forall r en, In (r, en) (inst_gens D) ->
    exists v x, assoc_lookup rdec r gens = Some v
      /\ talg_nf Fk1_eq_dec Gen_eq_dec IT v = Some x
      /\ In x (sat_en En1_eq_dec IT en)).
  { intros r en Hin.
    destruct (Proofs.pi_inst.choices_lookup Ha Hfst r en Hin) as [i [Hi Hie]].
    destruct (Proofs.pi_inst.gen_imgs_lookup Hgens r i Hi) as [w [Hw Hl]].
    destruct (sat_en_repr En1_eq_dec Fk1_eq_dec Gen_eq_dec (inst_sch IP) dI fuel
                (inst_collage IP) IT HS i en Hie) as [r' [Er' Hnf]].
    rewrite Hw in Er'. injection Er' as <-.
    exists w, i. split; [exact Hl|]. split; [exact Hnf|exact Hie]. }
  pose proof (gen_imgs_fst _ _ Hgens) as HGF.
  assert (HDfk : forall r src fk dst, In (r, src) (inst_gens D) ->
    In (fk, (src, dst)) (first_keys Fk1_eq_dec (sch_fks (inst_sch IP))) ->
    exists r', In (r', dst) (inst_gens D)).
  { intros r src fk dst Hr Hk. rewrite Hsch in Hk.
    destruct (Hrdata r src Hr) as [d [Hd Hsub]].
    destruct (DF.rd_fk_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ Hd (DF.in_fks_from En1_eq_dec Fk1_eq_dec _ fk src dst Hk))
      as [y [e1 [Hky Hey]]].
    destruct (keep_ok _ _ _ Hkeep _ (Hsub _ Hey)) as [l [r0 [s [_ [Hr0 _]]]]].
    cbn [ieq_rhs Spec.base_transform.tf_apply] in Hr0.
    unfold Spec.base_transform.tf_gen_img in Hr0.
    cbn [Spec.base_transform.tf_gens] in Hr0.
    match type of Hr0 with (match ?X with _ => _ end) = _ =>
      destruct X as [w|] eqn:Ey; [|discriminate Hr0] end.
    destruct (gens_key _ _ _ _ _ Ha HGF Ey) as [en' Hy'].
    pose proof (Hfst _ _ Hy') as Efy.
    rewrite (first_keys_key _ _ _ _ _ _ Hk) in Hky. injection Hky as _ Edst.
    exists y. rewrite Edst, Efy. exact Hy'. }
  assert (HDatt : forall r src att ty0, In (r, src) (inst_gens D) ->
    In (att, (src, ty0)) (first_keys Att1_eq_dec (sch_atts (inst_sch IP))) ->
    In ty0 sorts).
  { intros r src att ty0 Hr Hk. rewrite Hsch in Hk.
    destruct (Hrdata r src Hr) as [d [Hd Hsub]].
    destruct (DF.rd_att_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                _ _ _ _ _ Hd (DF.in_atts_from En1_eq_dec Att1_eq_dec _ att src ty0 Hk))
      as [e He].
    destruct (keep_ok _ _ _ Hkeep _ (Hsub _ He)) as [l [r0 [s [Hl [_ Hls]]]]].
    cbn [ieq_lhs Spec.base_transform.tf_apply] in Hl.
    match type of Hl with (match ?X with _ => _ end) = _ =>
      destruct X as [b|m]; [|discriminate Hl] end.
    injection Hl as <-.
    inversion Hls; subst.
    match goal with Hm : maps_to _ att (_, _) |- _ =>
      apply (assoc_lookup_correct_proof _ _ Att1_eq_dec) in Hm;
      rewrite <- key_assoc in Hm;
      cbn [Spec.base_transform_shape.tsh_decls td_atts Spec.base_transform.tf_dst] in Hm;
      rewrite Hsch, (first_keys_key _ _ _ _ _ _ Hk) in Hm;
      injection Hm as _ Ety; subst
    end.
    match goal with Hsd : _ |- _ => exact Hsd end. }
  assert (HDsym : forall f args ty0,
    In (f, (args, ty0)) (first_keys Sym_eq_dec
      (Spec.base_sig.sig_syms (Spec.base_typeside.ts_sig (sch_ts (inst_sch IP))))) ->
    In ty0 sorts).
  { intros f args ty0 Hk. destruct Hts as [[_ Hsig] _].
    apply first_keys_key in Hk. apply key_lookup_in in Hk.
    exact (proj1 (Hsig f args ty0 Hk)). }
  (* the search found u; the plan sends g to u's image *)
  pose proof (plan_lookup _ _ _ _ _ _ _ Hplan Hu Hkl) as Hsearch.
  pose proof (search_TI D gens HDsch HDrow HDimg HDfk HDatt HDsym _ _ _ _ _ _ _
                (fun acc s so (Hin : In (s, so) []) => False_ind _ Hin) Hsearch) as HTI.
  destruct (plan_fixed _ _ _ _ _ _ _ _ _ _ Hsks eq_refl Hu Hv) as [acc Hacc].
  destruct (HTI acc) as [v' [Hv' Hg]].
  rewrite Hv' in Hacc. injection Hacc as <-. exact Hg.
Qed.

End Listed.

(* The one gap left for pi_types: FixedGood (Part 4) for every instance
   of its parameters. Not proved here. *)
Definition pi_types_fixed_gap : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (A : talg V Ty Sym Sk Att1 Obj),
    FixedGood java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT A.

(* pi_types, from the gap. Everything else (free nulls, the inversion of
   pi_inst down to one null image, the null's type) is proved. *)
Theorem pi_types_of_fixed_gap : pi_types_fixed_gap -> pi_types.
Proof.
  intros HG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
    size M IP IT A o key vals att ty v Hsch Hts HdY HS HTA HP Hkey Hv Hty.
  destruct (types_main java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
              En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
              Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT A HS HTA
              (HG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys
                 obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
                 Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
                 Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT A)
              o key vals att ty v Hsch Hts HdY HP Hkey Hv Hty)
    as [w [Hw [Hs Hn]]].
  exists w. split; [exact Hw|]. split; [|exact Hn].
  unfold pi_types_sort. apply term_type_correct_proof. exact Hs.
Qed.

Print Assumptions pi_types_of_fixed_gap.

Theorem pi_types_listed_proof : pi_types_listed.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
    size M IP IT A o vs ty us u HS HTA HP Hv Hin Hu.
  exact (listed_main java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
           En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
           Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT A HS HTA
           o vs ty us u HP Hv Hin Hu).
Qed.

Print Assumptions pi_types_listed_proof.

(* Part 6: the gap, closed. fixed_good (Part 5c) proves FixedGood inside
   Section Listed; here it is taken out of the section. *)
Theorem pi_types_fixed_gap_proof : pi_types_fixed_gap.
Proof.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel
    size M IP IT A t YT DO pl a ch gens sks dp g u ty v Hsch Hts HdY HS HTA.
  exact (fixed_good java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
           Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT A HS HTA
           t YT DO pl a ch gens sks dp g u ty v Hsch Hts HdY HS HTA).
Qed.

Print Assumptions pi_types_fixed_gap_proof.

Theorem pi_types_proof : pi_types.
Proof. exact (pi_types_of_fixed_gap pi_types_fixed_gap_proof). Qed.

Print Assumptions pi_types_proof.
