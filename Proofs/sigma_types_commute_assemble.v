(* Piece sigma-types-commute: row_fact (sigma_types_commute_reduce) from
   correct tables on both sides and three remaining facts, and
   br_commute under the statement's hypotheses from those three facts. *)
From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_schema
  Spec.base_instance Spec.base_mapping Spec.base_collage Spec.base_decide
  Spec.base_saturate Spec.base_talg Spec.base_translate Spec.base_diverge_guard
  Spec.base_saturate_correct Spec.sigma_tables Spec.base_mapping_check
  Spec.sigma_types_iff Spec.sigma_types_commute
  Proofs.sigma_types_commute_rows Proofs.sigma_types_commute_presents
  Proofs.sigma_types_commute_reduce.
Set Warnings "-register-all".

Section Assemble.
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y}.
  Variable Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y}.
  Variable Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable M : mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
  Variable c : En1.
  Variable g : Gen.
  Variable TI : sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
  Variable o : sigma_tables_out V Ty Sym En2 Fk2 Att2 Gen Sk Obj.

  Local Abbreviation I := (repr_inst (Sk := Sk) (map_src M) g c).
  Local Abbreviation J := (sgt_out_pres o).
  Local Abbreviation TJ := (sgt_out_tables o).
  Local Abbreviation PVI := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I).
  Local Abbreviation ETI := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I).
  Local Abbreviation PVJ := (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J).
  Local Abbreviation ETJ := (pres_en_term V_eq_dec Ty_eq_dec Sym_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J).
  Local Abbreviation sortS := (Spec.sigma_types_commute.sortS V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Obj_eq_dec M c).
  Local Abbreviation rd1 v t := (subst1 V_eq_dec v (@t_gen V Ty Sym Fk1 Att1 Gen Sk Obj g)
                         (col_sch_lift (Gen := Gen) (Sk := Sk) t)).
  Local Abbreviation tr := (map_trans_term (Gen := Gen) (Sk := Sk)
    V_eq_dec Fk1_eq_dec Att1_eq_dec M).

  (* Remaining fact 1 (sorts): the argument p of a sorted attribute
     term a(p) on (v: c), with g for v, is a term of y(c) of an entity
     e with an image e2, the entity of a's image. *)
  Definition fact_sort : Prop :=
    forall v a p,
      (exists s0, sortS v (@t_att V Ty Sym Fk1 Att1 Empty_set Empty_set Obj a p) = Some s0) ->
      exists e e2, ETI e (rd1 v p) /\ map_en_img En1_eq_dec M e = Some e2 /\
        forall img, map_att_img Att1_eq_dec M a = Some img -> ai_en img = e2.

  (* Remaining fact 2 (translation): provably equal terms of entity e of
     y(c) translate (both) to provably equal terms of e's image in
     Sigma_M y(c). *)
  Definition fact_tr : Prop :=
    forall e e2 t r q,
      map_en_img En1_eq_dec M e = Some e2 ->
      ETI e t -> ETI e r -> PVI t r -> tr t = tr_ok q ->
      exists F0, tr r = tr_ok F0 /\ ETJ e2 q /\ ETJ e2 F0 /\ PVJ q F0.

  (* Remaining fact 3 (totality): an attribute image, at a term of its
     entity in Sigma_M y(c), reads in Sigma_M y(c)'s tables. *)
  Definition fact_tot : Prop :=
    forall a img F0,
      map_att_img Att1_eq_dec M a = Some img -> ETJ (ai_en img) F0 ->
      exists w, trans_x Fk2_eq_dec Gen_eq_dec TJ
        (subst1 V_eq_dec (ai_var img) F0
           (sch_term_lift (Gen := Gen) (Sk := Sk) (ai_term img))) = ta_ok w.

  Lemma row_fact_of :
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En1_eq_dec I TI ->
    sat_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec J TJ ->
    fact_sort -> fact_tr -> fact_tot ->
    row_fact V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.
  Proof.
    intros PI PJ Hsort Htr Htot v a p x Hso Hx q Hq.
    destruct (Hsort v a p Hso) as [e [e2 [Het [He2 Hdom]]]].
    destruct (row_of_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec I TI e (rd1 v p) PI Het)
      as [x' [r0 [Hnf [Hrep [Her Hpv]]]]].
    rewrite Hx in Hnf. injection Hnf as <-.
    destruct (Htr e e2 _ _ q He2 Het Her Hpv Hq) as [F0 [HF0 [Hq2 [HF2 Hpv2]]]].
    exists r0, F0. split; [exact Hrep|]. split; [exact HF0|]. split.
    - symmetry. exact (nf_eq_of_presents V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec J TJ e2 e2 q F0
        PJ Hq2 HF2 Hpv2).
    - intros img Ei. apply (Htot a img F0 Ei). rewrite (Hdom img Ei). exact HF2.
  Qed.
  (* br_commute under the statement's hypotheses, from the three
     remaining facts. *)
  Lemma br_commute_of_facts {Cls : Type} (java_tys : list (Ty * Cls))
        (obj_test : Cls -> Obj -> obj_verdict) (fk_var : V) (dv : diverge_opts)
        (dI : decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
        (dJ : decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
        (fuelI fuelJ : nat) (AI : talg V Ty Sym Sk Att1 Obj) :
    sigma_types_setting V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec java_tys obj_test fk_var dI dJ M ->
    runs_finished V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec dv dI dJ fuelI fuelJ M I TI AI o ->
    fact_sort -> fact_tr -> fact_tot ->
    br_commute V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o.
  Proof.
    intros Hset Hrun Hs Ht Hto.
    destruct Hset as [_ [_ [Hwf [_ [_ [HdI HdJ]]]]]].
    destruct Hrun as [Hsat [_ Hsg]].
    pose proof (presents_of_saturate V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI fuelI I TI HdI Hsat) as PI.
    pose proof (presents_of_sigma V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dv dJ fuelJ M I o HdJ Hsg) as PJ.
    exact (br_commute_of_row_fact V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec Fk2_eq_dec Gen_eq_dec Obj_eq_dec M c g TI o
      java_tys obj_test fk_var Hwf (row_fact_of PI PJ Hs Ht Hto)).
  Qed.
End Assemble.
