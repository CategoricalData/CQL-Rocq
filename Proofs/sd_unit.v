(* Proofs for piece sd-unit. Statements: Spec/sd_unit.v.
   For each proposition <thm> of the spec, a proof <thm>_proof.
   Helper lemmas come first: the key list of first_keys has each key
   once; a successful sd_unit_map reads back every entry at its key; a
   successful sd_unit run has the transform's source, target and the two
   image lists in it. No axioms. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_diverge_guard
  Spec.base_decide Spec.base_collage Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_talg Spec.base_transform Spec.base_term_type
  Spec.sigma_tables Spec.delta_inst Spec.sd_unit.

(* As in the spec file: the eight type arguments of the constructors of
   `term` are left for Coq to fill in (this file only). *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Association lists (base_term_type's assoc_lookup).                   *)
(* ------------------------------------------------------------------ *)

Lemma sdu_assoc_hit {K Z : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (z : Z) (l : list (K * Z)) :
  Spec.base_term_type.assoc_lookup dec k ((k, z) :: l) = Some z.
Proof.
  simpl. destruct (dec k k) as [_ | n].
  - reflexivity.
  - exfalso. apply n. reflexivity.
Qed.

Lemma sdu_assoc_miss {K Z : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k k' : K) (z : Z) (l : list (K * Z)) :
  k <> k' ->
  Spec.base_term_type.assoc_lookup dec k ((k', z) :: l)
    = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  intro Hne. simpl. destruct (dec k k') as [e | _].
  - exfalso. apply Hne. exact e.
  - reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* first_keys has each key once.                                        *)
(* ------------------------------------------------------------------ *)

Lemma sdu_nodup_map_filter {A B : Type} (f : A -> B) (q : A -> bool)
    (L : list A) :
  NoDup (map f L) -> NoDup (map f (filter q L)).
Proof.
  induction L as [|a L IH]; intro H; simpl.
  - constructor.
  - simpl in H. inversion H as [|x l Hna HL]; subst.
    destruct (q a) eqn:Eq.
    + simpl. constructor.
      * intro Hin. apply in_map_iff in Hin as [b [Hb Hbin]].
        apply filter_In in Hbin as [Hbin _].
        apply Hna. apply in_map_iff. exists b. split; assumption.
      * apply IH. exact HL.
    + apply IH. exact HL.
Qed.

Lemma sdu_neq_self_false {K : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) :
  (if dec k k then false else true) = true -> False.
Proof.
  destruct (dec k k) as [_ | n]; intro H.
  - simpl in H. discriminate H.
  - apply n. reflexivity.
Qed.

Lemma sdu_first_keys_nodup {K X : Type}
    (dec : forall x y : K, {x = y} + {x <> y}) (l : list (K * X)) :
  NoDup (map fst (Spec.base_saturate.first_keys dec l)).
Proof.
  induction l as [|[k v] l IH]; simpl.
  - constructor.
  - constructor.
    + intro Hin. apply in_map_iff in Hin as [[k' v'] [Hk Hin]].
      apply filter_In in Hin as [_ Hq].
      simpl in Hk. subst k'.
      simpl in Hq. exact (sdu_neq_self_false dec k Hq).
    + apply sdu_nodup_map_filter. exact IH.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading back a successful sd_unit_map.                               *)
(* ------------------------------------------------------------------ *)

Lemma sdu_sdmap_assoc {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj K X Z : Type}
    (dec : forall x y : K, {x = y} + {x <> y})
    (key : X -> K)
    (f : X -> (K * Z) + Spec.sd_unit.sd_unit_stop V Ty Sym En1 Fk1 Att1
                          En2 Fk2 Att2 Gen Sk Obj)
    (Hf : forall p b, f p = inl b -> fst b = key p)
    (L : list X) :
  forall gs : list (K * Z),
  NoDup (map key L) ->
  Spec.sd_unit.sd_unit_map f L = inl gs ->
  forall p, In p L ->
    exists z, f p = inl (key p, z) /\
              Spec.base_term_type.assoc_lookup dec (key p) gs = Some z.
Proof.
  induction L as [|a L IH]; intros gs Hnd Hmap p Hp.
  - destruct Hp.
  - simpl in Hnd. inversion Hnd as [|x l Hna HndL]; subst.
    simpl in Hmap.
    case_eq (f a); [intros b Ef | intros w Ef]; rewrite Ef in Hmap; simpl in Hmap.
    + case_eq (Spec.sd_unit.sd_unit_map f L);
        [intros bs Hbs | intros w' Hbs]; rewrite Hbs in Hmap; simpl in Hmap.
      * injection Hmap as <-.
        destruct b as [k z].
        pose proof (Hf a (k, z) Ef) as Hk. simpl in Hk.
        destruct Hp as [<- | Hp'].
        -- exists z. split.
           ++ rewrite Ef. rewrite Hk. reflexivity.
           ++ rewrite <- Hk. apply sdu_assoc_hit.
        -- destruct (IH bs HndL Hbs p Hp') as [z' [Hfp Hassoc]].
           exists z'. split.
           ++ exact Hfp.
           ++ assert (Hne : key p <> k).
              { intro Heq. apply Hna. rewrite <- Hk, <- Heq.
                apply in_map. exact Hp'. }
              rewrite (sdu_assoc_miss dec (key p) k z bs Hne). exact Hassoc.
      * discriminate Hmap.
    + discriminate Hmap.
Qed.

(* ------------------------------------------------------------------ *)
(* Each item keeps its key.                                             *)
(* ------------------------------------------------------------------ *)

Lemma sdu_gen_key {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (p : Gen * En1)
    (b : Gen * Spec.base_term.term V Ty Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj) :
  Spec.sd_unit.sd_unit_gen Fk2_eq_dec Gen_eq_dec J p = inl b ->
  fst b = fst p.
Proof.
  destruct p as [g e]. unfold Spec.sd_unit.sd_unit_gen. simpl.
  destruct (Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec J g) as [x|] eqn:Es;
    simpl.
  - intro H. injection H as <-. reflexivity.
  - intro H. discriminate H.
Qed.

Lemma sdu_sk_key {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (p : Sk * Ty)
    (b : Sk * Spec.base_term.term V Ty Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj) :
  @Spec.sd_unit.sd_unit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Att2_eq_dec Sk_eq_dec A p = inl b ->
  fst b = fst p.
Proof.
  destruct p as [s t]. unfold Spec.sd_unit.sd_unit_sk. simpl.
  destruct (Spec.base_talg.talg_sk_value Att2_eq_dec Sk_eq_dec A s) as [v|] eqn:Ev;
    simpl.
  - intro H. injection H as <-. reflexivity.
  - intro H. discriminate H.
Qed.

(* A labelled null's value in the type algebra is the null itself. *)
Lemma sdu_talg_sk_value_inl {V Ty Sym Att Sk Obj : Type}
    (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att Obj) (s : Sk)
    (v : Spec.base_talg.talg_term V Ty Sym Sk Att Obj) :
  Spec.base_talg.talg_sk_value Att_eq_dec Sk_eq_dec A s = Some v ->
  v = Spec.base_term.t_sk (inl s).
Proof.
  unfold Spec.base_talg.talg_sk_value.
  destruct (Spec.base_talg.talg_gen_mem _ _ _ _); intro H; simpl in H.
  - injection H as <-. reflexivity.
  - discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading the images of generators and labelled nulls.                 *)
(* ------------------------------------------------------------------ *)

(* One generator's item, read off: its row, and the image it gives. *)
Lemma sdu_gen_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (g : Gen) (e : En1)
    (b : Gen * Spec.base_term.term V Ty Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj) :
  Spec.sd_unit.sd_unit_gen Fk2_eq_dec Gen_eq_dec J (g, e) = inl b ->
  exists x, Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec J g = Some x /\
    b = (g, Spec.base_term.t_gen (e, x)).
Proof.
  intro H. unfold Spec.sd_unit.sd_unit_gen in H. cbn [fst snd] in H.
  revert H.
  destruct (Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec J g) as [x|] eqn:Es.
  - intro H. simpl in H.
    exists x. split; [reflexivity |].
    injection H as Hb. rewrite <- Hb. reflexivity.
  - intro H. simpl in H. discriminate H.

Qed.

(* One labelled null's item, read off: the image is the null itself. *)
Lemma sdu_sk_img {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (s : Sk) (ty : Ty)
    (z : Spec.base_term.term V Ty Sym Fk1 Att1
           (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj) :
  @Spec.sd_unit.sd_unit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
    Att2_eq_dec Sk_eq_dec A (s, ty) = inl (s, z) ->
  z = Spec.base_term.t_sk (inl s).
Proof.
  intro H. unfold Spec.sd_unit.sd_unit_sk in H. cbn [fst snd] in H.
  revert H.
  destruct (Spec.base_talg.talg_sk_value Att2_eq_dec Sk_eq_dec A s) as [v|] eqn:Ev.
  - intro H. simpl in H.
    inversion H; subst z.
    rewrite (sdu_talg_sk_value_inl Att2_eq_dec Sk_eq_dec A s v Ev).
    reflexivity.
  - intro H. simpl in H. discriminate H.

Qed.

Lemma sdu_gen_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
    (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
    (J : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
    (L : list (Gen * En1))
    (gs : list (Gen * Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj)) :
  NoDup (map fst L) ->
  Spec.sd_unit.sd_unit_map (Spec.sd_unit.sd_unit_gen Fk2_eq_dec Gen_eq_dec J) L
    = inl gs ->
  forall g e, In (g, e) L ->
    exists x, Spec.base_saturate.sat_gen Fk2_eq_dec Gen_eq_dec J g = Some x /\
      Spec.base_term_type.assoc_lookup Gen_eq_dec g gs
        = Some (Spec.base_term.t_gen
                  (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk1) (Att := Att1)
                  (Sk := Spec.base_talg.talg_gen Sk Att2) (Obj := Obj) (e, x)).
Proof.
  intros Hnd Hmap g e Hin.
  destruct (sdu_sdmap_assoc Gen_eq_dec (@fst Gen En1)
              (Spec.sd_unit.sd_unit_gen Fk2_eq_dec Gen_eq_dec J)
              (fun p b H => sdu_gen_key Fk2_eq_dec Gen_eq_dec J p b H)
              L gs Hnd Hmap (g, e) Hin) as [z [Hf Hassoc]].
  cbn [fst] in Hf, Hassoc.
  destruct (sdu_gen_img Fk2_eq_dec Gen_eq_dec J g e (g, z) Hf) as [x [Es Hb]].
  injection Hb as Hz.
  exists x. split; [exact Es |].
  rewrite Hz in Hassoc. exact Hassoc.
Qed.

Lemma sdu_sk_lookup {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
    (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
    (A : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
    (L : list (Sk * Ty))
    (ss : list (Sk * Spec.base_term.term V Ty Sym Fk1 Att1
                 (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2) Obj)) :
  NoDup (map fst L) ->
  Spec.sd_unit.sd_unit_map
    (@Spec.sd_unit.sd_unit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
       Att2_eq_dec Sk_eq_dec A) L
    = inl ss ->
  forall s ty, In (s, ty) L ->
    Spec.base_term_type.assoc_lookup Sk_eq_dec s ss
      = Some (Spec.base_term.t_sk
                (V := V) (Ty := Ty) (Sym := Sym) (Fk := Fk1) (Att := Att1)
                (Gen := Spec.delta_inst.delta_row En1) (Obj := Obj) (inl s)).
Proof.
  intros Hnd Hmap s ty Hin.
  destruct (sdu_sdmap_assoc Sk_eq_dec (@fst Sk Ty)
              (@Spec.sd_unit.sd_unit_sk V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
                 Att2_eq_dec Sk_eq_dec A)
              (fun p b H => sdu_sk_key Att2_eq_dec Sk_eq_dec A p b H)
              L ss Hnd Hmap (s, ty) Hin) as [z [Hf Hassoc]].
  cbn [fst] in Hf, Hassoc.
  rewrite (sdu_sk_img Att2_eq_dec Sk_eq_dec A s ty z Hf) in Hassoc.
  exact Hassoc.
Qed.

(* ------------------------------------------------------------------ *)
(* A successful run: its source, target and the two image lists.       *)
(* ------------------------------------------------------------------ *)

Lemma sdu_run_inv {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type}
    {V_eq_dec : forall x y : V, {x = y} + {x <> y}}
    {Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y}}
    {Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}}
    {En1_eq_dec : forall x y : En1, {x = y} + {x <> y}}
    {Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y}}
    {Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y}}
    {En2_eq_dec : forall x y : En2, {x = y} + {x <> y}}
    {Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y}}
    {Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}}
    {Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}}
    {Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y}}
    {Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}}
    {dv : Spec.base_diverge_guard.diverge_opts}
    {d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
           (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj)}
    {fuel : nat}
    {M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj}
    {I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj}
    {o : sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj} :
  sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
    dv d fuel M I = sdu_ok o ->
  Spec.base_transform.tf_src (sdu_out_trans o) = I /\
  Spec.base_transform.tf_dst (sdu_out_trans o)
    = Spec.delta_inst.dlo_pres (sdu_out_delta o) /\
  @Spec.sd_unit.sd_unit_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _ _
    (Spec.sd_unit.sd_unit_gen Fk2_eq_dec Gen_eq_dec
       (Spec.sigma_tables.sgt_out_tables (sdu_out_sigma o)))
    (Spec.base_saturate.first_keys Gen_eq_dec (Spec.base_instance.inst_gens I))
    = inl (Spec.base_transform.tf_gens (sdu_out_trans o)) /\
  @Spec.sd_unit.sd_unit_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _ _
    (Spec.sd_unit.sd_unit_sk Att2_eq_dec Sk_eq_dec
       (Spec.sigma_tables.sgt_out_talg (sdu_out_sigma o)))
    (Spec.base_saturate.first_keys Sk_eq_dec (Spec.base_instance.inst_sks I))
    = inl (Spec.base_transform.tf_sks (sdu_out_trans o)).
Proof.
  intro H.
  unfold sd_unit in H.
  revert H.
  destruct (Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
              Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
              Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I)
    as [so | w] eqn:Hs.
  - simpl.
    destruct (Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec M
                (Spec.sigma_tables.sgt_out_tables so)
                (Spec.sigma_tables.sgt_out_talg so))
      as [K | w'] eqn:Hd.
    + simpl.
      destruct (@Spec.sd_unit.sd_unit_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _ _
                  (Spec.sd_unit.sd_unit_gen Fk2_eq_dec Gen_eq_dec
                     (Spec.sigma_tables.sgt_out_tables so))
                  (Spec.base_saturate.first_keys Gen_eq_dec
                     (Spec.base_instance.inst_gens I)))
        as [gs | w2] eqn:Hg.
      * simpl.
        destruct (@Spec.sd_unit.sd_unit_map V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj _ _
                    (Spec.sd_unit.sd_unit_sk Att2_eq_dec Sk_eq_dec
                       (Spec.sigma_tables.sgt_out_talg so))
                    (Spec.base_saturate.first_keys Sk_eq_dec
                       (Spec.base_instance.inst_sks I)))
          as [ss | w3] eqn:Hss.
        -- simpl. intro H.
           injection H as Ho. subst o.
           split; [reflexivity |].
           split; [reflexivity |].
           split; [exact Hg | exact Hss].
        -- simpl. intro H. discriminate H.
      * simpl. intro H. discriminate H.
    + simpl. intro H. discriminate H.
  - simpl. intro H. discriminate H.
Qed.



(* ------------------------------------------------------------------ *)
(* The propositions.                                                    *)
(* ------------------------------------------------------------------ *)

Lemma sd_unit_gen_img_proof : sd_unit_gen_img.
Proof.
  unfold sd_unit_gen_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I o g e Hrun.
  destruct (sdu_run_inv Hrun) as [Hsrc [Hdst [Hgs _]]].
  split; [exact Hsrc |].
  split; [exact Hdst |].
  intro Hin.
  destruct (sdu_gen_lookup Fk2_eq_dec Gen_eq_dec
              (Spec.sigma_tables.sgt_out_tables (sdu_out_sigma o))
              (Spec.base_saturate.first_keys Gen_eq_dec
                 (Spec.base_instance.inst_gens I))
              (Spec.base_transform.tf_gens (sdu_out_trans o))
              (sdu_first_keys_nodup Gen_eq_dec (Spec.base_instance.inst_gens I))
              Hgs g e Hin)
    as [x [Es Hl]].
  exists x. split; [exact Es |].
  unfold Spec.base_transform.tf_gen_img. exact Hl.
Qed.

Lemma sd_unit_sk_img_proof : sd_unit_sk_img.
Proof.
  unfold sd_unit_sk_img.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
    Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dv d fuel M I o s ty Hrun Hin.
  destruct (sdu_run_inv Hrun) as [_ [_ [_ Hss]]].
  unfold Spec.base_transform.tf_sk_img.
  exact (sdu_sk_lookup Att2_eq_dec Sk_eq_dec
           (Spec.sigma_tables.sgt_out_talg (sdu_out_sigma o))
           (Spec.base_saturate.first_keys Sk_eq_dec (Spec.base_instance.inst_sks I))
           (Spec.base_transform.tf_sks (sdu_out_trans o))
           (sdu_first_keys_nodup Sk_eq_dec (Spec.base_instance.inst_sks I))
           Hss s ty Hin).
Qed.
