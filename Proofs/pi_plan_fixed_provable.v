(* Proofs for piece pi-plan-fixed-provable. Statements:
   Spec/pi_plan_fixed_provable.v.

   Proved here:
     pi_plan_fixed_image_proof: pi_plan_fixed_image      (c)

     pi_kept_preserves_eqI_proof: pi_kept_preserves_eqI   (b)
   Both Print Assumptions: closed under the global context.

   Route for (b) (Section PK): the kept row h = pe_tf alpha goes from
   D = dlo_pres (pp_delta P) to IP. pk_valid shows h is pu_tf_valid
   into col_theory (pi_dec_collage IP jsI) for any jsI holding
   po_declared o and ppf_d_values D (gens: pk_R3, sks: pk_R4, eqs:
   pi_c5_generic + sorts of the side images via pk_img route inside
   pk_valid + declare_conservative_inhabited). pk_main then moves the
   provable eq through prov_eq_cong_declared and the sorts through
   pk_sortt, and shrinks the declared lists back to (po ++ ppf) and
   [u] / [u'] (pk_monoI, pk_shrink). sch_wf and inst_wf are unused.

   Helper lemmas (all below, all Qed, no axioms):
     al_app_some, al_app_none   first-match lookup in an appended list
     tfa_ext                    tf_apply only reads images: if every
                                image of T1 is an image of T2, then
                                tf_apply T1 u = inl v gives
                                tf_apply T2 u = inl v
     part_inv3                  inversion of a finished pi_inst run at
                                a part: its prep, Delta, plan, rows
     plan_img                   pi_apply_plan's output: an extension of
                                its accumulator, and the first plan
                                entry (g, Some u) of a null g not yet in
                                the accumulator gives g the image of u
                                under the final transform
     Section GenSort: g_ks_objs, g_so_objs, g_objsort, g_inhab,
       g_decl_sort, g_objs_eobjs   sorts and object values in a
                                declared collage theory
     Section PK: pk_R2 pk_L0 pk_C123 pk_TH0 pk_monoI pk_monoD
       pk_VD_VI pk_shrink pk_R3 pk_R4 pk_side_in pk_VD_ppf
       pk_R5_side pk_sws pk_R5 pk_objs pk_sortt pk_valid pk_main *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_plan_fixed_provable.
From CqlCoq Require Spec.base_term Spec.base_term_type Spec.base_saturate
  Spec.base_transform Spec.base_instance Spec.delta_inst Spec.pi_inst
  Proofs.pi_inst Proofs.base_transform_id_comp.
From CqlCoq Require Spec.base_collage Spec.base_sig Spec.base_decide Spec.base_decide_free
  Spec.base_decide_sound Spec.base_saturate_correct Spec.base_transform_check
  Spec.base_mapping Spec.pi_universal Spec.declare_monotone
  Spec.declare_conservative_inhabited Spec.prov_eq_transform_cong Spec.prov_eq_cong_declared
  Spec.check_sort_to_sort_of Spec.sort_with_check_agree.
From CqlCoq Require Proofs.prov_eq_transform_cong Proofs.prov_eq_cong_declared
  Proofs.declare_monotone Proofs.declare_conservative_inhabited Proofs.check_sort_to_sort_of
  Proofs.pi_rows_tf_valid Proofs.pi_rows_tf_valid_c5 Proofs.pi_img_sorted
  Proofs.pi_inst_complete Proofs.delta_null_types Proofs.base_transform_check
  Proofs.base_saturate_correct Proofs.base_term_type Proofs.base_saturate
  Proofs.pi_values_complete_lemmas Proofs.sort_with_check_agree Proofs.pi_inst_complete.
Set Warnings "-register-all".
Arguments Spec.pi_inst.pi_bind {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} r f.
Arguments Spec.pi_inst.pi_map {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls A B} f l.

(* ------------------------------------------------------------------ *)
(* Lookups in appended lists.                                          *)
(* ------------------------------------------------------------------ *)

Lemma al_app_some {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l r : list (K * X)) (v : X) :
  Spec.base_term_type.assoc_lookup d k l = Some v ->
  Spec.base_term_type.assoc_lookup d k (l ++ r) = Some v.
Proof.
  induction l as [|[k' x] l IH]; cbn; [intro H; discriminate H|].
  destruct (d k k'); [exact (fun H => H) | exact IH].
Qed.

Lemma al_app_none {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (k : K) (l r : list (K * X)) :
  Spec.base_term_type.assoc_lookup d k l = None ->
  Spec.base_term_type.assoc_lookup d k (l ++ r)
  = Spec.base_term_type.assoc_lookup d k r.
Proof.
  induction l as [|[k' x] l IH]; cbn; [reflexivity|].
  destruct (d k k'); [intro H; discriminate H | exact IH].
Qed.

(* ------------------------------------------------------------------ *)
(* tf_apply reads only the images.                                     *)
(* ------------------------------------------------------------------ *)

Lemma tfa_ext {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type}
    (G1d : forall x y : Gen1, {x = y} + {x <> y})
    (S1d : forall x y : Sk1, {x = y} + {x <> y})
    (T1 T2 : Spec.base_transform.transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) :
  (forall g y, Spec.base_transform.tf_gen_img G1d T1 g = Some y ->
               Spec.base_transform.tf_gen_img G1d T2 g = Some y) ->
  (forall s y, Spec.base_transform.tf_sk_img S1d T1 s = Some y ->
               Spec.base_transform.tf_sk_img S1d T2 s = Some y) ->
  forall u y, Spec.base_transform.tf_apply G1d S1d T1 u = inl y ->
              Spec.base_transform.tf_apply G1d S1d T2 u = inl y.
Proof.
  intros Hg Hs u.
  refine (Proofs.base_transform_id_comp.term_ind2
            (fun u => forall y, Spec.base_transform.tf_apply G1d S1d T1 u = inl y ->
                                Spec.base_transform.tf_apply G1d S1d T2 u = inl y)
            _ _ _ _ _ _ _ u).
  - intros x y H. cbn in H |- *. exact H.
  - intros f args IH y H.
    apply Proofs.base_transform_id_comp.tfa_sym_inv in H.
    destruct H as (ys & Hl & ->).
    apply Proofs.base_transform_id_comp.tfa_sym_cong.
    revert ys Hl. induction args as [|x xs IHl]; intros ys Hl.
    + apply Proofs.base_transform_id_comp.tfa_list_nil_inv in Hl. subst ys.
      reflexivity.
    + apply Proofs.base_transform_id_comp.tfa_list_cons_inv in Hl.
      destruct Hl as (y0 & ys' & -> & Hx & Hxs).
      apply Proofs.base_transform_id_comp.tfa_list_cons_cong.
      * exact (IH x (or_introl eq_refl) y0 Hx).
      * apply IHl; [intros a Ha; exact (IH a (or_intror Ha)) | exact Hxs].
  - intros a arg IH y H.
    apply Proofs.base_transform_id_comp.tfa_att_inv in H.
    destruct H as (b & Hb & ->).
    apply Proofs.base_transform_id_comp.tfa_att_cong. exact (IH b Hb).
  - intros k arg IH y H.
    apply Proofs.base_transform_id_comp.tfa_fk_inv in H.
    destruct H as (b & Hb & ->).
    apply Proofs.base_transform_id_comp.tfa_fk_cong. exact (IH b Hb).
  - intros g y H.
    apply Proofs.base_transform_id_comp.tfa_gen_inv in H.
    apply Proofs.base_transform_id_comp.tfa_gen_of. exact (Hg g y H).
  - intros s y H.
    apply Proofs.base_transform_id_comp.tfa_sk_inv in H.
    apply Proofs.base_transform_id_comp.tfa_sk_of. exact (Hs s y H).
  - intros o ty y H. cbn in H |- *. exact H.
Qed.

(* ------------------------------------------------------------------ *)
(* Inverting a finished run, and the plan.                             *)
(* ------------------------------------------------------------------ *)

Section PPF.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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

Local Abbreviation PELEMS := (Spec.pi_inst.pi_elems V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
  Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
  Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec).
Local Abbreviation PAP := (Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2
  Att2 Gen Sk Obj Cls En1_eq_dec Att2_eq_dec).
Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).

Lemma part_inv3 dI dY fuel size M IP o :
  Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = Spec.pi_inst.pi_ok o ->
  exists IT,
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT /\
    forall P, In P (Spec.pi_inst.po_parts o) ->
      exists t YT DO pl cs,
        Spec.pi_inst.pi_prep V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls
          V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
          Fk2_eq_dec Att2_eq_dec Obj_eq_dec dY fuel size M t
          = Spec.pi_inst.pi_ok (YT, (DO, pl))
      /\ Spec.pi_inst.pp_delta P = DO /\ Spec.pi_inst.pp_en P = t
      /\ Spec.pi_inst.pp_plan P = pl
      /\ PELEMS t (dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)))
           (Spec.delta_inst.dlo_pres DO) IP IT pl cs
         = Spec.pi_inst.pi_ok (Spec.pi_inst.pp_elems P).
Proof.
  unfold Spec.pi_inst.pi_inst.
  destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP)
    as [IT|w] eqn:HS.
  - cbn zeta. intro H. exists IT. split; [reflexivity|].
    unfold Spec.pi_inst.pi_of_tables in H.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H) as (pres & Hpres & H1). cbv beta in H1.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H1) as (js & _ & H2). cbv beta zeta in H2.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H2) as (ovs & _ & H3). cbv beta zeta in H3.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H3) as (parts & Hparts & H4). cbv beta zeta in H4.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H4) as (fks & _ & H5). cbv beta zeta in H5.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H5) as (atts & _ & H6). cbv beta zeta in H6.
    injection H6 as Ho. subst o. cbn [Spec.pi_inst.po_parts Spec.pi_inst.po_declared].
    intros P HP.
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hparts P HP) as (tp & Htp & Hpo).
    destruct (Proofs.pi_inst.pi_map_in _ _ _ Hpres tp Htp) as (t0 & _ & Hprep).
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hprep) as (pr & Hpr & Hpr2). cbv beta in Hpr2.
    injection Hpr2 as <-.
    destruct pr as [YT [DO pl]].
    unfold Spec.pi_inst.pi_part_of in Hpo. cbv beta zeta in Hpo. cbn [fst snd] in Hpo.
    destruct (Proofs.pi_inst.pib_inv _ _ _ Hpo) as (ncs & Hncs & H7). cbv beta in H7.
    destruct (Proofs.pi_inst.pib_inv _ _ _ H7) as (es & Hes & H8). cbv beta in H8.
    injection H8 as <-.
    cbn [Spec.pi_inst.pp_delta Spec.pi_inst.pp_en Spec.pi_inst.pp_elems Spec.pi_inst.pp_plan].
    eexists t0, YT, DO, pl, _.
    split; [exact Hpr|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. exact Hes.
  - cbn. intro H. discriminate H.
Qed.

Lemma plan_img t D IP gens ch pl :
  forall acc sks, PAP t D IP gens ch pl acc = Spec.pi_inst.pi_ok sks ->
    (exists rest, sks = acc ++ rest) /\
    forall g u,
      Spec.base_saturate.key_lookup YD g pl = Some (Some u) ->
      Spec.base_term_type.assoc_lookup YD g acc = None ->
      exists v, Spec.base_term_type.assoc_lookup YD g sks = Some v /\
        Spec.base_transform.tf_apply RD YD
          (Spec.base_transform.Build_transform D IP gens sks) u = inl v.
Proof.
  induction pl as [|[g0 [u0|]] pl IH]; intros acc sks H.
  - cbn in H. injection H as <-. split.
    + exists []. rewrite app_nil_r. reflexivity.
    + intros g u Hk. cbn in Hk. discriminate Hk.
  - cbn [Spec.pi_inst.pi_apply_plan] in H.
    destruct (Spec.base_transform.tf_apply RD YD
                (Spec.base_transform.Build_transform D IP gens acc) u0)
      as [v0|m] eqn:E; [|discriminate H].
    destruct (IH _ _ H) as ((rest & Hr) & Hk).
    split.
    + exists ((g0, v0) :: rest). rewrite Hr, <- app_assoc. reflexivity.
    + intros g u Hkl Hal. cbn in Hkl.
      destruct (YD g g0) as [->|n].
      * injection Hkl as <-. exists v0. split.
        -- rewrite Hr, <- app_assoc, (al_app_none YD g0 acc _ Hal). cbn.
           destruct (YD g0 g0) as [_|n]; [reflexivity | exfalso; exact (n eq_refl)].
        -- refine (tfa_ext RD YD _ _ _ _ u0 v0 E).
           ++ intros g1 y Hy. exact Hy.
           ++ intros s y Hy. unfold Spec.base_transform.tf_sk_img in Hy |- *.
              cbn [Spec.base_transform.tf_sks] in Hy |- *.
              rewrite Hr, <- app_assoc. exact (al_app_some YD s acc _ y Hy).
      * apply Hk; [exact Hkl|].
        rewrite (al_app_none YD g acc _ Hal). cbn.
        destruct (YD g g0) as [e|_]; [exfalso; exact (n e) | reflexivity].
  - cbn [Spec.pi_inst.pi_apply_plan] in H.
    destruct (Spec.base_saturate.key_lookup YD g0 ch) as [iv|] eqn:E; [|discriminate H].
    destruct (IH _ _ H) as ((rest & Hr) & Hk).
    split.
    + exists ((g0, snd iv) :: rest). rewrite Hr, <- app_assoc. reflexivity.
    + intros g u Hkl Hal. cbn in Hkl.
      destruct (YD g g0) as [->|n].
      * discriminate Hkl.
      * apply Hk; [exact Hkl|].
        rewrite (al_app_none YD g acc _ Hal). cbn.
        destruct (YD g g0) as [e|_]; [exfalso; exact (n e) | reflexivity].
Qed.

End PPF.

(* ------------------------------------------------------------------ *)
(* (c) The image of a fixed null.                                      *)
(* ------------------------------------------------------------------ *)

Theorem pi_plan_fixed_image_proof : pi_plan_fixed_image.
Proof.
  unfold pi_plan_fixed_image.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    alpha g u H HP Ha Hkl.
  apply part_inv3 in H. destruct H as (IT & _ & Hp).
  destruct (Hp P HP) as (t & YT & DO & pl & cs & _ & HPd & _ & HPl & HE).
  destruct (Proofs.pi_inst.elems_inv HE alpha Ha) as (a & ch & T & _ & HC & _ & ->).
  unfold Spec.pi_inst.pi_candidate in HC.
  destruct (Proofs.pi_inst.pib_inv _ _ _ HC) as (gens & _ & HC1). cbv beta in HC1.
  destruct (Proofs.pi_inst.pib_inv _ _ _ HC1) as (sks & Hsks & HC2). cbv beta in HC2.
  injection HC2 as <-.
  cbn [Spec.pi_inst.pe_tf].
  rewrite HPl in Hkl.
  apply plan_img in Hsks. destruct Hsks as [_ Hk].
  destruct (Hk g u Hkl eq_refl) as (v & Hv & Hap).
  exists v. split; [exact Hv | exact Hap].
Qed.

(* ------------------------------------------------------------------ *)
(* (b) Helpers: sorts in collage theories.                             *)
(* ------------------------------------------------------------------ *)

#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments Spec.base_term.h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments Spec.base_term.h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments Spec.base_term.h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments Spec.base_term.h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

Section GenSort.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Notation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Notation col := (Spec.base_collage.collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Notation entry :=
    (Spec.base_term.head Ty Sym Fk Att Gen Sk Obj * (list (Ty + En) * (Ty + En)))%type.
  Local Notation lk := (Spec.base_decide_cong.sym_lookup Ty En Sym Fk Att Gen Sk Obj
     Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation ks := (Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation so := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
     Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec).
  Local Notation sargs := (Proofs.sort_with_check_agree.swc_args_ok V_eq_dec Ty_eq_dec
     En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec).
  Local Notation eobjs := Proofs.sort_with_check_agree.swc_eq_objs.
  Local Notation objs := Spec.base_collage.term_objs.

  (* kb_sort keeps a sort when the tables agree on every non-value head
     and on the values the term holds. *)
  Lemma g_ks_objs (s1 s2 : list entry) c :
    (forall f, lk (Spec.base_term.h_sym f) s1 = lk (Spec.base_term.h_sym f) s2) ->
    (forall k, lk (Spec.base_term.h_fk k) s1 = lk (Spec.base_term.h_fk k) s2) ->
    (forall a, lk (Spec.base_term.h_att a) s1 = lk (Spec.base_term.h_att a) s2) ->
    (forall g, lk (Spec.base_term.h_gen g) s1 = lk (Spec.base_term.h_gen g) s2) ->
    (forall k, lk (Spec.base_term.h_sk k) s1 = lk (Spec.base_term.h_sk k) s2) ->
    forall t : tm,
    (forall o ty e, In (o, ty) (objs t) ->
       lk (Spec.base_term.h_obj o ty) s1 = Some e ->
       lk (Spec.base_term.h_obj o ty) s2 = Some e) ->
    forall s, ks s1 c t = Some s -> ks s2 c t = Some s.
  Proof.
    intros Hsym Hfk Hatt Hgen Hsk t.
    refine (Proofs.base_term.term_induction_proof V Ty Sym Fk Att Gen Sk Obj
      (fun t => (forall o ty e, In (o, ty) (objs t) ->
         lk (Spec.base_term.h_obj o ty) s1 = Some e ->
         lk (Spec.base_term.h_obj o ty) s2 = Some e) ->
         forall s, ks s1 c t = Some s -> ks s2 c t = Some s) _ _ _ _ _ _ _ t);
      clear t.
    - intros x _ s E. exact E.
    - intros f args IH Ho s E.
      rewrite Proofs.sort_with_check_agree.swc_ks_sym in E |- *.
      rewrite <- (Hsym f).
      destruct (lk (Spec.base_term.h_sym f) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      destruct (sargs s1 c args ss) eqn:EA; [|discriminate E].
      replace (sargs s2 c args ss) with true; [exact E|].
      symmetry. clear - IH EA Ho. revert ss EA.
      induction IH as [|a args Ha _ IH']; intros [|s0 ss] EA; simpl in EA |- *;
        try discriminate EA; [reflexivity|].
      destruct (ks s1 c a) as [s'|] eqn:Ea; [|discriminate EA].
      rewrite (Ha (fun o ty e Hin => Ho o ty e (in_or_app _ _ _ (or_introl Hin))) _ eq_refl).
      apply Bool.andb_true_iff in EA. destruct EA as [Es EA].
      rewrite Es, (IH' (fun o ty e Hin => Ho o ty e (in_or_app _ _ _ (or_intror Hin))) ss EA).
      reflexivity.
    - intros a arg IH Ho s E. simpl in E |- *.
      rewrite <- (Hatt a).
      destruct (lk (Spec.base_term.h_att a) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      destruct ss as [|s0 [|]]; try discriminate E.
      destruct (ks s1 c arg) as [s'|] eqn:Ea; [|discriminate E].
      rewrite (IH Ho _ eq_refl). exact E.
    - intros k arg IH Ho s E. simpl in E |- *.
      rewrite <- (Hfk k).
      destruct (lk (Spec.base_term.h_fk k) s1) as [[ss r]|] eqn:E1; [|discriminate E].
      destruct ss as [|s0 [|]]; try discriminate E.
      destruct (ks s1 c arg) as [s'|] eqn:Ea; [|discriminate E].
      rewrite (IH Ho _ eq_refl). exact E.
    - intros g _ s E. simpl in E |- *. rewrite <- (Hgen g). exact E.
    - intros k _ s E. simpl in E |- *. rewrite <- (Hsk k). exact E.
    - intros o ty Ho s E. simpl in E |- *.
      destruct (lk (Spec.base_term.h_obj o ty) s1) as [e|] eqn:E1; [|discriminate E].
      rewrite (Ho o ty e (or_introl eq_refl) E1). exact E.
  Qed.

  (* The same for two collages that differ only in their equations. *)
  Lemma g_so_objs (C1 C2 : col) c (t : tm) s :
    Spec.base_collage.col_sig C1 = Spec.base_collage.col_sig C2 ->
    Spec.base_collage.col_fks C1 = Spec.base_collage.col_fks C2 ->
    Spec.base_collage.col_atts C1 = Spec.base_collage.col_atts C2 ->
    Spec.base_collage.col_gens C1 = Spec.base_collage.col_gens C2 ->
    Spec.base_collage.col_sks C1 = Spec.base_collage.col_sks C2 ->
    (forall o ty, In (o, ty) (objs t) ->
       In (o, ty) (eobjs (Spec.base_collage.col_eqs C1)) ->
       In (o, ty) (eobjs (Spec.base_collage.col_eqs C2))) ->
    so (Spec.base_saturate_correct.col_theory C1) c t = Some s ->
    so (Spec.base_saturate_correct.col_theory C2) c t = Some s.
  Proof.
    intros Hs Hf Ha Hg Hk Ho E.
    change (ks (Spec.base_collage.kb_syms_of C1) c t = Some s) in E.
    change (ks (Spec.base_collage.kb_syms_of C2) c t = Some s).
    refine (g_ks_objs _ _ c _ _ _ _ _ t _ s E).
    - intro f. rewrite !Proofs.sort_with_check_agree.swc_lk_sym, Hs. reflexivity.
    - intro f. rewrite !Proofs.sort_with_check_agree.swc_lk_fk, Hf. reflexivity.
    - intro f. rewrite !Proofs.sort_with_check_agree.swc_lk_att, Ha. reflexivity.
    - intro f. rewrite !Proofs.sort_with_check_agree.swc_lk_gen, Hg. reflexivity.
    - intro f. rewrite !Proofs.sort_with_check_agree.swc_lk_sk, Hk. reflexivity.
    - intros o ty e Hin E1.
      destruct (Proofs.sort_with_check_agree.swc_lk_obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                  Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec C1 o ty e E1) as [-> Hin1].
      exact (Proofs.pi_values_complete_lemmas.pvc_lk_obj_found Ty_eq_dec Sym_eq_dec
               Fk_eq_dec Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec C2 o ty (Ho o ty Hin Hin1)).
  Qed.

  (* A value with a symbol has its type as sort. *)
  Lemma g_objsort (C : col) o ty e :
    lk (Spec.base_term.h_obj o ty) (Spec.base_collage.kb_syms_of C) = Some e ->
    so (Spec.base_saturate_correct.col_theory C) [] (Spec.base_term.t_obj o ty)
    = Some (inl ty).
  Proof.
    intro E.
    destruct (Proofs.sort_with_check_agree.swc_lk_obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec C o ty e E) as [-> _].
    change (ks (Spec.base_collage.kb_syms_of C) [] (Spec.base_term.t_obj o ty)
            = Some (inl ty)).
    cbn [Spec.base_decide_cong.kb_sort]. rewrite E. reflexivity.
  Qed.

  (* The type of a value in a sorted term has a closed term. *)
  Lemma g_inhab (C : col) c (t : tm) s o ty :
    so (Spec.base_saturate_correct.col_theory C) c t = Some s ->
    In (o, ty) (objs t) ->
    exists w, so (Spec.base_saturate_correct.col_theory C) [] w = Some (inl ty).
  Proof.
    intros E Hin.
    destruct (@Proofs.prov_eq_transform_cong.ks_objs_in V Ty En Sym Fk Att Obj V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec Gen Sk
                Gen_eq_dec Sk_eq_dec (Spec.base_collage.kb_syms_of C) t c s E o ty Hin)
      as [e El].
    exists (Spec.base_term.t_obj o ty). exact (g_objsort C o ty e El).
  Qed.

  (* A declared value has its type as sort. *)
  Lemma g_decl_sort (IP : Spec.base_instance.inst_pres V Ty En Sym Fk Att Gen Sk Obj) js o ty :
    In (o, ty) js ->
    so (Spec.base_saturate_correct.col_theory (Spec.pi_inst.pi_dec_collage IP js)) []
      (Spec.base_term.t_obj o ty) = Some (inl ty).
  Proof.
    intro Hin.
    apply (g_objsort _ o ty ([], inl ty)).
    apply Proofs.pi_values_complete_lemmas.pvc_lk_obj_found.
    exact (Proofs.pi_values_complete_lemmas.pvc_pdc_objs _ _ _ Hin).
  Qed.
  (* A value of a sorted term is a value of the collage's equations. *)
  Lemma g_objs_eobjs (C : col) c (t : tm) s o ty :
    so (Spec.base_saturate_correct.col_theory C) c t = Some s ->
    In (o, ty) (objs t) ->
    In (o, ty) (eobjs (Spec.base_collage.col_eqs C)).
  Proof.
    intros E Hin.
    destruct (@Proofs.prov_eq_transform_cong.ks_objs_in V Ty En Sym Fk Att Obj V_eq_dec
                Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec En_eq_dec Gen Sk
                Gen_eq_dec Sk_eq_dec (Spec.base_collage.kb_syms_of C) t c s E o ty Hin)
      as [e El].
    exact (proj2 (Proofs.sort_with_check_agree.swc_lk_obj Ty_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec C o ty e El)).
  Qed.
End GenSort.

(* ------------------------------------------------------------------ *)
(* (b) One part and one row of a finished run.                         *)
(* ------------------------------------------------------------------ *)

Section PK.
Variables V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
Variable cls_enum : Cls -> option (list Obj).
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
Variable dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Variable dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj).
Variables fuel size : nat.
Variable M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj.
Variable IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj.
Variable o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
Variable P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj.
Variable alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj.

Variable Hdr : Spec.pi_universal.pu_decider_right java_tys obj_test V_eq_dec Ty_eq_dec
  Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec dI.
Variable Hsrc : Spec.base_instance.inst_sch IP = Spec.base_mapping.map_src M.
Variable Hpi : Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
  Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
  Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP = Spec.pi_inst.pi_ok o.
Variable HP : In P (Spec.pi_inst.po_parts o).
Variable Ha : In alpha (Spec.pi_inst.pp_elems P).

Local Abbreviation RD := (Spec.pi_inst.pi_row_eq_dec En1_eq_dec).
Local Abbreviation YD := (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec).
Local Abbreviation D := (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P)).
Local Abbreviation h := (Spec.pi_inst.pe_tf alpha).
Local Abbreviation po := (Spec.pi_inst.po_declared o).
Local Abbreviation ppf := (ppf_d_values java_tys obj_test Ty_eq_dec D).
Local Abbreviation pdc := Spec.pi_inst.pi_dec_collage.
Local Abbreviation colth := Spec.base_saturate_correct.col_theory.
Local Abbreviation icol := Spec.base_collage.inst_collage.
Local Abbreviation eobjs := Proofs.sort_with_check_agree.swc_eq_objs.
Local Abbreviation thI js ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec IP js ts).
Local Abbreviation thD js ts := (Spec.pi_universal.pu_th_with java_tys obj_test Ty_eq_dec D js ts).
Local Abbreviation soI := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec).
Local Abbreviation soD := (Spec.base_decide_sound.sort_of V_eq_dec Ty_eq_dec Sym_eq_dec
  Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec).
Local Abbreviation sortsI := (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (icol IP))).
Local Abbreviation sortsD := (Spec.base_sig.sig_sorts (Spec.base_collage.col_sig (icol D))).
Local Abbreviation VI ts := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sortsI ts).
Local Abbreviation VD ts := (Spec.pi_universal.pu_term_values java_tys obj_test Ty_eq_dec sortsD ts).

Lemma pk_R2 : Spec.base_instance.inst_sch D = Spec.base_instance.inst_sch IP.
Proof.
  destruct (Proofs.pi_inst_complete.part_inv2 V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
    Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec cls_enum En2_eq_dec
    Fk2_eq_dec dI dY fuel size M IP o Hpi) as (IT & _ & HPs).
  destruct (HPs P HP) as (t & YT & DO & pl & vs & ncs & Hprep & HD & _).
  destruct (Proofs.pi_inst_complete.prep_full V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
    Obj Cls V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec
    Obj_eq_dec En2_eq_dec Fk2_eq_dec dY fuel size M t YT DO pl Hprep)
    as (YA & _ & _ & E3 & _).
  rewrite HD, Hsrc.
  exact (proj1 (Proofs.delta_null_types.dnt_delta_out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E3)).
Qed.

Lemma pk_L0 : sortsD = sortsI.
Proof. unfold Spec.base_collage.inst_collage. simpl. rewrite pk_R2. reflexivity. Qed.

Lemma pk_C123 :
  Spec.base_transform.tf_src h = D /\ Spec.base_transform.tf_dst h = IP /\
  Spec.base_transform_check.tf_eqs_check java_tys obj_test
    V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec RD YD
    Gen_eq_dec Sk_eq_dec false (dI fuel (pdc IP po)) h
  = Spec.base_transform_check.tfc_ok.
Proof.
  exact (Proofs.pi_inst.pi_rows_pass_check_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen
    Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o P alpha Hpi HP Ha).
Qed.

Lemma pk_TH0 js : thI js [] = colth (pdc IP js).
Proof.
  unfold Spec.pi_universal.pu_th_with, Spec.pi_universal.pu_term_values.
  cbn [flat_map filter]. rewrite app_nil_r. reflexivity.
Qed.

Lemma pk_monoI js1 js2 ts1 ts2 u s :
  incl (js1 ++ VI ts1) (js2 ++ VI ts2) ->
  soI (thI js1 ts1) [] u = Some s -> soI (thI js2 ts2) [] u = Some s.
Proof.
  exact (Proofs.declare_monotone.declare_monotone_th_with_sort_proof V Ty En1 Sym Fk1 Att1
    Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP js1 js2 ts1 ts2 [] u s).
Qed.

Lemma pk_monoD js1 js2 ts1 ts2 u s :
  incl (js1 ++ VD ts1) (js2 ++ VD ts2) ->
  soD (thD js1 ts1) [] u = Some s -> soD (thD js2 ts2) [] u = Some s.
Proof.
  exact (Proofs.declare_monotone.declare_monotone_th_with_sort_proof V Ty En1 Sym Fk1 Att1
    _ _ Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    RD YD Obj_eq_dec En1_eq_dec D js1 js2 ts1 ts2 [] u s).
Qed.

(* Accepted values of D-terms are accepted values of their images. *)
Lemma pk_VD_VI x x' y y' :
  Spec.base_transform.tf_apply RD YD h x = inl y ->
  Spec.base_transform.tf_apply RD YD h x' = inl y' ->
  incl (VD [x; x']) (VI [y; y']).
Proof.
  intros Hx Hx' [o' ty] Hp.
  unfold Spec.pi_universal.pu_term_values in Hp |- *.
  apply filter_In in Hp. destruct Hp as [Hp Hacc].
  apply filter_In. split; [|rewrite <- pk_L0; exact Hacc].
  cbn [flat_map] in Hp |- *. rewrite !app_nil_r in Hp |- *.
  apply in_app_iff in Hp. apply in_app_iff. destruct Hp as [Hp|Hp]; [left|right].
  - exact (Proofs.prov_eq_transform_cong.tf_objs _ _ _ Hx _ _ Hp).
  - exact (Proofs.prov_eq_transform_cong.tf_objs _ _ _ Hx' _ _ Hp).
Qed.

(* A sort with the values of several terms declared is a sort with only
   the term's own values declared. *)
Lemma pk_shrink js ts u s :
  soI (thI js ts) [] u = Some s -> soI (thI js [u]) [] u = Some s.
Proof.
  intro E.
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP (js ++ VI ts))
    as (S1 & _ & A1 & F1 & G1 & K1 & _).
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP (js ++ VI [u]))
    as (S2 & _ & A2 & F2 & G2 & K2 & Q2).
  refine (g_so_objs V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            Gen_eq_dec Sk_eq_dec Obj_eq_dec _ _ [] u s _ _ _ _ _ _ E).
  - rewrite <- S1, <- S2. reflexivity.
  - rewrite <- F1, <- F2. reflexivity.
  - rewrite <- A1, <- A2. reflexivity.
  - rewrite <- G1, <- G2. reflexivity.
  - rewrite <- K1, <- K2. reflexivity.
  - intros o' ty Hu Hin.
    destruct (Proofs.sort_with_check_agree.swc_pdc_eqs_objs IP _ _ Hin) as [Hi|Hi].
    + exact (Proofs.pi_values_complete_lemmas.pvc_eobjs_incl _ _ _ Q2 Hi).
    + apply Proofs.pi_values_complete_lemmas.pvc_pdc_objs.
      apply in_app_iff in Hi. apply in_app_iff. destruct Hi as [Hi|Hi]; [left; exact Hi|right].
      unfold Spec.pi_universal.pu_term_values in Hi |- *.
      apply filter_In in Hi. apply filter_In. split; [|exact (proj2 Hi)].
      cbn [flat_map]. rewrite app_nil_r. exact Hu.
Qed.

(* Generator images are sorted in I's collage, hence in every theory. *)
Lemma pk_R3 g en :
  Spec.base_term_type.maps_to (Spec.base_instance.inst_gens D) g en ->
  exists u, Spec.base_transform.tf_gen_img RD h g = Some u /\
    forall js ts, soI (thI js ts) [] u = Some (inr en).
Proof.
  intro Hm.
  apply Proofs.base_term_type.maps_to_in in Hm.
  assert (Hs : exists IT, Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                  Gen_eq_dec dI fuel IP = Spec.base_saturate.run_ok IT).
  { pose proof Hpi as Hpi'. unfold Spec.pi_inst.pi_inst in Hpi'.
    destruct (Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec
                Gen_eq_dec dI fuel IP) as [IT|w] eqn:Hs;
      [exists IT; reflexivity | discriminate Hpi']. }
  destruct Hs as [IT Hs].
  assert (Hs0 := Hs).
  unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in Hs.
  destruct (Spec.base_saturate.sat_en_collage (Spec.base_instance.inst_sch IP)
              (Spec.base_collage.inst_collage IP)) as [Z|w'] eqn:HZ;
    [|discriminate Hs].
  destruct (dI fuel Z) as [q|why] eqn:Hd; [|discriminate Hs].
  assert (Hright := Hdr fuel Z q [] Hd (fun p (H : In p []) => match H with end)).
  rewrite Proofs.declare_monotone.declare_monotone_nil_proof in Hright.
  pose proof (Proofs.base_saturate_correct.saturate_correct_proof V Ty En1 Sym Fk1
    Att1 Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En1_eq_dec dI fuel IP Z q IT HZ Hd Hright Hs0)
    as (ND & Hrep & _).
  destruct (Proofs.pi_inst.pi_rows_gens_are_rows_proof V Ty Sym En1 Fk1 Att1 En2
    Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
    En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec dI dY fuel size M IP IT o P alpha g en Hs0 Hpi HP Ha Hm)
    as (i & u & _ & Hin & Hrepr & Himg).
  exists u. split; [exact Himg|].
  unfold Spec.base_saturate.sat_repr in Hrepr.
  destruct (Spec.base_saturate.key_lookup PeanoNat.Nat.eq_dec i
              (Spec.base_saturate.sat_rows IT)) as [[en0 t]|] eqn:Hk;
    [|discriminate Hrepr].
  injection Hrepr as Ht. subst t.
  apply Proofs.base_saturate.key_lookup_in in Hk.
  unfold Spec.base_saturate.sat_en, Spec.base_saturate.rows_of in Hin.
  rewrite map_map in Hin. apply in_map_iff in Hin.
  destruct Hin as [row [Hrow Hrin]]. apply filter_In in Hrin.
  destruct Hrin as [Hrin Hf]. simpl in Hrow.
  destruct row as [i' [en' u']]. simpl in Hrow, Hf. subst i'.
  destruct (En1_eq_dec en' en) as [Hee|Hne]; [|discriminate Hf].
  pose proof (Proofs.pi_rows_tf_valid.pi_nodup_fst_same _ _ _ _ ND Hk Hrin) as Heq.
  injection Heq as He1 Hu. subst u'.
  specialize (Hrep _ _ _ Hk).
  rewrite He1, Hee in Hrep.
  intros js ts.
  refine (pk_monoI [] js [] ts u (inr en) _ Hrep).
  intros x Hx. simpl in Hx. destruct Hx.
Qed.

(* Labelled-null images are sorted with po declared. *)
Lemma pk_R4 s ty :
  Spec.base_term_type.maps_to (Spec.base_instance.inst_sks D) s ty ->
  exists w, Spec.base_transform.tf_sk_img YD h s = Some w /\
    forall js ts, incl po js -> soI (thI js ts) [] w = Some (inl ty).
Proof.
  intro Hm. apply Proofs.base_term_type.maps_to_in in Hm.
  destruct (Proofs.pi_img_sorted.pi_img_sorted_proof V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
    Gen Sk Obj Cls java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
    Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec dI dY fuel size M IP o P alpha s ty Hdr Hsrc Hpi HP Ha Hm) as (w & Hw & Hs).
  exists w. split; [exact Hw|].
  intros js ts Hinc.
  refine (pk_monoI po js [] ts w (inl ty) _ (Hs [])).
  intros x Hx. apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
  - apply in_or_app. left. exact (Hinc x Hx).
  - simpl in Hx. destruct Hx.
Qed.

(* The sides of D's own equations are among D's collage terms. *)
Lemma pk_side_in e x :
  In e (Spec.base_instance.inst_eqs D) ->
  In x [Spec.base_instance.ieq_lhs e; Spec.base_instance.ieq_rhs e] ->
  In x (flat_map (fun q => [Spec.base_collage.ceq_lhs q; Spec.base_collage.ceq_rhs q])
          (Spec.base_collage.col_eqs (icol D))).
Proof.
  intros He Hx. apply in_flat_map.
  exists (Spec.base_collage.inst_eq_to_col e). split; [|exact Hx].
  unfold Spec.base_collage.inst_collage. cbn [Spec.base_collage.col_eqs].
  apply in_or_app. right. apply in_map. exact He.
Qed.

Lemma pk_VD_ppf e x :
  In e (Spec.base_instance.inst_eqs D) ->
  In x [Spec.base_instance.ieq_lhs e; Spec.base_instance.ieq_rhs e] ->
  incl (VD [x]) ppf.
Proof.
  intros He Hx p Hp. unfold ppf_d_values, Spec.pi_universal.pu_term_values in Hp |- *.
  apply filter_In in Hp. destruct Hp as [Hp Hacc]. apply filter_In. split; [|exact Hacc].
  cbn [flat_map] in Hp. rewrite app_nil_r in Hp.
  apply in_flat_map. exists x. split; [exact (pk_side_in e x He Hx)|exact Hp].
Qed.

(* R5: a value of a side of one of D's equations is a value of I's
   collage equations or one of ppf. *)
Lemma pk_R5_side x y s' o' ty :
  In (o', ty) (Spec.base_collage.term_objs x) ->
  Spec.base_transform.tf_apply RD YD h x = inl y ->
  soI (thI [] [y]) [] y = Some s' ->
  In x (flat_map (fun q => [Spec.base_collage.ceq_lhs q; Spec.base_collage.ceq_rhs q])
          (Spec.base_collage.col_eqs (icol D))) ->
  In (o', ty) (eobjs (Spec.base_collage.col_eqs (icol IP))) \/ In (o', ty) ppf.
Proof.
  intros Hin Hx Ky Hxs.
  pose proof (Proofs.prov_eq_transform_cong.tf_objs _ _ _ Hx _ _ Hin) as Hy.
  pose proof (g_objs_eobjs V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
                Gen_eq_dec Sk_eq_dec Obj_eq_dec _ [] y s' o' ty Ky Hy) as Hq.
  destruct (Proofs.sort_with_check_agree.swc_pdc_eqs_objs IP _ _ Hq) as [Hq'|Hq'];
    [left; exact Hq'|right].
  cbn [app] in Hq'.
  unfold ppf_d_values, Spec.pi_universal.pu_term_values in Hq' |- *.
  apply filter_In in Hq'. destruct Hq' as [_ Hacc]. apply filter_In.
  split; [|rewrite pk_L0; exact Hacc].
  apply in_flat_map. exists x. split; [exact Hxs|exact Hin].
Qed.

Lemma pk_sws (s0 : Spec.base_term_type.sort Ty En1) :
  exists s', Spec.sort_with_check_agree.sws_sort s' = s0.
Proof. destruct s0 as [a|a]; [exists (inl a)|exists (inr a)]; reflexivity. Qed.

Lemma pk_R5 ie o' ty :
  In ie (Spec.base_instance.inst_eqs D) ->
  In (o', ty) (Spec.base_collage.term_objs (Spec.base_instance.ieq_lhs ie)
               ++ Spec.base_collage.term_objs (Spec.base_instance.ieq_rhs ie)) ->
  In (o', ty) (eobjs (Spec.base_collage.col_eqs (icol IP))) \/ In (o', ty) ppf.
Proof.
  intros Hie Hin.
  destruct pk_C123 as (C1 & C2 & Hck).
  assert (HE := proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec RD YD Gen_eq_dec Sk_eq_dec _ h)) Hck).
  rewrite C1 in HE.
  destruct (HE ie Hie) as (l & r & s0 & [Hl Hr] & Hsl & Hsr & _).
  destruct (pk_sws s0) as [s' <-].
  pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof _ _ _ _ _ _ _ _ _ _ _ _
    java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec h [] [l] l s' (or_introl eq_refl) Hsl) as Kl.
  pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof _ _ _ _ _ _ _ _ _ _ _ _
    java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec h [] [r] r s' (or_introl eq_refl) Hsr) as Kr.
  rewrite C2 in Kl, Kr.
  apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
  - exact (pk_R5_side _ l s' o' ty Hin Hl Kl (pk_side_in ie _ Hie (or_introl eq_refl))).
  - exact (pk_R5_side _ r s' o' ty Hin Hr Kr
             (pk_side_in ie _ Hie (or_intror (or_introl eq_refl)))).
Qed.

(* OBJS: D's equation values (with jsD) are I's (with jsI). *)
Lemma pk_objs jsD jsI :
  incl jsD jsI -> incl ppf jsI ->
  forall p, In p (eobjs (Spec.base_collage.col_eqs (pdc D jsD))) ->
            In p (eobjs (Spec.base_collage.col_eqs (pdc IP jsI))).
Proof.
  intros Hjs Hpf p Hp.
  assert (Lift : In p (eobjs (Spec.base_collage.col_eqs (icol IP))) \/ In p jsI ->
                 In p (eobjs (Spec.base_collage.col_eqs (pdc IP jsI)))).
  { destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP jsI)
      as (_ & _ & _ & _ & _ & _ & Q).
    intros [H|H].
    - exact (Proofs.pi_values_complete_lemmas.pvc_eobjs_incl _ _ _ Q H).
    - exact (Proofs.pi_values_complete_lemmas.pvc_pdc_objs _ _ _ H). }
  apply Lift.
  destruct (Proofs.sort_with_check_agree.swc_pdc_eqs_objs D jsD p Hp) as [Hp'|Hp'];
    [|right; exact (Hjs p Hp')].
  destruct p as [o' ty].
  unfold Proofs.sort_with_check_agree.swc_eq_objs in Hp'.
  apply in_flat_map in Hp'. destruct Hp' as [e [He Hy]].
  unfold Spec.base_collage.inst_collage in He. simpl in He.
  apply in_app_iff in He. destruct He as [He|He].
  - left. unfold Proofs.sort_with_check_agree.swc_eq_objs.
    apply in_app_iff in He. destruct He as [He|He];
      apply in_map_iff in He; destruct He as [se [<- Hse]].
    + apply in_flat_map. exists (Spec.base_collage.sch_eq_to_col se). split.
      * unfold Spec.base_collage.inst_collage. simpl. rewrite <- pk_R2.
        apply in_app_iff. left. apply in_app_iff. left.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *.
        rewrite !Proofs.prov_eq_transform_cong.objs_sch_lift in Hy |- *. exact Hy.
    + apply in_flat_map. exists (Spec.base_collage.ts_eq_to_col se). split.
      * unfold Spec.base_collage.inst_collage. simpl. rewrite <- pk_R2.
        apply in_app_iff. left. apply in_app_iff. right.
        apply in_map_iff. exists se. split; [reflexivity|exact Hse].
      * simpl in Hy |- *.
        rewrite !Proofs.prov_eq_transform_cong.objs_ts_lift in Hy |- *. exact Hy.
  - apply in_map_iff in He. destruct He as [ie [<- Hie]].
    simpl in Hy.
    destruct (pk_R5 ie o' ty Hie Hy) as [H|H]; [left; exact H|right; exact (Hpf _ H)].
Qed.

(* SORTT: sorts in D (jsD declared) carry over to I (jsI declared). *)
Lemma pk_sortt jsD jsI :
  incl po jsI -> incl ppf jsI -> incl jsD jsI ->
  forall x s, soD (colth (pdc D jsD)) [] x = Some s ->
  exists y, Spec.base_transform.tf_apply RD YD h x = inl y /\
            soI (colth (pdc IP jsI)) [] y = Some s.
Proof.
  intros Hpo Hpf Hjs x s E.
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc D jsD)
    as (Ds & _ & Da & Df & Dg & Dk & _).
  destruct (Proofs.pi_values_complete_lemmas.pvc_le_pdc IP jsI)
    as (Is & _ & Ia & If & _ & _ & _).
  assert (Es : Spec.base_collage.col_sig (icol D) = Spec.base_collage.col_sig (icol IP))
    by (unfold Spec.base_collage.inst_collage; simpl; rewrite pk_R2; reflexivity).
  assert (Ea : Spec.base_collage.col_atts (icol D) = Spec.base_collage.col_atts (icol IP))
    by (unfold Spec.base_collage.inst_collage; simpl; rewrite pk_R2; reflexivity).
  assert (Ef : Spec.base_collage.col_fks (icol D) = Spec.base_collage.col_fks (icol IP))
    by (unfold Spec.base_collage.inst_collage; simpl; rewrite pk_R2; reflexivity).
  refine (Proofs.prov_eq_transform_cong.transport h
            (Spec.base_collage.kb_syms_of (pdc D jsD))
            (Spec.base_collage.kb_syms_of (pdc IP jsI)) _ x [] s E).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
  - intro f. rewrite !Proofs.prov_eq_transform_cong.lk_syms_sym, <- Ds, <- Is, Es.
    reflexivity.
  - intro k. rewrite !Proofs.prov_eq_transform_cong.lk_syms_fk, <- Df, <- If, Ef.
    reflexivity.
  - intro a. rewrite !Proofs.prov_eq_transform_cong.lk_syms_att, <- Da, <- Ia, Ea.
    reflexivity.
  - intros o' ty e El.
    destruct (Proofs.sort_with_check_agree.swc_lk_obj Ty_eq_dec Sym_eq_dec Fk1_eq_dec
                Att1_eq_dec RD YD Obj_eq_dec (pdc D jsD) o' ty e El) as [-> Hin].
    exact (Proofs.pi_values_complete_lemmas.pvc_lk_obj_found Ty_eq_dec Sym_eq_dec
             Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec (pdc IP jsI) o' ty
             (pk_objs jsD jsI Hjs Hpf _ Hin)).
  - intros g ss r El. rewrite Proofs.prov_eq_transform_cong.lk_syms_gen in El.
    destruct (Spec.base_term_type.assoc_lookup RD g
                (Spec.base_collage.col_gens (pdc D jsD))) as [en|] eqn:E1;
      [|discriminate El].
    simpl in El. injection El as <- <-.
    rewrite <- Dg in E1.
    change (Spec.base_term_type.assoc_lookup RD g (Spec.base_instance.inst_gens D)
            = Some en) in E1.
    destruct (pk_R3 g en (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ E1))
      as [u [Hu Ku]].
    split; [reflexivity|]. exists u. split; [exact Hu|].
    pose proof (Ku jsI []) as K. rewrite pk_TH0 in K. exact K.
  - intros g ss r El. rewrite Proofs.prov_eq_transform_cong.lk_syms_sk in El.
    destruct (Spec.base_term_type.assoc_lookup YD g
                (Spec.base_collage.col_sks (pdc D jsD))) as [ty|] eqn:E1;
      [|discriminate El].
    simpl in El. injection El as <- <-.
    rewrite <- Dk in E1.
    change (Spec.base_term_type.assoc_lookup YD g (Spec.base_instance.inst_sks D)
            = Some ty) in E1.
    destruct (pk_R4 g ty (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ E1))
      as [u [Hu Ku]].
    split; [reflexivity|]. exists u. split; [exact Hu|].
    pose proof (Ku jsI [] Hpo) as K. rewrite pk_TH0 in K. exact K.
Qed.

(* VALID: the row is a valid transform into I with jsI declared. *)
Lemma pk_valid jsI :
  incl po jsI -> incl ppf jsI ->
  Spec.pi_universal.pu_tf_valid RD YD
    (Spec.prov_eq_cong_declared.pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.prov_eq_cong_declared.pcd_th_dst (Spec.base_transform.tf_dst h) jsI))
    (Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
       Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec
       (Spec.prov_eq_cong_declared.pcd_th_dst (Spec.base_transform.tf_dst h) jsI))
    (Spec.base_transform.tf_src h) (Spec.base_transform.tf_dst h) h.
Proof.
  intros Hpo Hpf.
  destruct pk_C123 as (C1 & C2 & Hck).
  assert (HE := proj1 (proj2 (Proofs.base_transform_check.tf_eqs_check_ok_iff_proof
    _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
    Fk1_eq_dec Att1_eq_dec RD YD Gen_eq_dec Sk_eq_dec _ h)) Hck).
  pose proof (Proofs.pi_rows_tf_valid_c5.pi_c5_generic V Ty En1 Sym Fk1 Att1 _ _ Gen Sk
    Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec RD YD dI fuel IP po h Hdr C2 Hck) as H5.
  rewrite C1, C2.
  unfold Spec.pi_universal.pu_tf_valid, Spec.prov_eq_cong_declared.pcd_sort,
    Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst.
  refine (conj C1 (conj C2 (conj _ (conj _ _)))).
  - intros g en Hm. destruct (pk_R3 g en Hm) as [u [Hu Ku]].
    exists u. split; [exact Hu|].
    pose proof (Ku jsI []) as K. rewrite pk_TH0 in K. exact K.
  - intros g ty Hm. destruct (pk_R4 g ty Hm) as [u [Hu Ku]].
    exists u. split; [exact Hu|].
    pose proof (Ku jsI [] Hpo) as K. rewrite pk_TH0 in K. exact K.
  - intros e He.
    destruct (H5 e He) as (l & r & [Hl Hr] & Hlr).
    destruct (HE e He) as (l0 & r0 & s0 & [Hl0 Hr0] & _ & _ & Hsl & Hsr & _).
    rewrite Hl in Hl0. injection Hl0 as <-.
    rewrite Hr in Hr0. injection Hr0 as <-.
    assert (He' := He). rewrite C1 in He'.
    destruct (pk_sws s0) as [s' <-].
    assert (Kx : forall x y,
      In x [Spec.base_instance.ieq_lhs e; Spec.base_instance.ieq_rhs e] ->
      Spec.base_transform.tf_apply RD YD h x = inl y ->
      soD (thD [] [x]) [] x = Some s' ->
      soI (colth (pdc IP jsI)) [] y = Some s').
    { intros x y Hx Hy K.
      destruct (pk_sortt (VD [x]) jsI Hpo Hpf
                  (fun p Hp => Hpf p (pk_VD_ppf e x He' Hx p Hp)) x s' K)
        as [y' [Hy' Ky']].
      rewrite Hy in Hy'. injection Hy' as <-. exact Ky'. }
    pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
      _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec
      (Spec.base_transform.Build_transform (Spec.base_transform.tf_src h)
         (Spec.base_transform.tf_src h) [] [])
      [] [Spec.base_instance.ieq_lhs e] (Spec.base_instance.ieq_lhs e) s'
      (or_introl eq_refl) Hsl) as KL.
    pose proof (Proofs.check_sort_to_sort_of.check_sort_to_sort_of_proof
      _ _ _ _ _ _ _ _ _ _ _ _ java_tys obj_test V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec
      (Spec.base_transform.Build_transform (Spec.base_transform.tf_src h)
         (Spec.base_transform.tf_src h) [] [])
      [] [Spec.base_instance.ieq_rhs e] (Spec.base_instance.ieq_rhs e) s'
      (or_introl eq_refl) Hsr) as KR.
    cbn [Spec.base_transform.tf_dst] in KL, KR.
    rewrite C1 in KL, KR.
    pose proof (Kx _ l (or_introl eq_refl) Hl KL) as Sl.
    pose proof (Kx _ r (or_intror (or_introl eq_refl)) Hr KR) as Sr.
    exists l, r. split; [split; assumption|].
    pose proof (Proofs.declare_conservative_inhabited.declare_conservative_inhabited_th_with_proof
      V Ty En1 Sym Fk1 Att1 Gen Sk Obj Cls java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec IP jsI po
      [] [l; r] [] l r) as DCI.
    rewrite <- pk_TH0. apply DCI; clear DCI.
    + unfold Spec.declare_conservative_inhabited.dci_all_inhabited,
        Spec.declare_conservative_inhabited.dci_inhabited,
        Spec.declare_monotone.dm_declared.
      intros [o' ty] Hp. rewrite pk_TH0. cbn [snd].
      apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
      * exists (Spec.base_term.t_obj o' ty). apply g_decl_sort. exact (Hpo _ Hp).
      * unfold Spec.pi_universal.pu_term_values in Hp.
        apply filter_In in Hp. destruct Hp as [Hp _].
        cbn [flat_map] in Hp. rewrite app_nil_r in Hp.
        apply in_app_iff in Hp. destruct Hp as [Hp|Hp].
        -- eapply g_inhab; [exact Sl|exact Hp].
        -- eapply g_inhab; [exact Sr|exact Hp].
    + exists s'. rewrite pk_TH0. exact Sl.
    + exists s'. rewrite pk_TH0. exact Sr.
    + exact Hlr.
Qed.

Lemma pk_main t t' s :
  soD (thD [] [t]) [] t = Some s ->
  Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
    RD YD Obj_eq_dec En1_eq_dec (thD [] [t; t']) [] t t' ->
  exists u u',
    Spec.base_transform.tf_apply RD YD h t = inl u /\
    Spec.base_transform.tf_apply RD YD h t' = inl u' /\
    Spec.base_decide_sound.provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec (thI (po ++ ppf) [u; u']) [] u u' /\
    soI (thI (po ++ ppf) [u]) [] u = Some s /\
    soI (thI (po ++ ppf) [u']) [] u' = Some s.
Proof.
  intros Hs Heq.
  destruct pk_C123 as (C1 & C2 & _).
  destruct (Proofs.prov_eq_transform_cong.prov_ws RD YD _ [] t t' Heq) as [s1 [E1 E2]].
  assert (Hs' : soD (thD [] [t; t']) [] t = Some s).
  { refine (pk_monoD [] [] [t] [t; t'] t s _ Hs).
    intros p Hp. cbn [app] in Hp |- *.
    unfold Spec.pi_universal.pu_term_values in Hp |- *.
    apply filter_In in Hp. destruct Hp as [Hp Hacc]. apply filter_In.
    split; [|exact Hacc].
    cbn [flat_map] in Hp |- *. rewrite app_nil_r in Hp.
    apply in_or_app. left. exact Hp. }
  change (soD (thD [] [t; t']) [] t = Some s1) in E1.
  assert (s1 = s) as -> by congruence.
  change (soD (thD [] [t; t']) [] t' = Some s) in E2.
  assert (I1 : incl po ((po ++ ppf) ++ VD [t; t'])).
  { intros p Hp. apply in_or_app. left. apply in_or_app. left. exact Hp. }
  assert (I2 : incl ppf ((po ++ ppf) ++ VD [t; t'])).
  { intros p Hp. apply in_or_app. left. apply in_or_app. right. exact Hp. }
  assert (I3 : incl (VD [t; t']) ((po ++ ppf) ++ VD [t; t'])).
  { intros p Hp. apply in_or_app. right. exact Hp. }
  destruct (pk_sortt (VD [t; t']) _ I1 I2 I3 t s Hs') as [u [Hu Ku]].
  destruct (pk_sortt (VD [t; t']) _ I1 I2 I3 t' s E2) as [u' [Hu' Ku']].
  pose proof (pk_VD_VI t t' u u' Hu Hu') as Hvv.
  assert (Lf : forall y, soI (colth (pdc IP ((po ++ ppf) ++ VD [t; t']))) [] y = Some s ->
                         soI (thI (po ++ ppf) [u; u']) [] y = Some s).
  { intros y Ky. rewrite <- pk_TH0 in Ky.
    refine (pk_monoI _ _ [] [u; u'] y s _ Ky).
    intros p Hp. apply in_app_iff in Hp. destruct Hp as [Hp|Hp]; [|simpl in Hp; destruct Hp].
    apply in_app_iff in Hp. destruct Hp as [Hp|Hp]; apply in_or_app;
      [left; exact Hp | right; exact (Hvv p Hp)]. }
  exists u, u'. split; [exact Hu|]. split; [exact Hu'|]. split.
  - assert (Hsch : Spec.base_instance.inst_sch (Spec.base_transform.tf_src h)
                   = Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
      by (rewrite C1, C2; exact pk_R2).
    assert (Hincl : incl (VD [t; t']) ((po ++ ppf) ++ VI [u; u'])).
    { intros p Hp. apply in_or_app. right. exact (Hvv p Hp). }
    assert (J1 : incl po ((po ++ ppf) ++ VI [u; u'])).
    { intros p Hp. apply in_or_app. left. apply in_or_app. left. exact Hp. }
    assert (J2 : incl ppf ((po ++ ppf) ++ VI [u; u'])).
    { intros p Hp. apply in_or_app. left. apply in_or_app. right. exact Hp. }
    assert (Hpv : Spec.prov_eq_cong_declared.pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec
                    Fk1_eq_dec Att1_eq_dec RD YD Obj_eq_dec En1_eq_dec
                    (Spec.prov_eq_cong_declared.pcd_th_src
                       (Spec.base_transform.tf_src h) (VD [t; t'])) t t').
    { unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_src.
      rewrite C1.
      rewrite <- (Proofs.declare_monotone.declare_monotone_dec_collage_proof
                    _ _ _ _ _ _ _ _ _ D (VD [t; t'])).
      exact Heq. }
    destruct (Proofs.prov_eq_cong_declared.prov_eq_cong_declared_proof V Ty En1 Sym Fk1
      Att1 _ _ Gen Sk Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec RD YD
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En1_eq_dec h (VD [t; t'])
      ((po ++ ppf) ++ VI [u; u']) Hsch (pk_valid _ J1 J2) Hincl t t' Hpv)
      as (v & v' & Hv & Hv' & Hp).
    rewrite Hu in Hv. injection Hv as <-.
    rewrite Hu' in Hv'. injection Hv' as <-.
    unfold Spec.prov_eq_cong_declared.pcd_eq, Spec.prov_eq_cong_declared.pcd_th_dst in Hp.
    rewrite C2 in Hp. exact Hp.
  - split.
    + exact (pk_shrink _ [u; u'] u s (Lf u Ku)).
    + exact (pk_shrink _ [u; u'] u' s (Lf u' Ku')).
Qed.

End PK.

(* ------------------------------------------------------------------ *)
(* (b) The kept row preserves provable equality and sorts.             *)
(* ------------------------------------------------------------------ *)

Theorem pi_kept_preserves_eqI_proof : pi_kept_preserves_eqI.
Proof.
  unfold pi_kept_preserves_eqI.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test cls_enum
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    alpha t t' s Hdr _ _ Hsrc Hpi HP Ha Hs Heq.
  exact (pk_main V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls java_tys obj_test
    cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP o P
    alpha Hdr Hsrc Hpi HP Ha t t' s Hs Heq).
Qed.

Print Assumptions pi_plan_fixed_image_proof.
Print Assumptions pi_kept_preserves_eqI_proof.
