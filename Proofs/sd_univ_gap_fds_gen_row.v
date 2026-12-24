(* sd-3, piece sd-universal: the gap Proofs.sd_univ_gap_fd_same.sdu_fds_gen_row.

   Route: P = sigma_M(I) (the presentation of s1) is read in the model
   of Proofs/sd_tri_gap_dt_gen_back.v (Section Model), whose elements
   are the rows of J's tables JT, with a generator a of P read as the
   row talg_nf JT (g a).  Then P |- t_gen a = tg (sat_presents of s1)
   gives talg_nf JT (g a) = talg_nf JT (g tg).
   The model needs two facts about g = sigma_M(f); counit(J), stated
   here as named gaps:
     sdu_gr_gens: g sends each generator of P, of entity e, to a term
                   whose normal form in JT is a row of e;
     sdu_gr_eqs: g sends both sides of each entity-sorted equation
                   of P to terms with one normal form in JT.
   Helpers have the prefix sdgr_. *)

From Stdlib Require Import List PeanoNat.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_typeside Spec.base_schema Spec.base_mapping
  Spec.base_translate Spec.base_instance Spec.base_collage
  Spec.base_decide_free Spec.base_decide_cong Spec.base_decide_sound
  Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.delta_inst Spec.sigma_tables Spec.sd_counit.
From CqlCoq Require Import Proofs.base_decide_sound
  Proofs.map_trans_respects_tables Proofs.sigma_pw_trans_sort
  Proofs.sigma_pw_reflect_sem Proofs.sigma_pw_reflect_tab
  Proofs.sigma_pw_reflect_m1 Proofs.sigma_pw_reflect_hs
  Proofs.sd_tri_gap_dt_gen_back.
From CqlCoq Require Proofs.sd_univ_gap_fd_same Spec.delta_trans
  Spec.base_saturate_correct Spec.delta_inst_valid Spec.sd_natural
  Spec.sd_unit Spec.sigma_trans Spec.base_transform_id_comp
  Proofs.base_saturate Proofs.base_saturate_correct
  Proofs.sigma_pointwise Proofs.sigma_sat_presents Proofs.sigma_trans
  Proofs.sigma_pres Proofs.sigma_tables.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".
Set Warnings "-deprecated".

#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Reading a transform g: P -> J in the model of J's rows.            *)
(* ------------------------------------------------------------------ *)

Section GR.
  Context {V Ty En Sym Fk Att Gen Sk Obj GenP SkP : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gd   : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sd   : forall x y : Sk,  {x = y} + {x <> y}.
  Variable GPd  : forall x y : GenP, {x = y} + {x <> y}.
  Variable SPd  : forall x y : SkP, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tmP := (term V Ty Sym Fk Att GenP SkP Obj).

  Variable JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable P : inst_pres V Ty En Sym Fk Att GenP SkP Obj.
  Variable g : transform V Ty En Sym Fk Att GenP SkP Gen Sk Obj.

  Local Notation thP := (col_to_kb (inst_collage P)).
  Local Notation ksP c t :=
    (kb_sort Vd Tyd Symd Fkd Attd GPd SPd Objd End (kb_syms thP) c t).
  Local Notation nf t := (Spec.base_talg.talg_nf Fkd Gd JT t).

  (* the row a generator of P is read as *)
  Definition sdgr_gid (a : GenP) : nat :=
    match tf_gen_img GPd g a with
    | Some b => match nf b with Some n => n | None => 0 end
    | None => 0
    end.

  Lemma sdgr_gid_eq : forall a b n,
    tf_gen_img GPd g a = Some b -> nf b = Some n -> sdgr_gid a = n.
  Proof. intros a b n Hb Hn. unfold sdgr_gid. rewrite Hb, Hn. reflexivity. Qed.

  Local Notation denP rho t := (den nat (sdg4_Gi sdgr_gid) (sdg4_Fi Fkd JT) rho t).

  (* a value of a term read in the model is the normal form of its image *)
  Lemma sdgr_den_back : forall (t : tmP) e rho z b n,
    ksP [] t = Some (inr e) -> denP rho t z ->
    tf_apply GPd SPd g t = inl b -> nf b = Some n -> n = z.
  Proof.
    intros t. induction t as [x|f args|a0 u IHu|k u IHu|a|s0|o ty];
      intros e rho z b n Hs Hd Hb Hn.
    - cbn in Hs. discriminate Hs.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
    - apply ksort_fk_inv in Hs. destruct Hs as [s1 [H1 H2]].
      rewrite ks_fk in H1.
      destruct (assoc_lookup Fkd k (col_fks (inst_collage P))) as [[e1 e2]|];
        [|discriminate H1].
      injection H1 as <- _.
      cbn [tf_apply] in Hb.
      destruct (tf_apply GPd SPd g u) as [bu|w] eqn:Ebu; [|discriminate Hb].
      injection Hb as <-.
      cbn [Spec.base_talg.talg_nf] in Hn.
      destruct (nf bu) as [m|] eqn:Em; [|discriminate Hn].
      destruct Hd as [y [Hy Hf]].
      pose proof (IHu e1 rho y bu m H2 Hy eq_refl Em) as <-.
      unfold sdg4_Fi in Hf. congruence.
    - cbn [tf_apply] in Hb.
      destruct (tf_gen_img GPd g a) as [ba|] eqn:Ea; [|discriminate Hb].
      injection Hb as Hb. subst ba. cbn in Hd. unfold sdg4_Gi in Hd. subst z.
      symmetry. exact (sdgr_gid_eq a b n Ea Hn).
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
  Qed.
End GR.

Lemma sdgr_maps_to_lookup {K X : Type} (d : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) (k : K) (v : X) :
  maps_to l k v -> assoc_lookup d k l = Some v.
Proof.
  intros [l1 [l2 [-> Hn]]]. induction l1 as [|[k' v'] l1 IH]; cbn.
  - destruct (d k k) as [_|E]; [reflexivity|contradiction E; reflexivity].
  - destruct (d k k') as [E|E].
    + subst k'. exfalso. apply (Hn v'). left. reflexivity.
    + apply IH. intros w Hw. apply (Hn w). right. exact Hw.
Qed.

(* The forward reading: with every generator of P sent to a row of its
   entity, an entity-sorted term of P is sent to a term whose normal
   form is a row of that entity, and that row is a value of the term. *)
Section GR2.
  Context {V Ty En Sym Fk Att Gen Sk Obj GenP SkP : Type}.
  Variable Vd   : forall x y : V,   {x = y} + {x <> y}.
  Variable Tyd  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable Symd : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fkd  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Attd : forall x y : Att, {x = y} + {x <> y}.
  Variable Gd   : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sd   : forall x y : Sk,  {x = y} + {x <> y}.
  Variable GPd  : forall x y : GenP, {x = y} + {x <> y}.
  Variable SPd  : forall x y : SkP, {x = y} + {x <> y}.
  Variable Objd : forall x y : Obj, {x = y} + {x <> y}.
  Variable End  : forall x y : En,  {x = y} + {x <> y}.

  Local Abbreviation tmP := (term V Ty Sym Fk Att GenP SkP Obj).

  Variable J : inst_pres V Ty En Sym Fk Att Gen Sk Obj.
  Variable JT : sat_tables V Ty En Sym Fk Att Gen Sk Obj.
  Variable P : inst_pres V Ty En Sym Fk Att GenP SkP Obj.
  Variable g : transform V Ty En Sym Fk Att GenP SkP Gen Sk Obj.

  Local Notation thP := (col_to_kb (inst_collage P)).
  Local Notation ksP c t :=
    (kb_sort Vd Tyd Symd Fkd Attd GPd SPd Objd End (kb_syms thP) c t).
  Local Notation nf t := (Spec.base_talg.talg_nf Fkd Gd JT t).
  Local Notation gid := (sdgr_gid Fkd Gd GPd JT g).
  Local Notation denP rho t := (den nat (sdg4_Gi gid) (sdg4_Fi Fkd JT) rho t).

  Variable JP : Spec.base_saturate_correct.sat_presents Vd Tyd Symd Fkd Attd Gd Sd Objd End J JT.
  Variable HPsch : inst_sch P = inst_sch J.
  Variable HG : forall a e, In (a, e) (inst_gens P) ->
    exists b n t, tf_gen_img GPd g a = Some b /\ nf b = Some n /\
      In (n, (e, t)) (sat_rows JT).

  Lemma sdgr_den_fwd : forall (t : tmP) e rho b,
    ksP [] t = Some (inr e) -> tf_apply GPd SPd g t = inl b ->
    exists n, nf b = Some n /\ denP rho t n /\ sdg4_el JT e n.
  Proof.
    intros t. induction t as [x|f args|a0 u IHu|k u IHu|a|s0|o ty];
      intros e rho b Hs Hb.
    - cbn in Hs. discriminate Hs.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
    - apply ksort_fk_inv in Hs. destruct Hs as [s1 [H1 H2]].
      pose proof H1 as H1'. rewrite ks_fk in H1'.
      destruct (assoc_lookup Fkd k (col_fks (inst_collage P))) as [[e1 e2]|];
        [|discriminate H1'].
      injection H1' as <- _.
      cbn [tf_apply] in Hb.
      destruct (tf_apply GPd SPd g u) as [bu|w] eqn:Ebu; [|discriminate Hb].
      injection Hb as <-.
      destruct (IHu e1 rho bu H2 eq_refl) as [m [Hm [Hdm Hem]]].
      destruct (sdg4_fk_tot Vd Tyd Symd Fkd Attd Gd Sd GPd SPd Objd End J JT P
                  JP HPsch k e1 e m H1 Hem) as [y [Hy Hey]].
      exists y. cbn [Spec.base_talg.talg_nf]. rewrite Hm.
      split; [exact Hy|]. split; [|exact Hey].
      exists m. split; [exact Hdm|exact Hy].
    - cbn [kb_sort] in Hs.
      destruct (sym_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (h_gen a) (kb_syms thP))
        as [[[|s1 ss] r]|] eqn:E; try discriminate Hs.
      injection Hs as ->. rewrite ks_gen in E.
      cbn [inst_collage col_gens sch_collage app] in E.
      destruct (assoc_lookup GPd a (inst_gens P)) as [e0|] eqn:E2; [|discriminate E].
      injection E as <-. apply sdg4_assoc_in in E2.
      destruct (HG a e0 E2) as [b' [n [t [Hb' [Hn Ht]]]]].
      cbn [tf_apply] in Hb. rewrite Hb' in Hb. injection Hb as <-.
      exists n. split; [exact Hn|]. split.
      + cbn. unfold sdg4_Gi. symmetry. exact (sdgr_gid_eq Fkd Gd GPd JT g a b' n Hb' Hn).
      + exists t. exact Ht.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
    - destruct (hd_inr _ _ _ _ Hs) as [[? E]|[[? E]|[? [? E]]]]; discriminate E.
  Qed.
End GR2.

(* ------------------------------------------------------------------ *)
(* The two named gaps.  Same binders and premises as                   *)
(* Proofs.sd_univ_gap_fd_same.sdu_fds_gen_row.                         *)
(* ------------------------------------------------------------------ *)

(* (gens) g = sigma_M(f); counit(J) sends each generator a of
   P = sigma_M(I), of entity e, to a term whose normal form in J's
   tables is a row of e. *)
Definition sdu_gr_gens : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentation of unit(I); delta_M(g):
            delta_M(sigma_M(I)) *)
         (PresDS_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (* equality of the middle presentation of sigma_M(f); counit(J):
            sigma_M(delta_M(J)) *)
         (PresSD_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen SkJ Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ
                    Obj))
         (fuelJ : nat)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(J)) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ
                 Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj)
         (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen Sk
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen SkJ Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S, J one on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* K = delta_M(sigma_M(I)), on the tables and type algebra s1 built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(J)) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
    (* f is a transform I -> delta_M(J) *)
    Spec.base_transform.tf_src f = I ->
    Spec.base_transform.tf_dst f = Spec.delta_inst.dlo_pres D ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec f ->
    forall u k,
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u ->
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k ->
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall a e,
        In (a, e) (Spec.base_instance.inst_gens
                     (Spec.sigma_tables.sgt_out_pres s1)) ->
        exists b n t,
          Spec.base_transform.tf_gen_img Gen_eq_dec g a = Some b /\
          Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b = Some n /\
          In (n, (e, t)) (Spec.base_saturate.sat_rows JT).

(* (eqs) g sends the two sides of each entity-sorted equation of P to
   terms with one normal form in J's tables. *)
Definition sdu_gr_eqs : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentation of unit(I); delta_M(g):
            delta_M(sigma_M(I)) *)
         (PresDS_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (* equality of the middle presentation of sigma_M(f); counit(J):
            sigma_M(delta_M(J)) *)
         (PresSD_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen SkJ Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ
                    Obj))
         (fuelJ : nat)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(J)) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen SkJ Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ
                 Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen SkJ Att2) Obj)
         (f : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen Sk
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen SkJ Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S, J one on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec
      dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec GenJ_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ
      Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* K = delta_M(sigma_M(I)), on the tables and type algebra s1 built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(J)) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s2 ->
    (* f is a transform I -> delta_M(J) *)
    Spec.base_transform.tf_src f = I ->
    Spec.base_transform.tf_dst f = Spec.delta_inst.dlo_pres D ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
      Att1_eq_dec Gen_eq_dec Sk_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
      Obj_eq_dec En1_eq_dec f ->
    forall u k,
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u ->
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k ->
    forall sf g dg,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf ->
      Spec.sigma_trans.sto_src sf = s1 ->
      Spec.sigma_trans.sto_dst sf = s2 ->
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g ->
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg ->
      forall q e,
        In q (Spec.base_instance.inst_eqs (Spec.sigma_tables.sgt_out_pres s1)) ->
        Spec.base_decide_cong.kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec
          Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
          (Spec.base_decide_free.kb_syms
             (Spec.base_collage.col_to_kb
                (Spec.base_collage.inst_collage
                   (Spec.sigma_tables.sgt_out_pres s1))))
          [] (Spec.base_instance.ieq_lhs q) = Some (inr e) ->
        exists b b' n,
          Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec g
            (Spec.base_instance.ieq_lhs q) = inl b /\
          Spec.base_transform.tf_apply Gen_eq_dec Sk_eq_dec g
            (Spec.base_instance.ieq_rhs q) = inl b' /\
          Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b = Some n /\
          Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b' = Some n.

(* ------------------------------------------------------------------ *)
(* The reduction.                                                      *)
(* ------------------------------------------------------------------ *)

Lemma sdu_fds_gen_row_from :
  sdu_gr_gens -> sdu_gr_eqs -> Proofs.sd_univ_gap_fd_same.sdu_fds_gen_row.
Proof.
  intros GG GE. unfold Proofs.sd_univ_gap_fd_same.sdu_fds_gen_row.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg a e0 x tg bt Ha Hx Htg Hbt.
  pose proof (GG V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg) as GEN.
  pose proof (GE V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec
    Obj_eq_dec PresDS_eq_dec PresSD_eq_dec java_tys obj_test fk_var dJ fuelJ
    oA dA fuelA oB dB fuelB M I J JT JA D s1 K s2 f
    HM HMr HI HJ HdJ HdA HdB HT HA HD Hs1 HK Hs2 Efs Efd Hf u k Hu Hk
    sf g dg Hsf Esf1 Esf2 Hg Hdg) as EQS.
  clear GG GE.
  (* J's tables present J *)
  assert (HJP : Spec.base_saturate_correct.sat_presents V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  Obj_eq_dec En2_eq_dec J JT).
  { pose proof HT as HS'.
    unfold Spec.base_saturate.saturate_inst, Spec.base_saturate.saturate in HS'.
    destruct (Spec.base_saturate.sat_en_collage (inst_sch J) (inst_collage J))
      as [Zs|w] eqn:HZ; [|cbn in HS'; discriminate HS'].
    destruct (dJ fuelJ Zs) as [q|w] eqn:Hq; [|cbn in HS'; discriminate HS'].
    exact (Proofs.base_saturate_correct.saturate_correct_proof V Ty En2 Sym
             Fk2 Att2 GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
             Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec dJ fuelJ
             J Zs q JT HZ Hq (HdJ fuelJ Zs q Hq) HT). }
  (* the tables of s1 present P = sigma_M(I) *)
  pose proof (Proofs.sigma_sat_presents.sigma_sat_presents_proof
                _ _ _ _ _ _ _ _ _ _ _ _ V_eq_dec En1_eq_dec Fk1_eq_dec
                Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec
                Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 HdA Hs1) as SP.
  destruct SP as [SNd [SRow [SNf [SUn [SFk SGen]]]]].
  pose proof (Proofs.sigma_trans.sgtr_pres_of_ok V_eq_dec En1_eq_dec
                Fk1_eq_dec Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec
                Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                oA dA fuelA M I s1 Hs1) as SPo.
  apply Proofs.sigma_pres.sigma_pres_ok_iff_proof in SPo.
  destruct SPo as [Hsch [_ [HF2 _]]].
  assert (HPsch : inst_sch (Spec.sigma_tables.sgt_out_pres s1) = inst_sch J).
  { rewrite Hsch, (proj1 HJ). reflexivity. }
  (* a is a generator of P at M e0 *)
  pose proof (sdgr_maps_to_lookup Gen_eq_dec _ _ _ Ha) as Hlk.
  destruct (Proofs.sigma_pw_trans_sort.lk_gen_forall2 (Gend := Gen_eq_dec)
              _ (map_en_img En1_eq_dec M) _ _ HF2 a e0 Hlk) as [e2 [Hlk2 _]].
  assert (Hpe : Spec.base_saturate_correct.pres_en_term V_eq_dec Ty_eq_dec
                  Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
                  Obj_eq_dec En2_eq_dec (Spec.sigma_tables.sgt_out_pres s1)
                  e2 (t_gen a)).
  { unfold Spec.base_saturate_correct.pres_en_term, sort_of,
      Spec.base_saturate_correct.col_theory.
    cbn [kb_sort]. rewrite Proofs.sigma_pw_trans_sort.ks_gen.
    cbn [inst_collage col_gens sch_collage app]. rewrite Hlk2. reflexivity. }
  destruct (SGen a e2 Hpe) as [x' [r'' [Hx' [Hrow Hprov]]]].
  cbn [Spec.base_talg.talg_nf] in Hx. rewrite Hx in Hx'. injection Hx' as <-.
  pose proof (Proofs.sigma_pointwise.pw_repr_of_row _ _ _ _ SNd Hrow) as Hrepr.
  rewrite Hrepr in Htg. injection Htg as <-.
  (* the model *)
  assert (HgenP : forall a' e',
    In (a', e') (inst_gens (Spec.sigma_tables.sgt_out_pres s1)) ->
    exists t, In (sdgr_gid Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g a', (e', t))
                 (sat_rows JT)).
  { intros a' e' H. destruct (GEN a' e' H) as [b [n [t [Hb [Hn Ht]]]]].
    exists t. rewrite (sdgr_gid_eq Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g a' b n Hb Hn).
    exact Ht. }
  assert (Hinst : forall q e rho z z',
    In q (inst_eqs (Spec.sigma_tables.sgt_out_pres s1)) ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec
      (kb_syms (col_to_kb (inst_collage (Spec.sigma_tables.sgt_out_pres s1))))
      [] (ieq_lhs q) = Some (inr e) ->
    kb_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec En2_eq_dec
      (kb_syms (col_to_kb (inst_collage (Spec.sigma_tables.sgt_out_pres s1))))
      [] (ieq_rhs q) = Some (inr e) ->
    den nat (sdg4_Gi (sdgr_gid Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g))
      (sdg4_Fi Fk2_eq_dec JT) rho (ieq_lhs q) z ->
    den nat (sdg4_Gi (sdgr_gid Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g))
      (sdg4_Fi Fk2_eq_dec JT) rho (ieq_rhs q) z' ->
    z = z').
  { intros q e rho z z' Hq Hl Hr Hdl Hdr.
    destruct (EQS q e Hq Hl) as [b [b' [n [Hb [Hb' [Hn Hn']]]]]].
    pose proof (sdgr_den_back V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En2_eq_dec JT _ g _ e rho z b n Hl Hdl Hb Hn) as E1.
    pose proof (sdgr_den_back V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
                  En2_eq_dec JT _ g _ e rho z' b' n Hr Hdr Hb' Hn') as E2.
    congruence. }
  (* the image of the representative *)
  pose proof (SRow _ _ _ Hrow) as Hsr.
  unfold Spec.base_saturate_correct.pres_en_term, sort_of,
    Spec.base_saturate_correct.col_theory in Hsr.
  assert (HG : forall a' e',
    In (a', e') (inst_gens (Spec.sigma_tables.sgt_out_pres s1)) ->
    exists b n t, tf_gen_img Gen_eq_dec g a' = Some b /\
      Spec.base_talg.talg_nf Fk2_eq_dec GenJ_eq_dec JT b = Some n /\
      In (n, (e', t)) (sat_rows JT)) by exact GEN.
  destruct (sdgr_den_fwd V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
              J JT _ g HJP HPsch HG r'' e2 (fun _ _ => True) bt Hsr Hbt)
    as [n [Hn [Hden _]]].
  (* the image of a *)
  pose proof (sdg4_assoc_in Gen_eq_dec _ _ _ Hlk2) as Hin2.
  destruct (GEN a e2 Hin2) as [b [n0 [t0 [Hb [Hn0 _]]]]].
  assert (Hs : sdgr_gid Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g a = n).
  { apply (sdg4_sound V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
             GenJ_eq_dec SkJ_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec
             J JT (Spec.sigma_tables.sgt_out_pres s1)
             (sdgr_gid Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g)
             HJP HPsch HgenP Hinst (t_gen a) r'' e2 (fun _ _ => True)).
    - exact Hprov.
    - exact Hpe.
    - exact eq_refl.
    - exact Hden. }
  exists b. split; [exact Hb|]. rewrite Hn0, Hn. f_equal.
  rewrite <- (sdgr_gid_eq Fk2_eq_dec GenJ_eq_dec Gen_eq_dec JT g a b n0 Hb Hn0).
  exact Hs.
Qed.
