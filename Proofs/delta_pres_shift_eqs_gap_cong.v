(* Print Assumptions at the end reports "Closed under the global context". *)

(* Gap C2 of piece delta-pres-shift-eqs:
   a proof of Proofs/delta_pres_shift_eqs_reduce2.v's dpse_gap_cong2.

   Plan. P = tf_src h, Q = tf_dst h, AP = the accepted values of a, b.
   1. gc_transfer: provable moves from one theory to another with the
      same sorts declared, more symbols, and every well-sorted equation
      of the first provable in the second.
   2. Pk (gc_Pk): P with only its equations whose two sides have one
      sort in P's theory with AP declared, plus o = o for every value of
      P's collage equations. a = b moves from P (AP declared) to Pk.
   3. h' (gc_h'): h read as a transform out of Pk. It is valid into Q
      with js ++ (accepted values of a', b') declared: the kept
      equations by dpse_wv_eqs, the o = o ones by dpse_vals_cover.
   4. prov_eq_cong_declared_proof sends a = b to a' = b'.
   5. The sorts of a' and b' come from transport (prov_eq_transform_cong)
      out of P with only a's (b's) values declared. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_sig
  Spec.base_decide Spec.base_instance Spec.base_collage Spec.base_decide_free
  Spec.base_decide_cong Spec.base_decide_sound Spec.base_transform
  Spec.base_transform_check Spec.base_saturate_correct Spec.sigma_types_iff
  Spec.pi_inst Spec.pi_universal Spec.prov_eq_transform_cong
  Spec.prov_eq_cong_declared.
From CqlCoq Require Proofs.base_decide_sound Proofs.delta_pres_shift_eqs_reduce2
  Proofs.delta_pres_shift_eqs_reduce Proofs.prov_eq_cong_declared
  Proofs.prov_eq_transform_cong Proofs.map_trans_respects_tables
  Proofs.declare_monotone.

Set Warnings "-register-all".
Set Warnings "-notation-overridden".

#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.
#[local] Arguments h_sym {Ty Sym Fk Att Gen Sk Obj} f.
#[local] Arguments h_fk {Ty Sym Fk Att Gen Sk Obj} k.
#[local] Arguments h_att {Ty Sym Fk Att Gen Sk Obj} a.
#[local] Arguments h_gen {Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments h_sk {Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments h_obj {Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Part 1. Moving provable equality between theories.                 *)
(* ------------------------------------------------------------------ *)

Section Transfer.
  Context {V Ty En Sym Fk Att Gen Sk Obj : Type}.
  Context {Vd   : forall x y : V,   {x = y} + {x <> y}}.
  Context {Tyd  : forall x y : Ty,  {x = y} + {x <> y}}.
  Context {Symd : forall x y : Sym, {x = y} + {x <> y}}.
  Context {Fkd  : forall x y : Fk,  {x = y} + {x <> y}}.
  Context {Attd : forall x y : Att, {x = y} + {x <> y}}.
  Context {Gend : forall x y : Gen, {x = y} + {x <> y}}.
  Context {Skd  : forall x y : Sk,  {x = y} + {x <> y}}.
  Context {Objd : forall x y : Obj, {x = y} + {x <> y}}.
  Context {End  : forall x y : En,  {x = y} + {x <> y}}.

  Local Abbreviation so := (sort_of Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation pv := (provable Vd Tyd Symd Fkd Attd Gend Skd Objd End).
  Local Abbreviation col := (collage V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation symlook :=
    (sym_lookup Ty En Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd).

  Lemma gc_transfer : forall th1 th2,
    (forall c, ctx_declared th1 c -> ctx_declared th2 c) ->
    (forall c t s, so th1 c t = Some s -> so th2 c t = Some s) ->
    (forall c l r s, In (c, l, r) (kb_eqs th1) -> ctx_declared th1 c ->
       so th1 c l = Some s -> so th1 c r = Some s -> pv th2 c l r) ->
    forall c t u, pv th1 c t u -> pv th2 c t u.
  Proof.
    intros th1 th2 HD HS HA c t u H.
    induction H as [c t s Hd Hs | c t t' _ IH | c t t' t'' _ IH1 _ IH2
                   | c l r s Hin Hd H1 H2 | c f ts us s Hd _ IH H1 H2
                   | c a u u' s _ IH H1 H2 | c k u u' s _ IH H1 H2
                   | gamma theta t t' sigma _ IH Hd Hm
                   | c | c t u ts us _ IH _ IH2]
      using Proofs.base_decide_sound.pv_mut with (P0 := fun c ts us _ =>
        provable_args Vd Tyd Symd Fkd Attd Gend Skd Objd End th2 c ts us).
    - apply pv_refl with (s := s); [apply HD, Hd | apply HS, Hs].
    - apply pv_symm, IH.
    - eapply pv_trans; eassumption.
    - eapply HA; eassumption.
    - apply pv_sym with (s := s); [apply HD, Hd | exact IH | apply HS, H1 | apply HS, H2].
    - apply pv_att with (s := s); [exact IH | apply HS, H1 | apply HS, H2].
    - apply pv_fk with (s := s); [exact IH | apply HS, H1 | apply HS, H2].
    - apply pv_subst with (theta := theta); [exact IH | apply HD, Hd |].
      unfold ctx_morphism in *. intros x s' Hx. apply HS, Hm, Hx.
    - apply pa_nil.
    - apply pa_cons; assumption.
  Qed.

  (* Two collages with the same symbols but their equations' values. *)
  Lemma gc_lk_incl : forall (C1 C2 : col),
    col_sig C1 = col_sig C2 -> col_fks C1 = col_fks C2 ->
    col_atts C1 = col_atts C2 -> col_gens C1 = col_gens C2 ->
    col_sks C1 = col_sks C2 ->
    incl (Proofs.map_trans_respects_tables.col_objs C1)
         (Proofs.map_trans_respects_tables.col_objs C2) ->
    forall h e, symlook h (kb_syms (col_to_kb C1)) = Some e ->
                symlook h (kb_syms (col_to_kb C2)) = Some e.
  Proof.
    intros C1 C2 E1 E2 E3 E4 E5 Hi h e H.
    assert (R : forall C : col,
      (forall o ty, head_eqb Ty Sym Fk Att Gen Sk Obj Tyd Symd Fkd Attd Gend Skd Objd
                      h (h_obj o ty) = false) ->
      symlook h (kb_syms (col_to_kb C)) =
      symlook h (kb_sym_entries C ++ kb_fk_entries C ++ kb_att_entries C
                 ++ kb_gen_entries C ++ kb_sk_entries C)).
    { intros C Hh. cbn [col_to_kb kb_syms]. unfold kb_syms_of.
      rewrite Proofs.map_trans_respects_tables.lk_app,
        (Proofs.map_trans_respects_tables.lk_obj_part_none C h Hh).
      reflexivity. }
    destruct h as [f|k|a|g|s|o ty].
    6: { destruct (Proofs.map_trans_respects_tables.lk_obj_out C1 o ty e H) as [-> Hin].
         apply Proofs.map_trans_respects_tables.lk_obj_in, Hi, Hin. }
    all: rewrite R in H by (intros; reflexivity); rewrite R by (intros; reflexivity);
      unfold kb_sym_entries, kb_fk_entries, kb_att_entries, kb_gen_entries,
        kb_sk_entries in *;
      rewrite <- E1, <- E2, <- E3, <- E4, <- E5; exact H.
  Qed.

End Transfer.

(* The accepted values of a list of terms. *)
Lemma gc_tv_in {V Ty Sym Fk Att Gen Sk Obj Cls : Type} (jt : list (Ty * Cls))
    (ot : Cls -> Obj -> obj_verdict) (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (srts : list Ty) (ts : list (term V Ty Sym Fk Att Gen Sk Obj)) p :
  In p (pu_term_values jt ot Tyd srts ts) <->
  In p (flat_map term_objs ts) /\ pu_obj_accepted jt ot Tyd srts p = true.
Proof. unfold pu_term_values. apply filter_In. Qed.

Lemma gc_tv_incl {V Ty Sym Fk Att G1 S1 G2 S2 Obj Cls : Type} (jt : list (Ty * Cls))
    (ot : Cls -> Obj -> obj_verdict) (Tyd : forall x y : Ty, {x = y} + {x <> y})
    (s1 s2 : list Ty) (ts : list (term V Ty Sym Fk Att G1 S1 Obj))
    (us : list (term V Ty Sym Fk Att G2 S2 Obj)) :
  s1 = s2 ->
  (forall p, In p (flat_map term_objs ts) -> In p (flat_map term_objs us)) ->
  incl (pu_term_values jt ot Tyd s1 ts) (pu_term_values jt ot Tyd s2 us).
Proof.
  intros <- H p Hp. apply gc_tv_in in Hp. destruct Hp as [H1 H2].
  apply gc_tv_in. split; [apply H, H1 | exact H2].
Qed.

(* The equation o = o of an instance. *)
Definition gc_vq {V Ty Sym Fk Att Gen Sk Obj : Type} (p : Obj * Ty)
    : inst_eq V Ty Sym Fk Att Gen Sk Obj :=
  Build_inst_eq (t_obj (fst p) (snd p)) (t_obj (fst p) (snd p)).

(* An instance with its equations E2 in place of P's: the theory's
   equations other than P's own are kept. *)
Lemma gc_eqs_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Pp : inst_pres V Ty En Sym Fk Att Gen Sk Obj) E2 L c l r :
  In (c, l, r) (kb_eqs (col_to_kb (pi_declare (inst_collage Pp) L))) ->
  (forall e, In e (inst_eqs Pp) -> c = [] -> l = ieq_lhs e -> r = ieq_rhs e ->
     In e E2) ->
  In (c, l, r) (kb_eqs (col_to_kb (pi_declare
     (inst_collage (Build_inst_pres (inst_sch Pp) (inst_gens Pp) (inst_sks Pp) E2)) L))).
Proof.
  intros Hin HE.
  cbn [col_to_kb kb_eqs pi_declare inst_collage col_eqs inst_eqs inst_sch] in Hin |- *.
  rewrite !map_app, !in_app_iff in Hin |- *.
  destruct Hin as [[H|H]|H].
  - left; left; exact H.
  - left; right. rewrite in_map_iff in H |- *. destruct H as [x [Ex Hx]].
    rewrite in_map_iff in Hx. destruct Hx as [e [<- He]].
    cbn in Ex. injection Ex as <- <- <-.
    exists (inst_eq_to_col e). split; [reflexivity|].
    apply in_map. apply HE; [exact He | reflexivity | reflexivity | reflexivity].
  - right; exact H.
Qed.

Lemma gc_vals_in {V Ty En Sym Fk Att Gen Sk Obj : Type}
    (Pp : inst_pres V Ty En Sym Fk Att Gen Sk Obj) E1 p :
  In p (Proofs.map_trans_respects_tables.col_objs (inst_collage Pp)) ->
  In p (Proofs.map_trans_respects_tables.col_objs (inst_collage
    (Build_inst_pres (inst_sch Pp) (inst_gens Pp) (inst_sks Pp)
       (E1 ++ map gc_vq (Proofs.map_trans_respects_tables.col_objs (inst_collage Pp)))))).
Proof.
  intros Hp. unfold Proofs.map_trans_respects_tables.col_objs.
  apply in_flat_map. exists (inst_eq_to_col (gc_vq p)). split.
  - cbn [inst_collage col_eqs inst_eqs inst_sch].
    apply in_or_app. right. apply in_map. apply in_or_app. right. apply in_map. exact Hp.
  - destruct p as [o ty]. cbn. left. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Part 2. The congruence.                                            *)
(* ------------------------------------------------------------------ *)

Section Cong2.

  Context {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}.
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.
  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable js : list (Obj * Ty).
  Variable h : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj.

  Local Abbreviation so1 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation so2 := (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv1 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation pv2 := (provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
    Att_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec).
  Local Abbreviation app := (tf_apply Gen1_eq_dec Sk1_eq_dec).
  Local Abbreviation th1 L := (col_theory (pi_declare (inst_collage (tf_src h)) L)).
  Local Abbreviation th2 L := (col_theory (pi_declare (inst_collage (tf_dst h)) L)).
  Local Abbreviation tvP ts := (pu_term_values java_tys obj_test Ty_eq_dec
    (sig_sorts (col_sig (inst_collage (tf_src h)))) ts).
  Local Abbreviation tvQ ts := (pu_term_values java_tys obj_test Ty_eq_dec
    (sig_sorts (col_sig (inst_collage (tf_dst h)))) ts).

  (* Keep an equation of P when its two sides have one sort in P's
     theory with L declared. *)
  Definition gc_keep (L : list (Obj * Ty)) (e : inst_eq V Ty Sym Fk Att Gen1 Sk1 Obj)
      : bool :=
    match so1 (th1 L) [] (ieq_lhs e), so1 (th1 L) [] (ieq_rhs e) with
    | Some x, Some y => srt_eqb Ty_eq_dec En_eq_dec x y
    | _, _ => false
    end.

  Definition gc_Pk (L : list (Obj * Ty)) : inst_pres V Ty En Sym Fk Att Gen1 Sk1 Obj :=
    Build_inst_pres (inst_sch (tf_src h)) (inst_gens (tf_src h)) (inst_sks (tf_src h))
      (filter (gc_keep L) (inst_eqs (tf_src h))
       ++ map gc_vq (Proofs.map_trans_respects_tables.col_objs (inst_collage (tf_src h)))).

  Definition gc_h' (L : list (Obj * Ty))
      : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj :=
    Build_transform (gc_Pk L) (tf_dst h) (tf_gens h) (tf_sks h).

  Lemma gc_ext : forall L t, app (gc_h' L) t = app h t.
  Proof.
    intros L t. apply Proofs.prov_eq_cong_declared.pcd_tf_apply_ext; reflexivity.
  Qed.

  Lemma gc_objs : forall t t', app h t = inl t' ->
    forall p, In p (term_objs t) -> In p (term_objs t').
  Proof.
    intros t t' E [o ty] Hin.
    exact (Proofs.prov_eq_transform_cong.tf_objs h t t' E o ty Hin).
  Qed.

  Lemma gc_main :
    @Proofs.delta_pres_shift_eqs_reduce2.dpse_vals_cover V Ty En Sym Fk Att Gen1 Sk1
      Gen2 Sk2 Obj js (tf_src h) (tf_dst h) ->
    @Proofs.delta_pres_shift_eqs_reduce.dpse_cong_at
      V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h.
  Proof.
    intros Hcov Hsch [Hg [Hk He]] a b s Hs Hab.
    assert (Hsorts : sig_sorts (col_sig (inst_collage (tf_src h)))
                     = sig_sorts (col_sig (inst_collage (tf_dst h))))
      by (cbn; rewrite Hsch; reflexivity).
    assert (Hjs : forall L, incl js (js ++ L))
      by (intros L p Hp; apply in_or_app; left; exact Hp).
    (* the sort of a, and a = b, in P's theory with their values *)
    assert (Hs1 : so1 (th1 (tvP [a])) [] a = Some s).
    { unfold pu_sort_with, pu_th_with in Hs.
      rewrite Proofs.declare_monotone.dm_pd_dec in Hs. exact Hs. }
    assert (Hab1 : pv1 (th1 (tvP [a; b])) [] a b).
    { unfold pu_eq_with, pu_th_with in Hab.
      rewrite Proofs.declare_monotone.dm_pd_dec in Hab. exact Hab. }
    (* the sort of b, with b's values *)
    assert (Hb3 : so1 (th1 (tvP [b])) [] b = Some s).
    { destruct (Proofs.prov_eq_transform_cong.prov_ws Gen1_eq_dec Sk1_eq_dec _ _ _ _ Hab1)
        as [s' [Ha' Hb']].
      assert (Ha2 : so1 (th1 (tvP [a; b])) [] a = Some s).
      { apply (Proofs.declare_monotone.dm_pd_sort _ (tvP [a]) (tvP [a; b]) [] a s);
          [|exact Hs1].
        apply gc_tv_incl; [reflexivity|]. intros p Hp. cbn in Hp |- *.
        rewrite app_nil_r in Hp. apply in_or_app. left. exact Hp. }
      pose proof (eq_trans (eq_sym Ha') Ha2) as E. injection E as ->.
      refine (Proofs.map_trans_respects_tables.ks_wv_restrict
                (inst_collage (tf_src h)) (tvP [a; b]) (tvP [b]) [] b s Hb' _).
      intros p Hp.
      destruct (Proofs.map_trans_respects_tables.ks_wv_objs _ _ _ _ _ _ Hb' Hp) as [H|H];
        [left; exact H | right].
      apply gc_tv_in in H. apply gc_tv_in. split; [|exact (proj2 H)].
      cbn. apply in_or_app. left. exact Hp. }
    (* transport out of P with L1 declared into Q with js ++ L2 declared *)
    assert (GEN : forall L1 L2 t s0, incl L1 L2 ->
               so1 (th1 L1) [] t = Some s0 ->
               exists u, app h t = inl u /\ so2 (th2 (js ++ L2)) [] u = Some s0).
    { intros L1 L2 t s0 HL E.
      refine (Proofs.prov_eq_transform_cong.transport h
                (kb_syms_of (pi_declare (inst_collage (tf_src h)) L1))
                (kb_syms_of (pi_declare (inst_collage (tf_dst h)) (js ++ L2)))
                _ t [] s0 E).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - intro f. rewrite !Proofs.prov_eq_transform_cong.lk_syms_sym.
        cbn. rewrite Hsch. reflexivity.
      - intro k. rewrite !Proofs.prov_eq_transform_cong.lk_syms_fk.
        cbn. rewrite Hsch. reflexivity.
      - intro a0. rewrite !Proofs.prov_eq_transform_cong.lk_syms_att.
        cbn. rewrite Hsch. reflexivity.
      - intros o ty e El.
        destruct (Proofs.map_trans_respects_tables.lk_obj_out
                    (pi_declare (inst_collage (tf_src h)) L1) o ty e El) as [-> Hin].
        apply (Proofs.map_trans_respects_tables.lk_obj_in
                 (pi_declare (inst_collage (tf_dst h)) (js ++ L2))).
        apply (proj2 (Proofs.map_trans_respects_tables.colobjs_wv
                        (inst_collage (tf_dst h)) (js ++ L2) (o, ty))).
        apply (proj1 (Proofs.map_trans_respects_tables.colobjs_wv
                        (inst_collage (tf_src h)) L1 (o, ty))) in Hin.
        destruct Hin as [Hin|Hin].
        + destruct (Hcov (o, ty) Hin) as [H|H];
            [right; apply in_or_app; left; exact H | left; exact H].
        + right. apply in_or_app. right. apply HL, Hin.
      - intros g ss r El. rewrite Proofs.prov_eq_transform_cong.lk_syms_gen in El.
        destruct (assoc_lookup Gen1_eq_dec g
                    (col_gens (pi_declare (inst_collage (tf_src h)) L1))) as [en|] eqn:E1;
          [|discriminate El].
        cbn in El. injection El as <- <-.
        change (assoc_lookup Gen1_eq_dec g (inst_gens (tf_src h)) = Some en) in E1.
        destruct (Hg g en (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ E1))
          as [u [Hu Ku]].
        split; [reflexivity|]. exists u. split; [exact Hu|].
        unfold pcd_sort, pcd_th_dst in Ku.
        rewrite Proofs.declare_monotone.dm_pd_dec in Ku.
        exact (Proofs.declare_monotone.dm_pd_sort _ js (js ++ L2) [] u _ (Hjs L2) Ku).
      - intros g ss r El. rewrite Proofs.prov_eq_transform_cong.lk_syms_sk in El.
        destruct (assoc_lookup Sk1_eq_dec g
                    (col_sks (pi_declare (inst_collage (tf_src h)) L1))) as [ty|] eqn:E1;
          [|discriminate El].
        cbn in El. injection El as <- <-.
        change (assoc_lookup Sk1_eq_dec g (inst_sks (tf_src h)) = Some ty) in E1.
        destruct (Hk g ty (Proofs.prov_eq_transform_cong.assoc_maps_to _ _ _ _ E1))
          as [u [Hu Ku]].
        split; [reflexivity|]. exists u. split; [exact Hu|].
        unfold pcd_sort, pcd_th_dst in Ku.
        rewrite Proofs.declare_monotone.dm_pd_dec in Ku.
        exact (Proofs.declare_monotone.dm_pd_sort _ js (js ++ L2) [] u _ (Hjs L2) Ku). }
    destruct (GEN (tvP [a]) (tvP [a]) a s (fun p Hp => Hp) Hs1) as [a' [Ea Sa]].
    destruct (GEN (tvP [b]) (tvP [b]) b s (fun p Hp => Hp) Hb3) as [b' [Eb Sb]].
    (* a = b in Pk *)
    assert (HabK : pv1 (col_theory (pi_declare (inst_collage (gc_Pk (tvP [a; b])))
                                     (tvP [a; b]))) [] a b).
    { assert (HS : forall c t s0, so1 (th1 (tvP [a; b])) c t = Some s0 ->
                   so1 (col_theory (pi_declare (inst_collage (gc_Pk (tvP [a; b])))
                                     (tvP [a; b]))) c t = Some s0).
      { intros c t s0 H0. unfold sort_of in *.
        refine (Proofs.map_trans_respects_tables.ksort_mono _ _ _ c t s0 H0).
        apply gc_lk_incl; [reflexivity | reflexivity | reflexivity | reflexivity
                          | reflexivity |].
        intros p Hp.
        apply (proj1 (Proofs.map_trans_respects_tables.colobjs_wv
                        (inst_collage (tf_src h)) (tvP [a; b]) p)) in Hp.
        apply (proj2 (Proofs.map_trans_respects_tables.colobjs_wv
                        (inst_collage (gc_Pk (tvP [a; b]))) (tvP [a; b]) p)).
        destruct Hp as [Hp|Hp]; [left | right; exact Hp].
        apply (gc_vals_in (tf_src h)). exact Hp. }
      refine (gc_transfer _ _ _ HS _ [] a b Hab1).
      - intros c Hc. exact Hc.
      - intros c l r s0 Hin Hc Hl Hr.
        apply pv_ax with (s := s0); [| exact Hc | apply HS, Hl | apply HS, Hr].
        apply (gc_eqs_in (tf_src h) _ (tvP [a; b])); [exact Hin|].
        intros e He0 Ec El Er. subst c l r.
        apply in_or_app. left. apply filter_In. split; [exact He0|].
        unfold gc_keep. rewrite Hl, Hr.
        apply Proofs.map_trans_respects_tables.seqb_refl. }
    (* h' is valid into Q with js and the values of a', b' declared *)
    assert (HV : pu_tf_valid Gen1_eq_dec Sk1_eq_dec
              (pcd_sort V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
                 (pcd_th_dst (tf_dst h) (js ++ tvQ [a'; b'])))
              (pcd_eq V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                 Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec
                 (pcd_th_dst (tf_dst h) (js ++ tvQ [a'; b'])))
              (tf_src (gc_h' (tvP [a; b]))) (tf_dst (gc_h' (tvP [a; b])))
              (gc_h' (tvP [a; b]))).
    { unfold pu_tf_valid.
      refine (conj eq_refl (conj eq_refl (conj _ (conj _ _)))).
      - intros g en Hm. destruct (Hg g en Hm) as [u [Hu Ku]].
        exists u. split; [exact Hu|].
        unfold pcd_sort, pcd_th_dst in *.
        rewrite Proofs.declare_monotone.dm_pd_dec in *.
        exact (Proofs.declare_monotone.dm_pd_sort _ js _ [] u _ (Hjs _) Ku).
      - intros g ty Hm. destruct (Hk g ty Hm) as [u [Hu Ku]].
        exists u. split; [exact Hu|].
        unfold pcd_sort, pcd_th_dst in *.
        rewrite Proofs.declare_monotone.dm_pd_dec in *.
        exact (Proofs.declare_monotone.dm_pd_sort _ js _ [] u _ (Hjs _) Ku).
      - unfold tf_respects_eqs. intros e He0.
        change (In e (filter (gc_keep (tvP [a; b])) (inst_eqs (tf_src h))
                      ++ map gc_vq (Proofs.map_trans_respects_tables.col_objs
                                      (inst_collage (tf_src h))))) in He0.
        apply in_app_iff in He0. destruct He0 as [He0|He0].
        + apply filter_In in He0. destruct He0 as [He0 Hkp].
          unfold gc_keep in Hkp.
          destruct (so1 (th1 (tvP [a; b])) [] (ieq_lhs e)) as [x|] eqn:Ex;
            [|discriminate Hkp].
          destruct (so1 (th1 (tvP [a; b])) [] (ieq_rhs e)) as [y|] eqn:Ey;
            [|discriminate Hkp].
          apply Proofs.map_trans_respects_tables.seqb_true in Hkp. subst y.
          destruct (He e He0 (ex_intro _ (tvP [a; b]) (ex_intro _ x (conj Ex Ey))))
            as [l [r [Hl [Hr Hlr]]]].
          exists l, r. split.
          * unfold tfc_images, tfc_trans. rewrite !gc_ext. split; assumption.
          * unfold pcd_eq, pcd_th_dst in *.
            rewrite Proofs.declare_monotone.dm_pd_dec in *.
            exact (Proofs.declare_monotone.dm_pd_provable _ js _ [] l r (Hjs _) Hlr).
        + apply in_map_iff in He0. destruct He0 as [[o ty] [<- Hp]].
          exists (t_obj o ty), (t_obj o ty). split.
          * unfold tfc_images, tfc_trans. split; reflexivity.
          * unfold pcd_eq, pcd_th_dst.
            rewrite Proofs.declare_monotone.dm_pd_dec.
            apply pv_refl with (s := inl ty); [intros x s' []|].
            unfold sort_of.
            apply Proofs.map_trans_respects_tables.ksort_obj_intro.
            apply (Proofs.map_trans_respects_tables.lk_obj_in
                     (pi_declare (inst_collage (tf_dst h)) (js ++ tvQ [a'; b']))).
            apply (proj2 (Proofs.map_trans_respects_tables.colobjs_wv
                            (inst_collage (tf_dst h)) (js ++ tvQ [a'; b']) (o, ty))).
            destruct (Hcov (o, ty) Hp) as [H|H];
              [right; apply in_or_app; left; exact H | left; exact H]. }
    assert (Hincl : incl (tvP [a; b]) (js ++ tvQ [a'; b'])).
    { intros p Hp. apply in_or_app. right. revert p Hp.
      apply gc_tv_incl; [exact Hsorts|].
      intros p Hp. cbn in Hp |- *. rewrite app_nil_r in Hp |- *.
      apply in_app_iff in Hp. apply in_app_iff.
      destruct Hp as [Hp|Hp]; [left; exact (gc_objs a a' Ea p Hp)
                              | right; exact (gc_objs b b' Eb p Hp)]. }
    destruct (Proofs.prov_eq_cong_declared.prov_eq_cong_declared_proof
                V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec Sym_eq_dec
                Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
                Obj_eq_dec En_eq_dec (gc_h' (tvP [a; b])) (tvP [a; b])
                (js ++ tvQ [a'; b']) Hsch HV Hincl a b HabK)
      as [u [u' [Eu [Eu' Huu]]]].
    rewrite gc_ext, Ea in Eu. injection Eu as <-.
    rewrite gc_ext, Eb in Eu'. injection Eu' as <-.
    exists a', b'. split; [exact Ea|]. split; [exact Eb|]. split; [exact Huu|].
    split.
    - unfold pu_sort_with, pu_th_with.
      rewrite Proofs.declare_monotone.dm_pd_dec.
      apply (Proofs.declare_monotone.dm_pd_sort _ (js ++ tvP [a]) _ [] a' s);
        [|exact Sa].
      intros p Hp. apply in_app_iff in Hp. apply in_app_iff.
      destruct Hp as [Hp|Hp]; [left; exact Hp | right].
      revert p Hp. apply gc_tv_incl; [exact Hsorts|].
      intros p Hp. cbn in Hp |- *. rewrite app_nil_r in Hp |- *.
      exact (gc_objs a a' Ea p Hp).
    - unfold pu_sort_with, pu_th_with.
      rewrite Proofs.declare_monotone.dm_pd_dec.
      apply (Proofs.declare_monotone.dm_pd_sort _ (js ++ tvP [b]) _ [] b' s);
        [|exact Sb].
      intros p Hp. apply in_app_iff in Hp. apply in_app_iff.
      destruct Hp as [Hp|Hp]; [left; exact Hp | right].
      revert p Hp. apply gc_tv_incl; [exact Hsorts|].
      intros p Hp. cbn in Hp |- *. rewrite app_nil_r in Hp |- *.
      exact (gc_objs b b' Eb p Hp).
  Qed.

End Cong2.

Lemma dpse_gap_cong2_proof : Proofs.delta_pres_shift_eqs_reduce2.dpse_gap_cong2.
Proof.
  unfold Proofs.delta_pres_shift_eqs_reduce2.dpse_gap_cong2.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls java_tys obj_test
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
         Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h Hcov.
  exact (gc_main java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
           Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec js h Hcov).
Qed.

Print Assumptions dpse_gap_cong2_proof.
