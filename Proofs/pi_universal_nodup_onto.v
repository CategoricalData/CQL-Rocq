(* Proofs for piece pi-universal-nodup, claim (4) (onto) of
   Spec.pi_universal_nodup.pun_bijection. Statement: Spec/pi_universal_nodup.v.
   This file gives the construction and reductions below.
   Proofs/pi_universal_nodup_assembly.v combines them with the steps of
   Proofs/pi_universal_nodup_iface.v, each proved in its own file.

   Construction. Given f: Delta_M(J) -> I valid (pun_flat_valid_tf) and
   a list hg giving each generator of J a row of Pi_M(I), the candidate
   preimage is
     pun_onto_h hg f:= mk_pu_hom hg (pun_sks_of f),
   where pun_sks_of f sends a labelled null s of J to f's image of the
   labelled null inl s of Delta_M(J).

   Proved here (all Qed, closed):
     - pun_sks_of_lookup: h's null lookup at s is f's image of inl s.
     - pun_D_inl_maps: a labelled null s of J of type ty (first entry) is
       the labelled null inl s of Delta_M(J), of the same type ty (first
       entry).
     - pun_onto_from_eqs: claim (4) for f, from four facts about hg:
         (HG)  every generator g of J at entity t goes to a row (t, j)
               that Pi_M(I) has (first clause of pun_hom_valid);
         (HFG) on every generator r of Delta_M(J), h^b's image
               (pu_flat_gen) is found and is pic_eq to f's image;
         (HFA) on every labelled null x.att of Delta_M(J), h^b's image
               (pu_flat_sk) is found and is pic_eq to f's image;
         (HE)  the third clause of pun_hom_valid (J's equations hold in
               Pi_M(I) under h).
       Proved inside it: the second clause of pun_hom_valid (nulls go to
       terms of the right pic_sort), that pu_flat succeeds, and that the
       result is pun_flat_same_tf to f (generators by HFG, nulls inl s
       by construction and pic_eq reflexivity, nulls x.att by HFA).

   Also proved here (all Qed, closed):
     - pun_choose_hg: builds hg (finite choice over J's generators) so
       that (HG) holds and each generator's row satisfies a given INV.
     - pun_eval_path: paths g.fk1...fkn of J evaluate under h to rows
       satisfying INV, when INV holds at generators and is carried along
       po_fks.
     - pun_onto_from_inv: claim (4) for f from an abstract INV with
       (HB) base rows, (HS) step along po_fks, (HRG)/(HRA) INV at x's
       representative gives the flat agreement at x, (HE). (HG), (HFG),
       (HFA) of pun_onto_from_eqs are discharged from these.
   Intended INV u (t, j): row alpha = (t, j) is the same (pu_tf_same
   under pic_eq) as T_u: Delta_M(y t) -> I, T_u(s, x') = f(s, J's row
   of u.rep(x')), T_u(x'.att) = f((J's row of u.rep(x')).att).

   Not done in this file:
     - building hg with (HG), (HFG), (HFA). This needs, for each
       generator g of J at t, the transform T_g: Delta_M(y t) -> I,
       T_g(s, x) = f(s, row of J of x's path applied to g), shown valid
       under pic_sort/pic_eq (so that pi_inst_complete_proof gives a kept
       row alpha_g ~ T_g); and then that pu_eval of a representative
       g.p1...pn through po_fks lands on a row ~ T_{row of g.p}
       (pi_fk_target_sound, one step at a time, plus congruence of
       precomposition under pu_tf_same). Both need a Yoneda-style
       comparison of y(t)'s saturated tables with J's (rows of y(t) at
       M(s) are paths from t; provable equality in y(t) implies provable
       equality in J after substituting g; J's tables follow provable
       equality).
     - (HE): needs evaluation soundness (pun_eval_sound) and the same
       comparison. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.pi_universal_nodup.
From CqlCoq Require Spec.pi_inst Spec.base_transform Spec.pi_inst_complete
  Spec.base_term Spec.base_collage Spec.base_decide Spec.base_decide_sound
  Spec.base_saturate Spec.base_instance Spec.pi_universal Spec.base_talg
  Spec.delta_inst Spec.base_term_type Spec.base_mapping Spec.base_schema
  Proofs.pi_inst_complete
  Proofs.pi_universal Proofs.base_term_type Proofs.delta_functor
  Proofs.pi_universal_nodup_base.

Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Lists of (key, value).                                              *)
(* ------------------------------------------------------------------ *)

Lemma puo_assoc_filter_ne {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k k0 : K) (l : list (K * X)) :
  k <> k0 ->
  Spec.base_term_type.assoc_lookup dec k
    (filter (fun p => if dec (fst p) k0 then false else true) l)
  = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  intro Hne. induction l as [|[k1 v1] l IH]; [reflexivity|].
  cbn [filter fst]. destruct (dec k1 k0) as [->|Hk1].
  - cbn [Spec.base_term_type.assoc_lookup].
    destruct (dec k k0) as [E|_]; [contradiction|exact IH].
  - cbn [Spec.base_term_type.assoc_lookup].
    destruct (dec k k1); [reflexivity|exact IH].
Qed.

Lemma puo_assoc_first_keys {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (k : K) (l : list (K * X)) :
  Spec.base_term_type.assoc_lookup dec k (Spec.base_saturate.first_keys dec l)
  = Spec.base_term_type.assoc_lookup dec k l.
Proof.
  induction l as [|[k0 v0] l IH]; [reflexivity|].
  cbn [Spec.base_saturate.first_keys Spec.base_term_type.assoc_lookup].
  destruct (dec k k0) as [_|Hne]; [reflexivity|].
  rewrite puo_assoc_filter_ne by exact Hne. exact IH.
Qed.

Lemma puo_maps_to_first_keys {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list (K * X)) k v :
  Spec.base_term_type.maps_to l k v ->
  Spec.base_term_type.maps_to (Spec.base_saturate.first_keys dec l) k v.
Proof.
  intro H. apply (Proofs.base_term_type.lk_some dec).
  rewrite puo_assoc_first_keys.
  exact (Proofs.base_term_type.maps_to_lookup dec l k v H).
Qed.

(* The first entry of s in l is the first entry of inl s in the list of
   l's entries renamed by inl, followed by anything. *)
Lemma puo_maps_to_inl {K K' X : Type} (l : list (K * X)) (r : list ((K + K') * X)) k v :
  Spec.base_term_type.maps_to l k v ->
  Spec.base_term_type.maps_to (map (fun p => (inl (fst p), snd p)) l ++ r) (inl k) v.
Proof.
  intros (l1 & l2 & -> & Hn).
  exists (map (fun p => (inl (fst p), snd p)) l1),
         (map (fun p => (inl (fst p), snd p)) l2 ++ r).
  split.
  - rewrite map_app. cbn [map fst snd]. rewrite <- app_assoc. reflexivity.
  - intros w Hw. apply in_map_iff in Hw. destruct Hw as ([k1 w1] & E & Hin).
    cbn [fst snd] in E. injection E as E1 E2. subst k1 w1.
    exact (Hn w Hin).
Qed.


(* ------------------------------------------------------------------ *)
(* Round 2: choosing the rows of J's generators, and evaluating paths. *)
(* ------------------------------------------------------------------ *)

(* A finite choice into a list of entries: for each key of l some value
   with Q, read back by key_lookup. *)
Lemma puo_choose_list {K X : Type} (dec : forall x y : K, {x = y} + {x <> y})
    (l : list K) (Q : K -> X -> Prop) :
  (forall k, In k l -> exists x, Q k x) ->
  exists hl : list (K * X), forall k, In k l ->
    exists x, Spec.base_saturate.key_lookup dec k hl = Some x /\ Q k x.
Proof.
  induction l as [|k0 l IH]; intro H.
  - exists []. intros k [].
  - destruct (H k0 (or_introl eq_refl)) as (x0 & Hx0).
    destruct (IH (fun k Hk => H k (or_intror Hk))) as (hl & Hhl).
    exists ((k0, x0) :: hl). intros k Hk.
    cbn [Spec.base_saturate.key_lookup]. destruct (dec k k0) as [->|N].
    + exists x0. split; [reflexivity|exact Hx0].
    + destruct Hk as [E|Hk]; [subst k; contradiction N; reflexivity|].
      exact (Hhl k Hk).
Qed.

(* ------------------------------------------------------------------ *)
(* The construction.                                                   *)
(* ------------------------------------------------------------------ *)

Section Onto.

Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type}.
Variable java_tys : list (Ty * Cls).
Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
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
Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.
Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

Local Abbreviation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation presI :=
  (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
Local Abbreviation presJ :=
  (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation tabJ :=
  (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation row := (Spec.delta_inst.delta_row En1).
Local Abbreviation yJ := (Spec.base_talg.talg_gen SkJ Att2).
Local Abbreviation presD :=
  (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row yJ Obj).
Local Abbreviation TFD :=
  (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yJ Gen Sk Obj).
Local Abbreviation out :=
  (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ tmI).
Local Abbreviation decJ := (Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)).
Local Abbreviation rowEq := (Spec.pi_universal.pu_row_eq_dec En1_eq_dec).
Local Abbreviation yJEq := (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec).
Local Abbreviation picEq IP := (Spec.pi_inst_complete.pic_eq java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec IP).
Local Abbreviation picSort IP := (Spec.pi_inst_complete.pic_sort java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
    Obj_eq_dec En1_eq_dec IP).
Local Abbreviation flatJ := (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation flat_gen := (Spec.pi_universal.pu_flat_gen En1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation flat_sk := (Spec.pi_universal.pu_flat_sk En2_eq_dec
    Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec).
Local Abbreviation SETJ M dJ fuelJ JP JT JA DJ := (Spec.pi_universal.pu_setting_J
    java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
    Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
    M dJ fuelJ JP JT JA DJ).

(* The labelled nulls of the candidate preimage: s goes to f's image of
   the labelled null inl s of Delta_M(J). *)
Definition pun_sks_of (f : TFD) : list (SkJ * tmI) :=
  flat_map (fun p => match fst p with
                     | inl s => [(s, snd p)]
                     | inr _ => []
                     end) (Spec.base_transform.tf_sks f).

Definition pun_onto_h (hg : list (GenJ * (En2 * nat))) (f : TFD) : hom :=
  Spec.pi_universal.mk_pu_hom hg (pun_sks_of f).

Lemma pun_sks_of_lookup (f : TFD) s :
  Spec.base_saturate.key_lookup SkJ_eq_dec s (pun_sks_of f)
  = Spec.base_transform.tf_sk_img yJEq f (inl s).
Proof.
  unfold pun_sks_of, Spec.base_transform.tf_sk_img.
  induction (Spec.base_transform.tf_sks f) as [|[y u] l IH]; [reflexivity|].
  cbn [flat_map fst snd Spec.base_term_type.assoc_lookup].
  destruct y as [s'|xa].
  - cbn [app Spec.base_saturate.key_lookup].
    destruct (SkJ_eq_dec s s') as [E|N]; destruct (yJEq (inl s) (inl s')) as [E'|N'].
    + reflexivity.
    + subst s'. contradiction N'. reflexivity.
    + injection E' as E'. contradiction.
    + exact IH.
  - cbn [app]. destruct (yJEq (inl s) (inr xa)) as [E'|_]; [discriminate E'|exact IH].
Qed.

(* A labelled null s of J (first entry, type ty) is the labelled null
   inl s of Delta_M(J), first entry with the same type. *)
Lemma pun_D_inl_maps M (dJ : decJ) fuelJ (JP : presJ) (JT : tabJ) JA DJ s ty :
  SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
  Spec.base_term_type.maps_to
    (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DJ)) (inl s) ty.
Proof.
  intros (_&_&_&_&HTA&HDJ) Hm.
  destruct (Proofs.delta_functor.df_delta_inst_pres _ _ _ _ _ _ _ _ _ _ _ _
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HDJ) as [_ Hs].
  rewrite Hs. clear Hs HDJ.
  unfold Spec.base_talg.talg_of in HTA.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  match type of HTA with
  | context [match ?x with Spec.base_talg.ta_stop _ => _ | Spec.base_talg.ta_ok _ => _ end] =>
      destruct x; try discriminate HTA
  end.
  injection HTA as <-. cbn [Spec.base_talg.talg_sks].
  unfold Spec.base_talg.talg_gens.
  apply puo_maps_to_inl. apply puo_maps_to_first_keys.
  unfold Spec.base_collage.inst_collage. cbn [Spec.base_collage.col_sks].
  unfold Spec.base_collage.sch_collage. cbn [Spec.base_collage.col_sks app].
  exact Hm.
Qed.

(* pu_map ends in pu_ok when every step does. *)
Lemma puo_map_ok {A B : Type}
    (F : A -> Spec.pi_universal.pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj B)
    (l : list A) :
  (forall a, In a l -> exists b, F a = Spec.pi_universal.pu_ok b) ->
  exists bs, Spec.pi_universal.pu_map F l = Spec.pi_universal.pu_ok bs.
Proof.
  induction l as [|a l IH]; intro H.
  - exists []. reflexivity.
  - destruct (H a (or_introl eq_refl)) as (b & Hb).
    destruct IH as (bs & Hbs); [intros a' Ha'; exact (H a' (or_intror Ha'))|].
    exists (b :: bs). cbn [Spec.pi_universal.pu_map].
    rewrite Hb. cbn [Spec.pi_universal.pu_bind]. rewrite Hbs. reflexivity.
Qed.

(* pic_eq is reflexive on a term with a pic_sort. *)
Lemma pun_pic_refl (IP : presI) u s :
  picSort IP u = Some s -> picEq IP u u.
Proof.
  intro H. exists []. split; [intros p []|].
  exact (Proofs.pi_universal_nodup_base.pun_refl_of_sort java_tys obj_test
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En1_eq_dec IP [] u s H).
Qed.

(* Claim (4), reduced to four facts about the generator part hg of the
   preimage. *)
Theorem pun_onto_from_eqs M (dJ : decJ) fuelJ (IP : presI) (o : out)
    (JP : presJ) (JT : tabJ) JA DJ (hg : list (GenJ * (En2 * nat))) (f : TFD) :
  let D := Spec.delta_inst.dlo_pres DJ in
  let h := pun_onto_h hg f in
  SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP D f ->
  (* (HG) *)
  (forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j alpha,
       Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
       /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha) ->
  (* (HFG) *)
  (forall r en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens D) r en ->
     exists u1 u2,
       flat_gen o h JT r = Spec.pi_universal.pu_ok u1 /\
       Spec.base_transform.tf_gen_img rowEq f r = Some u2 /\
       picEq IP u1 u2) ->
  (* (HFA) *)
  (forall x att ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks D) (inr (x, att)) ty ->
     exists u1 u2,
       flat_sk o h JT (inr (x, att)) = Spec.pi_universal.pu_ok u1 /\
       Spec.base_transform.tf_sk_img yJEq f (inr (x, att)) = Some u2 /\
       picEq IP u1 u2) ->
  (* (HE): the third clause of pun_hom_valid for h *)
  (forall e,
     In e (Spec.base_instance.inst_eqs JP) ->
     exists a b,
       Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
         GenJ_eq_dec SkJ_eq_dec o h (Spec.base_instance.ieq_lhs e)
         = Spec.pi_universal.pu_ok a /\
       Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
         GenJ_eq_dec SkJ_eq_dec o h (Spec.base_instance.ieq_rhs e)
         = Spec.pi_universal.pu_ok b /\
       Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
         Obj_eq_dec IP a b) ->
  exists h0 f',
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h0
    /\ flatJ IP o JT D h0 = Spec.pi_universal.pu_ok f'
    /\ Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
         Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP D f' f.
Proof.
  intros D h HJ Hf HG HFG HFA HE.
  assert (Hf0 := Hf).
  destruct Hf0 as (Hsrc & Hdst & Hfg & Hfs & _).
  (* Every null of D has an image under h's flat map. *)
  assert (Hsk_ok : forall y ty,
            Spec.base_term_type.maps_to (Spec.base_instance.inst_sks D) y ty ->
            exists u1 u2,
              flat_sk o h JT y = Spec.pi_universal.pu_ok u1 /\
              Spec.base_transform.tf_sk_img yJEq f y = Some u2 /\
              picEq IP u1 u2).
  { intros [s|[x att]] ty Hm.
    - destruct (Hfs (inl s) ty Hm) as (u & Hu & Hsrt).
      exists u, u. split; [|split; [exact Hu|exact (pun_pic_refl IP u _ Hsrt)]].
      cbn [Spec.pi_universal.pu_flat_sk]. unfold h, pun_onto_h.
      cbn [Spec.pi_universal.ph_sks]. rewrite pun_sks_of_lookup, Hu. reflexivity.
    - exact (HFA x att ty Hm). }
  (* pu_flat succeeds. *)
  assert (Hgens : exists gs, Spec.pi_universal.pu_map
            (fun p => Spec.pi_universal.pu_bind (flat_gen o h JT (fst p))
                        (fun u => Spec.pi_universal.pu_ok (fst p, u)))
            (Spec.base_instance.inst_gens D) = Spec.pi_universal.pu_ok gs).
  { apply puo_map_ok. intros [r en] Hin. cbn [fst].
    destruct (Proofs.base_term_type.has_key_lookup rowEq
                (Spec.base_instance.inst_gens D) r (ex_intro _ en Hin)) as [en' Hl].
    apply Proofs.base_term_type.lk_some in Hl.
    destruct (HFG r en' Hl) as (u1 & _ & Hu1 & _).
    rewrite Hu1. exists (r, u1). reflexivity. }
  assert (Hsks : exists ss, Spec.pi_universal.pu_map
            (fun p => Spec.pi_universal.pu_bind (flat_sk o h JT (fst p))
                        (fun u => Spec.pi_universal.pu_ok (fst p, u)))
            (Spec.base_instance.inst_sks D) = Spec.pi_universal.pu_ok ss).
  { apply puo_map_ok. intros [y ty] Hin. cbn [fst].
    destruct (Proofs.base_term_type.has_key_lookup yJEq
                (Spec.base_instance.inst_sks D) y (ex_intro _ ty Hin)) as [ty' Hl].
    apply Proofs.base_term_type.lk_some in Hl.
    destruct (Hsk_ok y ty' Hl) as (u1 & _ & Hu1 & _).
    rewrite Hu1. exists (y, u1). reflexivity. }
  destruct Hgens as (gs & Hgs). destruct Hsks as (ss & Hss).
  set (f' := Spec.base_transform.Build_transform D IP gs ss).
  assert (Hflat : flatJ IP o JT D h = Spec.pi_universal.pu_ok f').
  { unfold Spec.pi_universal.pu_flat. rewrite Hgs. cbn [Spec.pi_universal.pu_bind].
    rewrite Hss. reflexivity. }
  exists h, f'. split; [|split; [exact Hflat|]].
  - (* pun_hom_valid *)
    split; [|split].
    + intros g t Hm. destruct (HG g t Hm) as (j & alpha & H1 & H2).
      exists j, alpha. split; [exact H1|exact H2].
    + intros s ty Hm.
      pose proof (pun_D_inl_maps M dJ fuelJ JP JT JA DJ s ty HJ Hm) as HmD.
      destruct (Hfs (inl s) ty HmD) as (u & Hu & Hsrt).
      exists u. split; [|exact Hsrt].
      unfold h, pun_onto_h. cbn [Spec.pi_universal.ph_sks].
      rewrite pun_sks_of_lookup. exact Hu.
    + exact HE.
  - (* pun_flat_same_tf *)
    split.
    + intros r en Hm.
      destruct (Proofs.pi_universal.pu_flat_gen_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h f' r en Hflat Hm)
        as (w & Hw & Hi).
      destruct (HFG r en Hm) as (u1 & u2 & Hu1 & Hu2 & Heq).
      rewrite Hw in Hu1. injection Hu1 as <-.
      exists w, u2. split; [exact Hi|]. split; [exact Hu2|exact Heq].
    + intros y ty Hm.
      destruct (Proofs.pi_universal.pu_flat_sk_img En1_eq_dec En2_eq_dec Fk2_eq_dec
                  Att2_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JT D h f' y ty Hflat Hm)
        as (w & Hw & Hi).
      destruct (Hsk_ok y ty Hm) as (u1 & u2 & Hu1 & Hu2 & Heq).
      rewrite Hw in Hu1. injection Hu1 as <-.
      exists w, u2. split; [exact Hi|]. split; [exact Hu2|exact Heq].
Qed.


#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.

Local Abbreviation tmJ := (Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
Local Abbreviation mp :=
  (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).

(* Paths of J from a generator of JP: a generator of entity t (first
   entry), or a foreign key of T out of the path's entity. Saturation
   representatives of J are of this form. *)
Inductive pun_path (M : mp) (JP : presJ) : tmJ -> En2 -> Prop :=
| pun_path_gen g t :
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    pun_path M JP (Spec.base_term.t_gen g) t
| pun_path_fk fk u t t' :
    pun_path M JP u t ->
    In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                   (Spec.base_mapping.map_dst M) t) ->
    pun_path M JP (Spec.base_term.t_fk fk u) t'.

(* The generator part of the preimage, chosen so that every generator g
   of J (entity t) goes to a row (t, j) of Pi_M(I) at which INV holds of
   the path g. *)
Lemma pun_choose_hg (o : out) (JP : presJ) (INV : tmJ -> En2 * nat -> Prop) :
  (forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j alpha,
       Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
       /\ INV (Spec.base_term.t_gen g) (t, j)) ->
  exists hg : list (GenJ * (En2 * nat)), forall g t,
    Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
    exists j alpha,
      Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
      /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
      /\ INV (Spec.base_term.t_gen g) (t, j).
Proof.
  intro HB.
  set (Q := fun g (a : En2 * nat) => forall t,
         Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
         fst a = t /\
         (exists alpha, Spec.pi_universal.pu_row En2_eq_dec o a = Some alpha)
         /\ INV (Spec.base_term.t_gen g) a).
  destruct (puo_choose_list GenJ_eq_dec (map fst (Spec.base_instance.inst_gens JP)) Q)
    as (hg & Hhg).
  - intros g Hg. apply in_map_iff in Hg. destruct Hg as ([g0 t0] & E & Hin).
    cbn [fst] in E. subst g0.
    destruct (Proofs.base_term_type.has_key_lookup GenJ_eq_dec
                (Spec.base_instance.inst_gens JP) g (ex_intro _ t0 Hin)) as [t1 Hl].
    apply Proofs.base_term_type.lk_some in Hl.
    destruct (HB g t1 Hl) as (j & alpha & Hr & Hi).
    exists (t1, j). intros t Ht.
    pose proof (Proofs.base_term_type.maps_to_fun _ _ _ _ Hl Ht) as <-.
    split; [reflexivity|]. split; [exists alpha; exact Hr|exact Hi].
  - exists hg. intros g t Ht.
    assert (Hin : In g (map fst (Spec.base_instance.inst_gens JP))).
    { apply in_map_iff. exists (g, t). split; [reflexivity|].
      exact (Proofs.base_term_type.maps_to_in _ _ _ Ht). }
    destruct (Hhg g Hin) as ([t' j] & Hk & HQ).
    destruct (HQ t Ht) as (E & (alpha & Hr) & Hi). cbn [fst] in E. subst t'.
    exists j, alpha. split; [exact Hk|]. split; [exact Hr|exact Hi].
Qed.

(* Evaluating a path of J under h: when every generator's row satisfies
   INV and INV is carried along Pi's foreign-key table, every path
   evaluates to a row satisfying INV. *)
Lemma pun_eval_path M (o : out) (JP : presJ) (h : hom)
    (INV : tmJ -> En2 * nat -> Prop) :
  (forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists a, Spec.base_saturate.key_lookup GenJ_eq_dec g
                 (Spec.pi_universal.ph_gens h) = Some a
               /\ INV (Spec.base_term.t_gen g) a) ->
  (forall fk u t t' a,
     pun_path M JP u t ->
     In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                    (Spec.base_mapping.map_dst M) t) ->
     INV u a ->
     exists l a',
       Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
         a (Spec.pi_inst.po_fks o) = Some l
       /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some a'
       /\ INV (Spec.base_term.t_fk fk u) a') ->
  forall u t, pun_path M JP u t ->
  exists a, Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
              GenJ_eq_dec SkJ_eq_dec o h u
            = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a)
            /\ INV u a.
Proof.
  intros HB HS u t Hp. induction Hp as [g t Hm|fk u t t' Hp IH Hfk].
  - destruct (HB g t Hm) as (a & Ha & Hi). exists a.
    cbn [Spec.pi_universal.pu_eval]. rewrite Ha. split; [reflexivity|exact Hi].
  - destruct IH as (a & Ha & Hi).
    destruct (HS fk u t t' a Hp Hfk Hi) as (l & a' & Hl & Ha' & Hi').
    exists a'. cbn [Spec.pi_universal.pu_eval]. rewrite Ha, Hl, Ha'.
    split; [reflexivity|exact Hi'].
Qed.

(* Claim (4) for f, from an invariant INV of (path of J, row of Pi_M(I))
   pairs:
     (HB)  every generator g of J (entity t) has a row (t, j) of Pi_M(I)
           with INV (g) (t, j);
     (HS)  INV is carried along Pi's foreign-key table, which has the
           foreign keys of T out of the path's entity;
     (HRG) every generator (s, x) of Delta_M(J): x's representative is
           a path, and at any h and any row a with INV (repr x) a that
           h sends x to, h^b's image of (s, x) is found and pic_eq to
           f's;
     (HRA) the same for the nulls x.att of Delta_M(J);
     (HE)  for every generator part hg with (HG), J's equations hold
           under pun_onto_h hg f. *)
Theorem pun_onto_from_inv M (dJ : decJ) fuelJ (IP : presI) (o : out)
    (JP : presJ) (JT : tabJ) JA DJ (f : TFD) (INV : tmJ -> En2 * nat -> Prop) :
  let D := Spec.delta_inst.dlo_pres DJ in
  SETJ M dJ fuelJ JP JT JA DJ ->
  Spec.pi_universal_nodup.pun_flat_valid_tf java_tys obj_test V_eq_dec Ty_eq_dec
    Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
    Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP D f ->
  (* (HB) *)
  (forall g t,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
     exists j alpha,
       Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha
       /\ INV (Spec.base_term.t_gen g) (t, j)) ->
  (* (HS) *)
  (forall fk u t t' a,
     pun_path M JP u t ->
     In (fk, t') (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
                    (Spec.base_mapping.map_dst M) t) ->
     INV u a ->
     exists l a',
       Spec.base_saturate.key_lookup (Spec.pi_universal.pu_key_eq_dec En2_eq_dec)
         a (Spec.pi_inst.po_fks o) = Some l
       /\ Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some a'
       /\ INV (Spec.base_term.t_fk fk u) a') ->
  (* (HRG) *)
  (forall r en,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_gens D) r en ->
     exists u t,
       Spec.base_saturate.sat_repr JT (snd r) = Some u /\ pun_path M JP u t /\
       forall (h' : hom) a,
         INV u a ->
         Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o h' JT (snd r) = Spec.pi_universal.pu_ok a ->
         exists u1 u2,
           flat_gen o h' JT r = Spec.pi_universal.pu_ok u1 /\
           Spec.base_transform.tf_gen_img rowEq f r = Some u2 /\
           picEq IP u1 u2) ->
  (* (HRA) *)
  (forall x att ty,
     Spec.base_term_type.maps_to (Spec.base_instance.inst_sks D) (inr (x, att)) ty ->
     exists u t,
       Spec.base_saturate.sat_repr JT x = Some u /\ pun_path M JP u t /\
       forall (h' : hom) a,
         INV u a ->
         Spec.pi_universal.pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o h' JT x = Spec.pi_universal.pu_ok a ->
         exists u1 u2,
           flat_sk o h' JT (inr (x, att)) = Spec.pi_universal.pu_ok u1 /\
           Spec.base_transform.tf_sk_img yJEq f (inr (x, att)) = Some u2 /\
           picEq IP u1 u2) ->
  (* (HE) *)
  (forall hg : list (GenJ * (En2 * nat)),
     (forall g t,
        Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
        exists j alpha,
          Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
          /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha) ->
     forall e,
       In e (Spec.base_instance.inst_eqs JP) ->
       exists a b,
         Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o (pun_onto_h hg f) (Spec.base_instance.ieq_lhs e)
           = Spec.pi_universal.pu_ok a /\
         Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
           GenJ_eq_dec SkJ_eq_dec o (pun_onto_h hg f) (Spec.base_instance.ieq_rhs e)
           = Spec.pi_universal.pu_ok b /\
         Spec.pi_universal_nodup.pun_val_same java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec
           Obj_eq_dec IP a b) ->
  exists h0 f',
    Spec.pi_universal_nodup.pun_hom_valid java_tys obj_test V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec GenJ_eq_dec SkJ_eq_dec IP o JP h0
    /\ flatJ IP o JT D h0 = Spec.pi_universal.pu_ok f'
    /\ Spec.pi_universal_nodup.pun_flat_same_tf java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec Att2_eq_dec Gen_eq_dec
         Sk_eq_dec SkJ_eq_dec Obj_eq_dec IP D f' f.
Proof.
  intros D HJ Hf HB HS HRG HRA HE.
  destruct (pun_choose_hg o JP INV HB) as (hg & Hhg).
  set (h := pun_onto_h hg f).
  assert (HG : forall g t,
            Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
            exists j alpha,
              Spec.base_saturate.key_lookup GenJ_eq_dec g hg = Some (t, j)
              /\ Spec.pi_universal.pu_row En2_eq_dec o (t, j) = Some alpha).
  { intros g t Ht. destruct (Hhg g t Ht) as (j & alpha & H1 & H2 & _).
    exists j, alpha. split; assumption. }
  assert (HP : forall u t, pun_path M JP u t ->
            exists a, Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
                        GenJ_eq_dec SkJ_eq_dec o h u
                      = Spec.pi_universal.pu_ok (Spec.pi_universal.pv_row a)
                      /\ INV u a).
  { apply pun_eval_path; [|exact HS].
    intros g t Ht. destruct (Hhg g t Ht) as (j & alpha & H1 & _ & H3).
    exists (t, j). unfold h, pun_onto_h. cbn [Spec.pi_universal.ph_gens].
    split; [exact H1|exact H3]. }
  apply (pun_onto_from_eqs M dJ fuelJ IP o JP JT JA DJ hg f HJ Hf HG).
  - intros r en Hm. destruct (HRG r en Hm) as (u & t & Hr & Hp & Hm').
    destruct (HP u t Hp) as (a & Ha & Hi).
    apply (Hm' h a Hi). unfold Spec.pi_universal.pu_eval_row.
    rewrite Hr, Ha. reflexivity.
  - intros x att ty Hm. destruct (HRA x att ty Hm) as (u & t & Hr & Hp & Hm').
    destruct (HP u t Hp) as (a & Ha & Hi).
    apply (Hm' h a Hi). unfold Spec.pi_universal.pu_eval_row.
    rewrite Hr, Ha. reflexivity.
  - exact (HE hg HG).
Qed.

End Onto.

Print Assumptions pun_onto_from_eqs.
Print Assumptions pun_onto_from_inv.
