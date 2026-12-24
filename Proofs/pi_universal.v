(* Proofs for piece pi-universal. Statement: Spec/pi_universal.v.
   pi_universal itself is not proved in this folder; there is no
   `pi_universal_proof`. Proofs/pi_universal_nodup.v proves the variant
   Spec.pi_universal_nodup.

   Injectivity, argued on paper:
   pi_inst lists values with pi_add_to / pi_seen, which drops a value the
   decider says equals one already listed, so with pu_decider_right the
   listed values of a type are pairwise provably distinct; so two Pi rows
   with different (pe_assign, pe_nulls) differ in some generator's image
   or some null's value up to provable equality in I.  Not formalised.
   The hard part is onto: pi_inst.v has no proposition saying its row
   search is complete (only pass_check / gens_are_rows / distinct), so
   completeness of pi_candidates must be proved from scratch.

   Plumbing lemmas below, all closed with Qed and closed
   under the global context: pu_term_ind, pu_bind_ok_inv,
   pu_map_ok_forall2, assoc_lookup_forall2_maps_to, pu_flat_ok_inv,
   pu_flat_gen_img, pu_flat_sk_img, pu_eval_ext, pu_tm_on,
   pu_eval_ext_on, pu_eval_row_ext_on, pu_flat_gen_ext_on,
   pu_flat_sk_att_ext_on.  No counterexample found (paper check of the
   empty-preimage entity, free nulls, fixed nulls, declared values).
   What a full proof would still need:
   (a) saturation of J: every sat_repr of JT has only generators of JP
       and no labelled nulls (gives claim (2) on gens with the _ext_on
       lemmas, once reflexivity has a sort, see (b));
   (b) sorts: a Pi row's generator images (I reprs) and po_atts values
       have the expected sort under pu_sortI (needed by pv_refl, and by
       claim (1)); pi_rows_pass_check_proof gives the check passed;
   (c) evaluation soundness: provably equal terms of J evaluate under a
       valid h to the same row / provably equal values (needs po_fks to
       respect T's path equations: rows are unique, so the precomposed
       row found by pi_fk_one is determined);
   (d) completeness of the row search (onto): every transform
       Delta_M(y t) -> I is provably equal to a kept candidate: rows of I
       cover every entity term (saturation completeness), listed values
       cover every closed term of a type (pi_values closure, uses
       pu_enum_complete), fixed nulls agree (delta provability), and
       pi_keep keeps it (pu_decider_right with js = all values needed);
   (e) injectivity from pi_rows_distinct_proof plus (c) and the
       pairwise decider-distinct listed values;
   (f) pu_natural_J from (c) and delta_trans's images. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_transform_check
  Spec.base_term_type Spec.delta_inst Spec.delta_trans Spec.pi_inst
  Spec.pi_universal.
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* Induction on terms with a hypothesis for each argument of t_sym.    *)
(* ------------------------------------------------------------------ *)

Definition pu_term_ind {V Ty Sym Fk Att Gen Sk Obj : Type}
    (P : term V Ty Sym Fk Att Gen Sk Obj -> Prop)
    (Hv : forall x, P (t_var _ _ _ _ _ _ _ _ x))
    (Hs : forall f args, Forall P args -> P (t_sym _ _ _ _ _ _ _ _ f args))
    (Ha : forall a u, P u -> P (t_att _ _ _ _ _ _ _ _ a u))
    (Hf : forall k u, P u -> P (t_fk _ _ _ _ _ _ _ _ k u))
    (Hg : forall g, P (t_gen _ _ _ _ _ _ _ _ g))
    (Hk : forall s, P (t_sk _ _ _ _ _ _ _ _ s))
    (Ho : forall o ty, P (t_obj _ _ _ _ _ _ _ _ o ty))
    : forall t, P t :=
  fix go (t : term V Ty Sym Fk Att Gen Sk Obj) : P t :=
    match t with
    | t_var _ _ _ _ _ _ _ _ x => Hv x
    | t_sym _ _ _ _ _ _ _ _ f args =>
        Hs f args ((fix gol (l : list (term V Ty Sym Fk Att Gen Sk Obj))
                      : Forall P l :=
                      match l with
                      | [] => Forall_nil P
                      | u :: l' => Forall_cons u (go u) (gol l')
                      end) args)
    | t_att _ _ _ _ _ _ _ _ a u => Ha a u (go u)
    | t_fk _ _ _ _ _ _ _ _ k u => Hf k u (go u)
    | t_gen _ _ _ _ _ _ _ _ g => Hg g
    | t_sk _ _ _ _ _ _ _ _ s => Hk s
    | t_obj _ _ _ _ _ _ _ _ o ty => Ho o ty
    end.

(* ------------------------------------------------------------------ *)
(* Binds and maps that end in pu_ok.                                   *)
(* ------------------------------------------------------------------ *)

Lemma pu_bind_ok_inv {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A B : Type}
  (r : pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A)
  (f : A -> pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj B) (b : B) :
  pu_bind r f = pu_ok b -> exists a, r = pu_ok a /\ f a = pu_ok b.
Proof.
  unfold pu_bind. destruct r as [a|w]; intro H.
  - exists a. split; [reflexivity|exact H].
  - discriminate H.
Qed.

Lemma pu_map_ok_forall2 {V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj A B : Type}
  (f : A -> pu_run V Ty Sym En1 En2 Fk2 Att2 GenJ SkJ Obj B)
  (l : list A) (bs : list B) :
  pu_map f l = pu_ok bs -> Forall2 (fun a b => f a = pu_ok b) l bs.
Proof.
  revert bs. induction l as [|a l IH]; intros bs H; cbn [pu_map] in H.
  - inversion H; subst. constructor.
  - apply pu_bind_ok_inv in H. destruct H as (b & Hb & H).
    apply pu_bind_ok_inv in H. destruct H as (bs' & Hbs & H).
    inversion H; subst. constructor; [exact Hb|exact (IH bs' Hbs)].
Qed.

(* A list l' built entry by entry from l, keeping each key: the first
   entry of l for k gives the first entry of l' for k. *)
Lemma assoc_lookup_forall2_maps_to {K X Y : Type}
  (dec : forall x y : K, {x = y} + {x <> y})
  (R : K * X -> Y -> Prop) (l : list (K * X)) (l' : list (K * Y)) k v :
  Forall2 (fun p q => fst q = fst p /\ R p (snd q)) l l' ->
  maps_to l k v ->
  exists w, assoc_lookup dec k l' = Some w /\ R (k, v) w.
Proof.
  intros HF (l1 & l2 & -> & Hno). revert l' HF.
  induction l1 as [|[k1 x1] l1 IH]; intros l' HF; cbn in HF.
  - inversion HF as [|p q l0 l0' [Hk HR] HF' E1 E2]; subst.
    destruct q as [kq w]. cbn in Hk, HR |- *. subst kq.
    destruct (dec k k) as [_|n]; [|contradiction n; reflexivity].
    exists w. split; [reflexivity|exact HR].
  - inversion HF as [|p q l0 l0' [Hk HR] HF' E1 E2]; subst.
    destruct q as [kq w]. cbn in Hk |- *. subst kq.
    destruct (dec k k1) as [e|n].
    + subst k1. exfalso. apply (Hno x1). left. reflexivity.
    + apply IH; [|exact HF'].
      intros v' Hin. apply (Hno v'). right. exact Hin.
Qed.

(* ------------------------------------------------------------------ *)
(* Reading h^b off pu_flat.                                            *)
(* ------------------------------------------------------------------ *)

Section Flat.

  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj : Type}.

  Variable En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y}.
  Variable En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y}.
  Variable Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y}.
  Variable Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y}.
  Variable GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y}.
  Variable SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y}.

  Local Abbreviation tmI := (term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tmJ := (term V Ty Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation hom := (pu_hom En2 GenJ SkJ tmI).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation yJ := (Spec.base_talg.talg_gen SkJ Att2).
  Local Abbreviation presD :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row yJ Obj).
  Local Abbreviation TFD :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yJ Gen Sk Obj).

  Lemma pu_flat_ok_inv (IP : presI) (o : out) (JT : tabJ) (D : presD) (h : hom)
      (f : TFD) :
    pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      IP o JT D h = pu_ok f ->
    Spec.base_transform.tf_src f = D /\ Spec.base_transform.tf_dst f = IP /\
    Forall2 (fun p q => fst q = fst p /\
               pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
                 GenJ_eq_dec SkJ_eq_dec o h JT (fst p) = pu_ok (snd q))
      (Spec.base_instance.inst_gens D) (Spec.base_transform.tf_gens f) /\
    Forall2 (fun p q => fst q = fst p /\
               pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
                 SkJ_eq_dec o h JT (fst p) = pu_ok (snd q))
      (Spec.base_instance.inst_sks D) (Spec.base_transform.tf_sks f).
  Proof.
    unfold pu_flat. intro H.
    apply pu_bind_ok_inv in H. destruct H as (gens & Hg & H).
    apply pu_bind_ok_inv in H. destruct H as (sks & Hs & H).
    inversion H; subst f. cbn. split; [reflexivity|]. split; [reflexivity|].
    split.
    - apply pu_map_ok_forall2 in Hg.
      eapply Forall2_impl; [|exact Hg]. intros p q Hpq.
      apply pu_bind_ok_inv in Hpq. destruct Hpq as (u & Hu & E).
      inversion E; subst q. cbn. split; [reflexivity|exact Hu].
    - apply pu_map_ok_forall2 in Hs.
      eapply Forall2_impl; [|exact Hs]. intros p q Hpq.
      apply pu_bind_ok_inv in Hpq. destruct Hpq as (u & Hu & E).
      inversion E; subst q. cbn. split; [reflexivity|exact Hu].
  Qed.

  (* Every generator r of D (its first entry) has an image under h^b, and
     it is pu_flat_gen's answer at r. *)
  Lemma pu_flat_gen_img (IP : presI) (o : out) (JT : tabJ) (D : presD) (h : hom)
      (f : TFD) r en :
    pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      IP o JT D h = pu_ok f ->
    maps_to (Spec.base_instance.inst_gens D) r en ->
    exists u,
      pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec o h JT r = pu_ok u /\
      Spec.base_transform.tf_gen_img (pu_row_eq_dec En1_eq_dec) f r = Some u.
  Proof.
    intros H Hm. destruct (pu_flat_ok_inv IP o JT D h f H) as (_ & _ & Hg & _).
    destruct (assoc_lookup_forall2_maps_to (pu_row_eq_dec En1_eq_dec)
                (fun p w => pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec
                   Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h JT (fst p) = pu_ok w)
                _ _ r en Hg Hm)
      as (w & Hw & Hr).
    exists w. split; [exact Hr|exact Hw].
  Qed.

  (* Every labelled null y of D (its first entry) has an image under
     h^b, and it is pu_flat_sk's answer at y. *)
  Lemma pu_flat_sk_img (IP : presI) (o : out) (JT : tabJ) (D : presD) (h : hom)
      (f : TFD) y ty :
    pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      IP o JT D h = pu_ok f ->
    maps_to (Spec.base_instance.inst_sks D) y ty ->
    exists u,
      pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
        o h JT y = pu_ok u /\
      Spec.base_transform.tf_sk_img (pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec) f y
        = Some u.
  Proof.
    intros H Hm. destruct (pu_flat_ok_inv IP o JT D h f H) as (_ & _ & _ & Hs).
    destruct (assoc_lookup_forall2_maps_to (pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec)
                (fun p w => pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec
                   GenJ_eq_dec SkJ_eq_dec o h JT (fst p) = pu_ok w)
                _ _ y ty Hs Hm)
      as (w & Hw & Hr).
    exists w. split; [exact Hr|exact Hw].
  Qed.

  (* ---------------------------------------------------------------- *)
  (* The value of a term depends on h only through h's lookups.        *)
  (* ---------------------------------------------------------------- *)

  Lemma pu_eval_ext (o : out) (h1 h2 : hom) :
    (forall g, Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h1)
               = Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h2)) ->
    (forall s, Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h1)
               = Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h2)) ->
    forall t : tmJ,
      pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h1 t
      = pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h2 t.
  Proof.
    intros HG HS t.
    induction t as [x|f args IH|a u IH|k u IH|g|s|c ty] using pu_term_ind;
      cbn [pu_eval].
    - reflexivity.
    - match goal with
      | |- match ?A with _ => _ end = match ?B with _ => _ end =>
          assert (E : A = B); [|rewrite E; reflexivity]
      end.
      induction IH as [|u l Hu Hl IHl]; [reflexivity|].
      cbn. rewrite Hu.
      destruct (pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  o h2 u) as [[r|w]|w]; try reflexivity.
      rewrite IHl. reflexivity.
    - rewrite IH. reflexivity.
    - rewrite IH. reflexivity.
    - rewrite HG. reflexivity.
    - rewrite HS. reflexivity.
    - reflexivity.
  Qed.

  (* Every generator of t satisfies PG and every labelled null of t
     satisfies PS. *)
  Fixpoint pu_tm_on (PG : GenJ -> Prop) (PS : SkJ -> Prop) (t : tmJ) : Prop :=
    match t with
    | t_gen _ _ _ _ _ _ _ _ g => PG g
    | t_sk _ _ _ _ _ _ _ _ s => PS s
    | t_att _ _ _ _ _ _ _ _ _ u => pu_tm_on PG PS u
    | t_fk _ _ _ _ _ _ _ _ _ u => pu_tm_on PG PS u
    | t_sym _ _ _ _ _ _ _ _ _ args =>
        (fix go (l : list tmJ) : Prop :=
           match l with
           | [] => True
           | u :: l' => pu_tm_on PG PS u /\ go l'
           end) args
    | _ => True
    end.

  (* The value of t depends only on h's lookups at the generators and
     labelled nulls of t. *)
  Lemma pu_eval_ext_on (o : out) (h1 h2 : hom) (PG : GenJ -> Prop)
      (PS : SkJ -> Prop) :
    (forall g, PG g ->
       Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h1)
       = Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h2)) ->
    (forall s, PS s ->
       Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h1)
       = Spec.base_saturate.key_lookup SkJ_eq_dec s (ph_sks h2)) ->
    forall t : tmJ, pu_tm_on PG PS t ->
      pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h1 t
      = pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h2 t.
  Proof.
    intros HG HS t.
    induction t as [x|f args IH|a u IH|k u IH|g|s|c ty] using pu_term_ind;
      intro Hon; cbn [pu_eval]; cbn [pu_tm_on] in Hon.
    - reflexivity.
    - match goal with
      | |- match ?A with _ => _ end = match ?B with _ => _ end =>
          assert (E : A = B); [|rewrite E; reflexivity]
      end.
      induction IH as [|u l Hu Hl IHl]; [reflexivity|].
      destruct Hon as [Hu0 Hl0].
      cbn. rewrite (Hu Hu0).
      destruct (pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
                  o h2 u) as [[r|w]|w]; try reflexivity.
      rewrite (IHl Hl0). reflexivity.
    - rewrite (IH Hon). reflexivity.
    - rewrite (IH Hon). reflexivity.
    - rewrite (HG g Hon). reflexivity.
    - rewrite (HS s Hon). reflexivity.
    - reflexivity.
  Qed.

  (* Hence the row of a row x of J, and h^b's images, depend only on
     h's lookups at the generators of x's representative (no labelled
     null needed when the representative has none). *)
  Lemma pu_eval_row_ext_on (o : out) (h1 h2 : hom) (JT : tabJ) (x : nat)
      (PG : GenJ -> Prop) :
    (forall g, PG g ->
       Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h1)
       = Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h2)) ->
    (forall u, Spec.base_saturate.sat_repr JT x = Some u ->
       pu_tm_on PG (fun _ => False) u) ->
    pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h1 JT x
    = pu_eval_row En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec o h2 JT x.
  Proof.
    intros HG Hr. unfold pu_eval_row.
    destruct (Spec.base_saturate.sat_repr JT x) as [u|] eqn:E; [|reflexivity].
    rewrite (pu_eval_ext_on o h1 h2 PG (fun _ => False) HG
               (fun s F => False_ind _ F) u (Hr u eq_refl)).
    reflexivity.
  Qed.

  Lemma pu_flat_gen_ext_on (o : out) (h1 h2 : hom) (JT : tabJ) (r : row)
      (PG : GenJ -> Prop) :
    (forall g, PG g ->
       Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h1)
       = Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h2)) ->
    (forall u, Spec.base_saturate.sat_repr JT (snd r) = Some u ->
       pu_tm_on PG (fun _ => False) u) ->
    pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec o h1 JT r
    = pu_flat_gen En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec o h2 JT r.
  Proof.
    intros HG Hr. unfold pu_flat_gen.
    rewrite (pu_eval_row_ext_on o h1 h2 JT (snd r) PG HG Hr). reflexivity.
  Qed.

  (* At a value x.att of D, h^b depends only on the row h sends x to. *)
  Lemma pu_flat_sk_att_ext_on (o : out) (h1 h2 : hom) (JT : tabJ) (x : nat)
      (att : Att2) (PG : GenJ -> Prop) :
    (forall g, PG g ->
       Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h1)
       = Spec.base_saturate.key_lookup GenJ_eq_dec g (ph_gens h2)) ->
    (forall u, Spec.base_saturate.sat_repr JT x = Some u ->
       pu_tm_on PG (fun _ => False) u) ->
    pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      o h1 JT (inr (x, att))
    = pu_flat_sk En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec
      o h2 JT (inr (x, att)).
  Proof.
    intros HG Hr. cbn [pu_flat_sk].
    rewrite (pu_eval_row_ext_on o h1 h2 JT x PG HG Hr). reflexivity.
  Qed.

End Flat.

Check pi_universal.
