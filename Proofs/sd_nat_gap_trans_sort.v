(* Proof of gap G6 of piece sd-natural (statement: Proofs/sd_gaps.v,
   sdg_trans_sort): a valid transform over one schema keeps sorts.
   Route: sdn_tf_valid gives prov-eq-transform-cong's ptc_valid; that
   file's valid_trhyp and transport (term induction over kb_sort, with the
   external-value case carried by the transform's respect of the source
   equations) then give the sort of the image. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type
  Spec.base_instance Spec.base_collage Spec.base_decide_sound
  Spec.base_transform Spec.base_transform_check Spec.base_saturate_correct
  Spec.base_transform_id_comp Spec.prov_eq_transform_cong Spec.sd_natural.
From CqlCoq Require Import Proofs.base_term_type Proofs.prov_eq_transform_cong
  Proofs.sd_gaps.

Set Warnings "-register-all".

Lemma sdng6_valid_ptc
    (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type)
    (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
    (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
    (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
    (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
    (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
    (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
    (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
    (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
    (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
    (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
    (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
    (t : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) :
  sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec t ->
  ptc_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
    Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec t.
Proof.
  intros [[Htg Hts] [_ [Hg [Hs Hr]]]].
  split; [|split; [|exact Hr]].
  - intros g en Hm.
    destruct (Htg g (maps_to_has_key _ _ _ Hm)) as [v Hv].
    exists v. split; [exact Hv|]. exact (Hg g en v Hm Hv).
  - intros s ty Hm.
    destruct (Hts s (maps_to_has_key _ _ _ Hm)) as [v Hv].
    exists v. split; [exact Hv|]. exact (Hs s ty v Hm Hv).
Qed.

Lemma sdg_trans_sort_proof : Proofs.sd_gaps.sdg_trans_sort.
Proof.
  intros V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj V_eq_dec Ty_eq_dec
    Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
    Sk2_eq_dec Obj_eq_dec En_eq_dec t a b srt Hsch Hval Hs Hb.
  pose proof (sdng6_valid_ptc V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
    Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec t Hval) as Hp.
  pose proof (valid_trhyp t Hsch Hp) as Htr.
  destruct (transport t _ _ Htr a [] srt Hs) as [u [Hu Ku]].
  rewrite Hb in Hu. injection Hu as <-. exact Ku.
Qed.
