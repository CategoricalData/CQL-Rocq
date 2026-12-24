(* Helper lemmas for the examples of piece sd-valid.
   Not an example by itself. Nothing here is used by the spec.

   1. respects_by_auto: a computed boolean (for every equation of the
      transform's source, both sides translate, `auto` built on the
      target's collage answers "equal", and both translations have one
      sort there) implies tf_respects_eqs with pres_provable of the
      target. Soundness comes from Proofs.base_decide_auto
      (auto_decider_right_proof); this lets an example PROVE conclusion
      (1) of sd_unit_valid / sd_counit_valid on one concrete run.
   2. auto_sdv_right: `auto` meets sdv_decider_right (from the same
      proof), so the decider hypotheses are satisfiable.
   3. yes_meets_dp_hyp: the decider that answers "equal" to everything
      meets the dp hypothesis of conclusion (2) on every presentation. *)

From Stdlib Require Import List String Bool.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_decide_auto
  Spec.base_instance Spec.base_collage Spec.base_transform
  Spec.base_transform_check Spec.base_decide_sound Spec.base_saturate_correct
  Spec.sd_valid Proofs.base_decide_auto.
Import ListNotations.

Set Warnings "-register-all".

Section Resp.
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj : Type.
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  Local Abbreviation dtm := (term V Ty Sym Fk Att Gen2 Sk2 Obj).

  Definition srt_eqb (a b : option (Ty + En)) : bool :=
    match a, b with
    | Some (inl x), Some (inl y) => if Ty_eq_dec x y then true else false
    | Some (inr x), Some (inr y) => if En_eq_dec x y then true else false
    | _, _ => false
    end.

  Lemma srt_eqb_some : forall a b, srt_eqb a b = true -> exists s, a = Some s /\ b = Some s.
  Proof.
    intros [[x|x]|] [[y|y]|]; simpl; try discriminate;
      try (destruct (Ty_eq_dec x y); [subst; eauto | discriminate]);
      try (destruct (En_eq_dec x y); [subst; eauto | discriminate]).
  Qed.

  (* The boolean, for a transform T and a target presentation P. *)
  Definition resp_auto_b (fuel : nat)
      (P : inst_pres V Ty En Sym Fk Att Gen2 Sk2 Obj)
      (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj) : bool :=
    let th := col_to_kb (inst_collage P) in
    match auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec fuel th with
    | built_refused _ => false
    | built_ok q =>
        forallb (fun e =>
          match tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_lhs e),
                tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_rhs e) with
          | inl l, inl r =>
              match q [] l r with
              | d_equal =>
                  srt_eqb
                    (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th [] l)
                    (sort_of V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                       Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec th [] r)
              | _ => false
              end
          | _, _ => false
          end) (inst_eqs (tf_src T))
    end.

  Lemma respects_by_auto : forall fuel P T,
    resp_auto_b fuel P T = true ->
    tf_respects_eqs Gen1_eq_dec Sk1_eq_dec
      (pres_provable V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
         Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec P) T.
  Proof.
    intros fuel P T H e Hin.
    unfold resp_auto_b in H.
    destruct (auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec fuel
                (col_to_kb (inst_collage P))) as [q|why] eqn:Hb; [|discriminate].
    rewrite forallb_forall in H. specialize (H e Hin).
    destruct (tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_lhs e)) as [l|] eqn:Hl; [|discriminate].
    destruct (tfc_trans Gen1_eq_dec Sk1_eq_dec T (ieq_rhs e)) as [r|] eqn:Hr; [|discriminate].
    destruct (q [] l r) eqn:Hq; try discriminate.
    apply srt_eqb_some in H. destruct H as [s [Hsl Hsr]].
    exists l, r. split; [split; assumption|].
    pose proof (auto_decider_right_proof V Ty En Sym Fk Att Gen2 Sk2 Obj
                  V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
                  Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En_eq_dec fuel
                  (col_to_kb (inst_collage P)) q Hb) as Hright.
    unfold pres_provable, col_theory.
    apply (proj1 (Hright [] l r (conj (fun x s' (Hin' : In (x, s') []) => match Hin' with end)
                                      (ex_intro _ s (conj Hsl Hsr))))).
    exact Hq.
  Qed.

End Resp.

Arguments srt_eqb {Ty En} Ty_eq_dec En_eq_dec a b.
Arguments resp_auto_b {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
  Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec fuel P T.
Arguments respects_by_auto {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj}
  V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
  Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec fuel P T _.

(* 2. `auto` meets the decider hypothesis of sd_valid. *)
Lemma auto_sdv_right :
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type)
         V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
         Sk_eq_dec Obj_eq_dec En_eq_dec,
  @sdv_decider_right V Ty En Sym Fk Att Gen Sk Obj
    V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
    Sk_eq_dec Obj_eq_dec En_eq_dec
    (fun fuel Z => auto_decider V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec
                     Att_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En_eq_dec
                     fuel (col_to_kb Z)).
Proof.
  intros. intros fuel Z q H.
  exact (auto_decider_right_proof V Ty En Sym Fk Att Gen Sk Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen_eq_dec
           Sk_eq_dec Obj_eq_dec En_eq_dec fuel (col_to_kb Z) q H).
Qed.

(* 3. The "always equal" target decider meets the dp hypothesis. *)
Lemma yes_meets_dp_hyp :
  forall (V Ty En Sym Fk Att Gen Sk Obj : Type) (R : term V Ty Sym Fk Att Gen Sk Obj -> term V Ty Sym Fk Att Gen Sk Obj -> Prop),
  forall l r, R l r ->
    tfc_ask (En := En) (built_ok (fun _ _ _ => d_equal)) l r = d_equal.
Proof. reflexivity. Qed.

(* 4. Printing a tf_check result (constructor names; the generator or
   null named, through the given printers). *)
From CqlCoq Require Import Spec.base_transform_shape.
Open Scope string_scope.

Definition tfk_str {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type}
    (sg : Gen1 -> string) (ss : Sk1 -> string)
    (r : tf_check_result V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls) : string :=
  match r with
  | tfk_eqs tfc_ok => "tfk_eqs tfc_ok"
  | tfk_eqs tfc_types_only => "tfk_eqs tfc_types_only"
  | tfk_eqs (tfc_bad err) =>
      "tfk_eqs tfc_bad " ++
      match err with
      | tce_trans _ _ _ => "tce_trans"
      | tce_dst_type _ _ _ _ => "tce_dst_type"
      | tce_two_types _ _ _ => "tce_two_types"
      | tce_src_type _ _ _ _ => "tce_src_type"
      | tce_source_types _ _ _ => "tce_source_types"
      | tce_source_target _ _ _ => "tce_source_target"
      | tce_not_provable _ _ _ => "tce_not_provable"
      | tce_undecided _ _ _ _ => "tce_undecided"
      end
  | tfk_shape_bad err =>
      "tfk_shape_bad " ++
      match err with
      | tse_gen_two_images g _ _ => "tse_gen_two_images " ++ sg g
      | tse_sk_two_images s _ _ => "tse_sk_two_images " ++ ss s
      | tse_schemas_differ => "tse_schemas_differ"
      | tse_gen_not_source g => "tse_gen_not_source " ++ sg g
      | tse_gen_image_fault g _ _ => "tse_gen_image_fault " ++ sg g
      | tse_gen_image_sort g _ _ => "tse_gen_image_sort " ++ sg g
      | tse_sk_not_source s => "tse_sk_not_source " ++ ss s
      | tse_sk_image_fault s _ _ => "tse_sk_image_fault " ++ ss s
      | tse_sk_image_sort s _ _ => "tse_sk_image_sort " ++ ss s
      | tse_gen_no_image g => "tse_gen_no_image " ++ sg g
      | tse_sk_no_image s => "tse_sk_no_image " ++ ss s
      end
  end.
