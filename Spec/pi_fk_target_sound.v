(* Piece pi-fk-target-sound: the row pi_inst's foreign-key search finds
   agrees with the precomposed row.
   In pi_inst.v a row (t, j) of Pi_M(I) is a transform
   alpha: Delta_M(y(t)) -> I, and a foreign key fk: t -> t' of T acts
   by precomposition with Delta_M(y(fk)): Delta_M(y(t')) -> Delta_M(y(t))
   (paper Prop. 7.3 with Lemma lambdaofcompanionconjoint; Lean piE_map).
   pi_inst.v does not build the precomposed transform as a row: pi_fk_one
   computes its generator assignment and the images of the free nulls of
   Delta_M(y(t')), then takes the first row of t' with that assignment
   whose free-null images I's decider says are equal to those images.
   po_fks records the answer. This file states what that answer is:
   when po_fks gives, at row (t, j) (transform alpha) and foreign key
   fk, the row (t', j') (transform beta), then
     - fk goes from t to t' in T;
     - beta's assignment is alpha's assignment precomposed with
       Delta_M(y(fk)): the generator (en, x') of Delta_M(y(t')) goes to
       alpha's row for (en, x), x the row of y(t) that y(fk) sends x'
       to (pi_inst.v's pi_fk_row);
     - for each free null x'.att of Delta_M(y(t')) (plan entry None),
       I's decider as pi_inst built it (dI on I's collage with the
       declared external values po_declared o) answers d_equal when
       asked whether beta's image of x'.att equals alpha's image of x.att;
     - beta's transform is the one pi_inst.v builds from that assignment:
       generator images the representatives of the assigned rows, and the
       labelled-null images pi_apply_plan gives (a free null its chosen
       listed value, whose position pe_nulls records; a null the plan
       fixes to a term u the image of u under the transform built so far).
   Not claimed here: that a plan-fixed null's image is provably equal to
   alpha's image of the null it is sent to (that needs the plan's
   equations to be provable in Delta_M(y(t'))'s presentation); that the
   decider's d_equal answers are provable equalities; that the row found
   is the only match.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_transform Spec.base_term_type Spec.delta_inst
  Spec.pi_inst.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* For an answer o of pi_inst, the row (t, j) (part P, transform alpha;
   parts read by first match on their entity, rows counted from 0) and a
   foreign key fk at which po_fks (read by first match) gives the row
   (t', j'):
     (1) fk is a foreign key of T from t to t' (fks_from);
     (2) the part P' of t' (first match) has a row beta at j', and
         (a) beta's assignment lists the generators of Delta_M(y(t')) in
             order, each (en, x') with alpha's row for (en, x), where
             pi_fk_row gives x for x';
         (b) for each free null x'.att of P''s plan, with x as in (a),
             alpha has an image v of x.att, beta has an image w of x'.att,
             and I's decider dp (as pi_inst built it) answers d_equal to
             the question w = v (empty context; the order pi_nulls_agree
             asks it in);
         (c) beta's transform is pi_inst's candidate for its assignment
             and some choice ch of listed values for the free nulls:
             generator images by pi_gen_imgs, labelled-null images by
             pi_apply_plan along P''s plan, and beta's pe_nulls are the
             positions of ch.
   IT names I's saturated tables, from which pi_inst read the rows. *)
Definition pi_fk_target_sound : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (cls_enum : Cls -> option (list Obj))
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
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (IT : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (t : En2) (j : nat)
         (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (alpha : Spec.pi_inst.pi_elem V Ty Sym En1 Fk1 Att1 Att2 Gen Sk Obj)
         (l : list (Fk2 * (En2 * nat)))
         (fk : Fk2) (t' : En2) (j' : nat),
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen_eq_dec dI fuel IP
      = Spec.base_saturate.run_ok IT ->
    Spec.pi_inst.pi_inst java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec dI dY fuel size M IP
      = Spec.pi_inst.pi_ok o ->
    Spec.base_saturate.key_lookup En2_eq_dec t
      (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))
      = Some P ->
    nth_error (Spec.pi_inst.pp_elems P) j = Some alpha ->
    Spec.base_saturate.key_lookup (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
      (t, j) (Spec.pi_inst.po_fks o) = Some l ->
    Spec.base_saturate.key_lookup Fk2_eq_dec fk l = Some (t', j') ->
    let dp := dI fuel (Spec.pi_inst.pi_dec_collage IP (Spec.pi_inst.po_declared o)) in
    let fkrow := Spec.pi_inst.pi_fk_row V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                   Gen Sk Obj Cls Fk2_eq_dec in
    In (fk, t')
      (Spec.base_saturate.fks_from En2_eq_dec Fk2_eq_dec
         (Spec.base_mapping.map_dst M) t)
    /\ exists P' beta,
      Spec.base_saturate.key_lookup En2_eq_dec t'
        (map (fun q => (Spec.pi_inst.pp_en q, q)) (Spec.pi_inst.po_parts o))
        = Some P'
      /\ nth_error (Spec.pi_inst.pp_elems P') j' = Some beta
      (* (a) the precomposed assignment *)
      /\ Forall2
           (fun (gp : Spec.delta_inst.delta_row En1 * En1)
                (ri : Spec.delta_inst.delta_row En1 * nat) =>
              fst ri = fst gp
              /\ exists x,
                   fkrow P P' fk (snd (fst gp)) = Spec.pi_inst.pi_ok x
                   /\ Spec.base_saturate.key_lookup
                        (Spec.pi_inst.pi_row_eq_dec En1_eq_dec)
                        (fst (fst gp), x) (Spec.pi_inst.pe_assign alpha)
                      = Some (snd ri))
           (Spec.base_instance.inst_gens
              (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P')))
           (Spec.pi_inst.pe_assign beta)
      (* (b) the free nulls: the decider's answer *)
      /\ (forall (x' : nat) (att : Att2),
            In (inr (x', att))
              (Spec.pi_inst.pi_free V Ty Sym En1 Fk1 Att1 Att2 Obj
                 (Spec.pi_inst.pp_plan P')) ->
            exists x v w,
              fkrow P P' fk x' = Spec.pi_inst.pi_ok x
              /\ Spec.base_transform.tf_sk_img
                   (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                   (Spec.pi_inst.pe_tf alpha) (inr (x, att)) = Some v
              /\ Spec.base_transform.tf_sk_img
                   (Spec.pi_inst.pi_ygen_eq_dec Att2_eq_dec)
                   (Spec.pi_inst.pe_tf beta) (inr (x', att)) = Some w
              /\ Spec.base_decide.ask dp [] w v = Spec.base_decide.d_equal)
      (* (c) beta's transform, plan-fixed nulls included *)
      /\ exists gens ch sks,
           Spec.pi_inst.pi_gen_imgs V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk
             Obj Cls IT (Spec.pi_inst.pe_assign beta) = Spec.pi_inst.pi_ok gens
           /\ Spec.pi_inst.pi_apply_plan V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj Cls En1_eq_dec Att2_eq_dec t'
                (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P')) IP
                gens ch (Spec.pi_inst.pp_plan P') [] = Spec.pi_inst.pi_ok sks
           /\ Spec.pi_inst.pe_tf beta
              = Spec.base_transform.Build_transform
                  (Spec.delta_inst.dlo_pres (Spec.pi_inst.pp_delta P')) IP
                  gens sks
           /\ Spec.pi_inst.pe_nulls beta
              = map (fun p => (fst p, fst (snd p))) ch.
