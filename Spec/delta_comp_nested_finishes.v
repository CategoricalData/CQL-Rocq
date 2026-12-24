(* Piece delta-comp-nested-finishes: the nested Delta of the composite
   law finishes.
   The composite law delta_comp_iso (delta_id_comp.v) is stated for runs
   that all succeed; its last two hypotheses are that the output o2 of
   Delta along M2 reads back (dic_read) as tables J2 and type algebra A2,
   and that Delta along M1 of (J2, A2) gives dl_ok. This piece states
   that, under the earlier hypotheses of delta_comp_iso (same variables,
   same order) and three that CQL guarantees for every Delta it builds,
   those two steps do succeed: some (J2, A2) and some output exist. So
   delta_comp_iso is not vacuous.
   Added hypotheses, each something CQL guarantees:
     (WF1) M1 has the right shape: base_mapping_check.map_wf (CQL:
           Mapping's constructor always calls Mapping.validate; MapExpRaw
           builds its maps with no key bound twice);
     (WF2) M2 has the right shape, the same way;
     (SCH) the target of M2 is Schema.equals to the schema of I (CQL:
           the DeltaInstance constructor throws unless
           f.dst.equals(i.schema())).
   Not here: CQL's consistency check and its refusal of the wrong schema
   (delta-inst-check, delta-inst-sat); any equality between CQL's nested
   algebra and the read-back (delta-id-comp).*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_schema Spec.base_mapping Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_map_comp Spec.base_mapping_check
  Spec.delta_inst Spec.delta_id_comp.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* M1: S1 -> S2 and M2: S2 -> S3 compose to M. I is an instance
   presentation over S3, saturated with decider d and step limit fuel to
   the tables J, with type algebra A. Delta along M of J, A finishes with
   o; Delta along M2 of J, A finishes with o2. M1 sends entities to
   entities and foreign keys to paths between the images of their ends;
   every attribute image of M2 uses only its own variable (these are the
   hypotheses of delta_comp_iso before the nested run, unchanged).
   Added: M1 and M2 have the right shape (map_wf, for some external types,
   object test and path variable each), and M2's target schema is
   Schema.equals to I's schema.
   Then o2 reads back as some tables J2 and type algebra A2, and Delta
   along M1 of J2, A2 finishes with some output o12. *)
Definition delta_comp_nested_finishes : Prop :=
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (En3_eq_dec  : forall x y : En3,  {x = y} + {x <> y})
         (Fk3_eq_dec  : forall x y : Fk3,  {x = y} + {x <> y})
         (Att3_eq_dec : forall x y : Att3, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty En3 Sym Fk3 Att3 Gen Sk Obj
                (Spec.base_collage.collage V Ty En3 Sym Fk3 Att3 Gen Sk Obj))
         (fuel : nat)
         (I : Spec.base_instance.inst_pres V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty En3 Sym Fk3 Att3 Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk Att3 Obj)
         (M1 : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (M2 : Spec.base_mapping.mapping V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Obj)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Obj)
         (o : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att3 Obj)
         (o2 : Spec.delta_inst.delta_out V Ty Sym En2 Fk2 Att2 Sk Att3 Obj)
         (Cls : Type)
         (java_tys1 : list (Ty * Cls))
         (obj_test1 : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var1 : V)
         (java_tys2 : list (Ty * Cls))
         (obj_test2 : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var2 : V),
    (* the hypotheses of delta_comp_iso before the nested run *)
    Spec.base_saturate.saturate_inst En3_eq_dec Fk3_eq_dec Gen_eq_dec d fuel I
      = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En3_eq_dec Sym_eq_dec
      Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
      = Spec.base_talg.ta_ok A ->
    Spec.base_map_comp.map_compose V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Obj_eq_dec M1 M2
      = Spec.base_map_comp.cr_ok M ->
    Spec.delta_id_comp.dic_ens_into En1_eq_dec M1 ->
    Spec.delta_id_comp.dic_paths_typed En1_eq_dec Fk1_eq_dec En2_eq_dec Fk2_eq_dec M1 ->
    Spec.base_map_comp.att_images_one_var M2 ->
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
      = Spec.delta_inst.dl_ok o ->
    Spec.delta_inst.delta_inst V Ty Sym En2 Fk2 Att2 En3 Fk3 Att3 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      En3_eq_dec Fk3_eq_dec Att3_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M2 J A
      = Spec.delta_inst.dl_ok o2 ->
    (* (WF1) M1 has the right shape (Mapping.validate) *)
    Spec.base_mapping_check.map_wf java_tys1 obj_test1 fk_var1 M1 ->
    (* (WF2) M2 has the right shape (Mapping.validate) *)
    Spec.base_mapping_check.map_wf java_tys2 obj_test2 fk_var2 M2 ->
    (* (SCH) f.dst.equals(i.schema()) in the DeltaInstance constructor *)
    Spec.base_map_comp.sch_equals (Spec.base_mapping.map_dst M2)
      (Spec.base_instance.inst_sch I) ->
    (* the nested run finishes *)
    exists (J2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En2)
                   (Spec.base_talg.talg_gen Sk Att3) Obj)
           (A2 : Spec.base_talg.talg V Ty Sym (Spec.base_talg.talg_gen Sk Att3) Att2 Obj)
           (o12 : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1
                    (Spec.base_talg.talg_gen Sk Att3) Att2 Obj),
      Spec.delta_id_comp.dic_read En2_eq_dec Att2_eq_dec o2 = inl (J2, A2)
      /\ Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
           (Spec.delta_inst.delta_row En2) (Spec.base_talg.talg_gen Sk Att3) Obj
           V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
           En2_eq_dec Fk2_eq_dec Att2_eq_dec
           (Spec.delta_inst.delta_row_eq_dec En2_eq_dec)
           (Spec.base_talg.talg_gen_eq_dec Att3_eq_dec Sk_eq_dec) Obj_eq_dec
           M1 J2 A2
         = Spec.delta_inst.dl_ok o12.
