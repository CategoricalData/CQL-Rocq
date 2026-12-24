(* The main theorems of the Sigma, Delta, Pi slice, in one place, each
   with its statement written out in full.

   Each statement is the text of the definition of the same name in the
   Spec file named in its section heading. Coq checks that the two agree:
   each proof below is the one line "exact <the proof in Proofs/>", and
   that proof is of the Spec definition, so a statement here that differed
   would be refused. To trust a theorem, its statement and the definitions
   it mentions are all there is to read; READING.md gives those in order.
   The proofs in Proofs/ are checked by Coq and need no reading.

   Most of each statement is set-up: "for all" name types, equality
   tests, a mapping, instances. The hypotheses and the claim come after
   the last binder, at the end.

   Each section is a module that imports what its Spec file imports, so
   that every name means here what it means there.

   After each theorem, Print Assumptions asks Coq which axioms the proof
   rests on. Every answer should be "Closed under the global context",
   which means none. check.sh builds this file and fails if any answer is
   anything else. *)

From Stdlib Require List String ZArith PeanoNat.
From CqlCoq Require Spec.base_term Spec.base_decide Spec.base_mapping
  Spec.base_instance Spec.base_collage Spec.base_saturate Spec.base_talg
  Spec.base_transform Spec.base_transform_id_comp Spec.delta_inst
  Spec.delta_trans Spec.base_diverge_guard Spec.sigma_tables
  Spec.sigma_trans Spec.base_term_type Spec.base_schema
  Spec.base_transform_shape Spec.base_transform_check Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.sd_unit Spec.sd_counit Spec.base_mapping_eqs
  Spec.delta_inst_sat Spec.base_option_values Spec.pi_universal
  Spec.map_respects_lits Spec.sigma_consistency Spec.base_talg_simplify
  Spec.base_consistency Spec.base_decide_free Spec.sd_natural Spec.pi_inst
  Spec.pi_trans Spec.pi_inst_complete Spec.delta_functor
  Proofs.delta_functor Spec.sigma_functor Proofs.sigma_functor Spec.sd_valid
  Proofs.sd_valid Spec.sd_natural_lits Proofs.sd_natural_lits
  Spec.sd_triangles Proofs.sd_triangles Spec.sd_universal
  Proofs.sd_universal Spec.pi_functor Proofs.pi_functor
  Spec.pi_universal_nodup Proofs.pi_universal_nodup.

(* ------------------------------------------------------------------ *)
(* Delta is a functor.  Statements: Spec/delta_functor.v *)
(* ------------------------------------------------------------------ *)
Module M_delta_functor.
Import List.
Import ListNotations.
Import Spec.base_term Spec.base_decide Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_transform_id_comp Spec.delta_inst Spec.delta_trans.
Set Warnings "-register-all".
Import Spec.delta_functor.

(* Delta of the identity transform on I is the identity on Delta_M(I). *)
Theorem main_delta_functor_id :
  forall (V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (EnS_eq_dec  : forall x y : EnS,  {x = y} + {x <> y})
         (FkS_eq_dec  : forall x y : FkS,  {x = y} + {x <> y})
         (AttS_eq_dec : forall x y : AttS, {x = y} + {x <> y})
         (EnT_eq_dec  : forall x y : EnT,  {x = y} + {x <> y})
         (FkT_eq_dec  : forall x y : FkT,  {x = y} + {x <> y})
         (AttT_eq_dec : forall x y : AttT, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the generators (rows) and labelled nulls of
            Delta_M(I), used by tf_same's lookups *)
         (Row_eq_dec : forall x y : Spec.delta_inst.delta_row EnS,
                         {x = y} + {x <> y})
         (Y_eq_dec : forall x y : Spec.base_talg.talg_gen Sk AttT,
                       {x = y} + {x <> y})
         (d : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen Sk Obj
                (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym EnS FkS AttS EnT FkT AttT Obj)
         (I : Spec.base_instance.inst_pres V Ty EnT Sym FkT AttT Gen Sk Obj)
         (J : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen Sk Obj)
         (A : Spec.base_talg.talg V Ty Sym Sk AttT Obj)
         (oI : Spec.delta_inst.delta_out V Ty Sym EnS FkS AttS Sk AttT Obj),
    Spec.base_saturate.saturate_inst EnT_eq_dec FkT_eq_dec Gen_eq_dec d fuel I
      = Spec.base_saturate.run_ok J ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec EnT_eq_dec Sym_eq_dec
      FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch I) (Spec.base_collage.inst_collage I) J
      = Spec.base_talg.ta_ok A ->
    Spec.delta_inst.delta_inst V Ty Sym EnS FkS AttS EnT FkT AttT Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec M J A
      = Spec.delta_inst.dl_ok oI ->
    exists o : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS Sk Sk AttT Obj,
      Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
        Gen Sk Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
        EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen_eq_dec Sk_eq_dec
        Gen_eq_dec Sk_eq_dec Obj_eq_dec
        d fuel d fuel M (Spec.base_transform_id_comp.tf_id I)
        = Spec.delta_trans.dtr_ok o /\
      Spec.delta_trans.dto_src o = oI /\
      Spec.delta_trans.dto_dst o = oI /\
      Spec.base_transform_id_comp.tf_same Row_eq_dec Y_eq_dec
        (Spec.delta_trans.dto_trans o)
        (Spec.base_transform_id_comp.tf_id (Spec.delta_inst.dlo_pres oI)).
Proof. exact CqlCoq.Proofs.delta_functor.delta_functor_id_proof. Qed.
Print Assumptions main_delta_functor_id.

(* Delta of a composite [t; u] is Delta of t followed by Delta of u. *)
Theorem main_delta_functor_comp :
  forall (V Ty Sym EnS FkS AttS EnT FkT AttT Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj
            : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (EnS_eq_dec  : forall x y : EnS,  {x = y} + {x <> y})
         (FkS_eq_dec  : forall x y : FkS,  {x = y} + {x <> y})
         (AttS_eq_dec : forall x y : AttS, {x = y} + {x <> y})
         (EnT_eq_dec  : forall x y : EnT,  {x = y} + {x <> y})
         (FkT_eq_dec  : forall x y : FkT,  {x = y} + {x <> y})
         (AttT_eq_dec : forall x y : AttT, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* the middle check of [t; u]: presentations of I2 *)
         (P2_eq_dec : forall P Q : Spec.base_instance.inst_pres
                                     V Ty EnT Sym FkT AttT Gen2 Sk2 Obj,
                        {P = Q} + {P <> Q})
         (* the generators (rows) and labelled nulls of Delta_M(I1) and
            Delta_M(I2), and the middle check of
            [Delta_M t; Delta_M u]: presentations of Delta_M(I2) *)
         (Row_eq_dec : forall x y : Spec.delta_inst.delta_row EnS,
                         {x = y} + {x <> y})
         (Y1_eq_dec : forall x y : Spec.base_talg.talg_gen Sk1 AttT,
                        {x = y} + {x <> y})
         (Y2_eq_dec : forall x y : Spec.base_talg.talg_gen Sk2 AttT,
                        {x = y} + {x <> y})
         (PD2_eq_dec : forall P Q : Spec.base_instance.inst_pres
                                      V Ty EnS Sym FkS AttS
                                      (Spec.delta_inst.delta_row EnS)
                                      (Spec.base_talg.talg_gen Sk2 AttT) Obj,
                         {P = Q} + {P <> Q})
         (d1 : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen1 Sk1 Obj))
         (n1 : nat)
         (d2 : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen2 Sk2 Obj))
         (n2 : nat)
         (d3 : Spec.base_decide.decider V Ty EnT Sym FkT AttT Gen3 Sk3 Obj
                 (Spec.base_collage.collage V Ty EnT Sym FkT AttT Gen3 Sk3 Obj))
         (n3 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym EnS FkS AttS EnT FkT AttT Obj)
         (t : Spec.base_transform.transform V Ty EnT Sym FkT AttT
                Gen1 Sk1 Gen2 Sk2 Obj)
         (u : Spec.base_transform.transform V Ty EnT Sym FkT AttT
                Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform V Ty EnT Sym FkT AttT
                Gen1 Sk1 Gen3 Sk3 Obj)
         (J2 : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen2 Sk2 Obj)
         (J3 : Spec.base_saturate.sat_tables V Ty EnT Sym FkT AttT Gen3 Sk3 Obj)
         (ot : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS
                 Sk1 Sk2 AttT Obj)
         (ou : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS
                 Sk2 Sk3 AttT Obj)
         (c' : Spec.base_transform.transform V Ty EnS Sym FkS AttS
                 (Spec.delta_inst.delta_row EnS) (Spec.base_talg.talg_gen Sk1 AttT)
                 (Spec.delta_inst.delta_row EnS) (Spec.base_talg.talg_gen Sk3 AttT)
                 Obj),
    (* [t; u] = c *)
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec P2_eq_dec t u = inl c ->
    (* J2 and J3 are the tables of I2 and I3, saturated as Delta_M u
       saturates them (these two equations only name J2 and J3: they
       hold whenever Delta_M u finishes); u respects rows *)
    Spec.base_saturate.saturate_inst EnT_eq_dec FkT_eq_dec Gen2_eq_dec d2 n2
      (Spec.base_transform.tf_src u) = Spec.base_saturate.run_ok J2 ->
    Spec.base_saturate.saturate_inst EnT_eq_dec FkT_eq_dec Gen3_eq_dec d3 n3
      (Spec.base_transform.tf_dst u) = Spec.base_saturate.run_ok J3 ->
    df_respects_rows FkT_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec J2 J3 u ->
    (* Delta_M t and Delta_M u finish *)
    Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
      Gen1 Sk1 Gen2 Sk2 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen1_eq_dec Sk1_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      d1 n1 d2 n2 M t = Spec.delta_trans.dtr_ok ot ->
    Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
      Gen2 Sk2 Gen3 Sk3 Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
      EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen2_eq_dec Sk2_eq_dec
      Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      d2 n2 d3 n3 M u = Spec.delta_trans.dtr_ok ou ->
    (* [Delta_M t; Delta_M u] = c' *)
    Spec.base_transform_id_comp.tf_comp Row_eq_dec Y1_eq_dec
      Row_eq_dec Y2_eq_dec PD2_eq_dec
      (Spec.delta_trans.dto_trans ot) (Spec.delta_trans.dto_trans ou)
      = inl c' ->
    exists oc : Spec.delta_trans.delta_trans_out V Ty Sym EnS FkS AttS
                  Sk1 Sk3 AttT Obj,
      Spec.delta_trans.delta_trans_sat V Ty Sym EnS FkS AttS EnT FkT AttT
        Gen1 Sk1 Gen3 Sk3 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec EnS_eq_dec FkS_eq_dec AttS_eq_dec
        EnT_eq_dec FkT_eq_dec AttT_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
        d1 n1 d3 n3 M c = Spec.delta_trans.dtr_ok oc /\
      Spec.delta_trans.dto_src oc = Spec.delta_trans.dto_src ot /\
      Spec.delta_trans.dto_dst oc = Spec.delta_trans.dto_dst ou /\
      Spec.base_transform_id_comp.tf_same Row_eq_dec Y1_eq_dec
        (Spec.delta_trans.dto_trans oc) c'.
Proof. exact CqlCoq.Proofs.delta_functor.delta_functor_comp_proof. Qed.
Print Assumptions main_delta_functor_comp.

End M_delta_functor.

(* ------------------------------------------------------------------ *)
(* Sigma is a functor.  Statements: Spec/sigma_functor.v *)
(* ------------------------------------------------------------------ *)
Module M_sigma_functor.
Import List.
Import ListNotations.
Import Spec.base_term Spec.base_decide Spec.base_mapping Spec.base_instance
  Spec.base_collage Spec.base_diverge_guard Spec.base_transform
  Spec.base_transform_id_comp Spec.sigma_tables Spec.sigma_trans.
Set Warnings "-register-all".
Import Spec.sigma_functor.

(* Sigma of the identity transform on I is the identity on Sigma_M(I). *)
Theorem main_sigma_functor_id :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sigma_trans.sigma_trans_out
                V Ty Sym En2 Fk2 Att2 Gen Sk Gen Sk Obj),
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M (Spec.base_transform_id_comp.tf_id I)
      = Spec.sigma_trans.str_ok o ->
    Spec.base_transform_id_comp.tf_same Gen_eq_dec Sk_eq_dec
      (Spec.sigma_trans.sto_trans o)
      (Spec.base_transform_id_comp.tf_id
         (Spec.sigma_tables.sgt_out_pres (Spec.sigma_trans.sto_src o))).
Proof. exact CqlCoq.Proofs.sigma_functor.sigma_functor_id_proof. Qed.
Print Assumptions main_sigma_functor_id.

(* The identity law is not empty: Sigma of the identity is computed whenever Sigma_M(I) is. *)
Theorem main_sigma_functor_id_defined :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen_eq_dec  : forall x y : Gen,  {x = y} + {x <> y})
         (Sk_eq_dec   : forall x y : Sk,   {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (s1 s2 : Spec.sigma_tables.sigma_tables_out
                    V Ty Sym En2 Fk2 Att2 Gen Sk Obj),
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o1 d1 fuel1 M I = Spec.sigma_tables.sgt_ok s1 ->
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec o2 d2 fuel2 M I = Spec.sigma_tables.sgt_ok s2 ->
    exists o,
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        o1 d1 fuel1 o2 d2 fuel2 M (Spec.base_transform_id_comp.tf_id I)
        = Spec.sigma_trans.str_ok o /\
      Spec.sigma_trans.sto_src o = s1 /\
      Spec.sigma_trans.sto_dst o = s2.
Proof. exact CqlCoq.Proofs.sigma_functor.sigma_functor_id_defined_proof. Qed.
Print Assumptions main_sigma_functor_id_defined.

(* Sigma of a composite [t; u] is Sigma of t followed by Sigma of u. *)
Theorem main_sigma_functor_comp :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          GenI SkI GenJ SkJ GenK SkK Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (GenI_eq_dec : forall x y : GenI, {x = y} + {x <> y})
         (SkI_eq_dec  : forall x y : SkI,  {x = y} + {x <> y})
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
         (SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (PresJS_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En1 Sym Fk1 Att1 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (PresJT_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (oI oJ oJ' oK oI' oK' : Spec.base_diverge_guard.diverge_opts)
         (dI dI' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenI SkI Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenI SkI Obj))
         (dJ dJ' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK dK' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
         (fI fJ fJ' fK fI' fK' : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenJ SkJ Obj)
         (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenJ SkJ GenK SkK Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenK SkK Obj)
         (ot : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenI SkI GenJ SkJ Obj)
         (ou : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenJ SkJ GenK SkK Obj)
         (oc : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenI SkI GenK SkK Obj)
         (c' : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2
                 GenI SkI GenK SkK Obj),
    Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
      SkJ_eq_dec PresJS_eq_dec t u = inl c ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oI dI fI oJ dJ fJ M t = Spec.sigma_trans.str_ok ot ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oJ' dJ' fJ' oK dK fK M u = Spec.sigma_trans.str_ok ou ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oI' dI' fI' oK' dK' fK' M c = Spec.sigma_trans.str_ok oc ->
    Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
      SkJ_eq_dec PresJT_eq_dec
      (Spec.sigma_trans.sto_trans ot) (Spec.sigma_trans.sto_trans ou)
      = inl c' ->
    Spec.base_transform_id_comp.tf_same GenI_eq_dec SkI_eq_dec
      (Spec.sigma_trans.sto_trans oc) c'.
Proof. exact CqlCoq.Proofs.sigma_functor.sigma_functor_comp_proof. Qed.
Print Assumptions main_sigma_functor_comp.

(* The composition law is not empty: when its inputs are computed, so are both sides. *)
Theorem main_sigma_functor_comp_defined :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
          GenI SkI GenJ SkJ GenK SkK Obj : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (GenI_eq_dec : forall x y : GenI, {x = y} + {x <> y})
         (SkI_eq_dec  : forall x y : SkI,  {x = y} + {x <> y})
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
         (SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (PresJS_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En1 Sym Fk1 Att1 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (PresJT_eq_dec :
            forall A B : Spec.base_instance.inst_pres
                           V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj,
              {A = B} + {A <> B})
         (oI oJ oJ' oK : Spec.base_diverge_guard.diverge_opts)
         (dI : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenI SkI Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenI SkI Obj))
         (dJ dJ' : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                     (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK Obj))
         (fI fJ fJ' fK : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenJ SkJ Obj)
         (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenJ SkJ GenK SkK Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1
                GenI SkI GenK SkK Obj)
         (ot : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenI SkI GenJ SkJ Obj)
         (ou : Spec.sigma_trans.sigma_trans_out
                 V Ty Sym En2 Fk2 Att2 GenJ SkJ GenK SkK Obj),
    Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
      SkJ_eq_dec PresJS_eq_dec t u = inl c ->
    Spec.base_transform_id_comp.tf_names_in_dst GenI_eq_dec SkI_eq_dec t ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenI_eq_dec SkI_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      oI dI fI oJ dJ fJ M t = Spec.sigma_trans.str_ok ot ->
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
      oJ' dJ' fJ' oK dK fK M u = Spec.sigma_trans.str_ok ou ->
    exists oc c',
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        GenI_eq_dec SkI_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
        oI dI fI oK dK fK M c = Spec.sigma_trans.str_ok oc /\
      Spec.base_transform_id_comp.tf_comp GenI_eq_dec SkI_eq_dec GenJ_eq_dec
        SkJ_eq_dec PresJT_eq_dec
        (Spec.sigma_trans.sto_trans ot) (Spec.sigma_trans.sto_trans ou)
        = inl c' /\
      Spec.base_transform_id_comp.tf_same GenI_eq_dec SkI_eq_dec
        (Spec.sigma_trans.sto_trans oc) c'.
Proof. exact CqlCoq.Proofs.sigma_functor.sigma_functor_comp_defined_proof. Qed.
Print Assumptions main_sigma_functor_comp_defined.

End M_sigma_functor.

(* ------------------------------------------------------------------ *)
(* The unit and counit of Sigma and Delta are transforms.  Statements: Spec/sd_valid.v *)
(* ------------------------------------------------------------------ *)
Module M_sd_valid.
Import List String ZArith.
Import ListNotations.
Import Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.base_transform
  Spec.base_transform_shape Spec.base_transform_check Spec.base_decide_sound
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.delta_inst Spec.sigma_tables Spec.sd_unit
  Spec.sd_counit Spec.base_mapping_eqs Spec.delta_inst_sat
  Spec.base_option_values.
Set Warnings "-register-all".
Import Spec.sd_valid.

(* The unit I -> Delta_M(Sigma_M(I)) is a valid transform. *)
Theorem main_sd_unit_valid :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.base_instance.inst_sch I = Spec.base_mapping.map_src M ->
    Spec.base_instance_check.inst_wf java_tys obj_test I ->
    (* Sigma's decider answers rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec d ->
    (* the unit finishes *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
      Obj_eq_dec dv d fuel M I
    = Spec.sd_unit.sdu_ok o ->
    (* (1) the paper's validity *)
    Spec.base_transform_check.tf_respects_eqs Gen_eq_dec Sk_eq_dec
      (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Obj_eq_dec En1_eq_dec
         (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) [])
      (Spec.sd_unit.sdu_out_trans o)
    /\
    (* (2) the transform checks *)
    (forall (TE IM OK OV NM RT : Type)
            (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
            (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
            (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
            (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
            (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
            (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
            (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
            (b : bool)
            (dp : Spec.base_decide.built V Ty En1 Sym Fk1 Att1
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj),
       (forall l r,
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk1_eq_dec Att1_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
            Obj_eq_dec En1_eq_dec
            (Spec.delta_inst.dlo_pres (Spec.sd_unit.sdu_out_delta o)) [] l r ->
          Spec.base_transform_check.tfc_ask dp l r = Spec.base_decide.d_equal) ->
       Spec.base_transform_check.tf_check java_tys obj_test
         V_eq_dec Ty_eq_dec En1_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
         Gen_eq_dec Sk_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
         X X b dp (Spec.sd_unit.sdu_out_trans o)
       = Spec.base_transform_check.tfk_eqs
           (if b then Spec.base_transform_check.tfc_types_only
            else Spec.base_transform_check.tfc_ok)).
Proof. exact CqlCoq.Proofs.sd_valid.sd_unit_valid_proof. Qed.
Print Assumptions main_sd_unit_valid.

(* The counit Sigma_M(Delta_M(J)) -> J is a valid transform. *)
Theorem main_sd_counit_valid :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (dvJ : Spec.base_diverge_guard.diverge_opts)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (dv : Spec.base_diverge_guard.diverge_opts)
         (d : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj
                (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                   (Spec.delta_inst.delta_row En1)
                   (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuel : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (o : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Obj),
    (* M is a schema mapping S -> T *)
    sdv_mapping_ok java_tys obj_test fk_var M ->
    (* M respects S's equations *)
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* JP is an instance presentation on T *)
    Spec.base_instance.inst_sch JP = Spec.base_mapping.map_dst M ->
    Spec.base_instance_check.inst_wf java_tys obj_test JP ->
    (* J's decider and Sigma's decider answer rightly *)
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    sdv_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec d ->
    (* the counit finishes *)
    Spec.sd_counit.sd_counit_pres V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec Obj_eq_dec dvJ dJ fuelJ dv d fuel M JP
    = Spec.sd_counit.sdr_ok o ->
    (* (1) the paper's validity *)
    Spec.base_transform_check.tf_respects_eqs
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
         Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
         En2_eq_dec JP [])
      (Spec.sd_counit.sdo_trans o)
    /\
    (* (2) the transform checks *)
    (forall (TE IM OK OV NM RT : Type)
            (TE_eq_dec : forall x y : TE, {x = y} + {x <> y})
            (IM_eq_dec : forall x y : IM, {x = y} + {x <> y})
            (OK_eq_dec : forall x y : OK, {x = y} + {x <> y})
            (OV_eq_dec : forall x y : OV, {x = y} + {x <> y})
            (NM_eq_dec : forall x y : NM, {x = y} + {x <> y})
            (RT_eq_dec : forall x y : RT, {x = y} + {x <> y})
            (X : Spec.base_transform_shape.sch_xp TE IM OK OV NM RT)
            (b : bool)
            (dp : Spec.base_decide.built V Ty En2 Sym Fk2 Att2 Gen Sk Obj),
       (forall l r,
          Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
            Sym_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
            En2_eq_dec JP [] l r ->
          Spec.base_transform_check.tfc_ask dp l r = Spec.base_decide.d_equal) ->
       Spec.base_transform_check.tf_check java_tys obj_test
         V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
         (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
         (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
         Gen_eq_dec Sk_eq_dec
         Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
         X X b dp (Spec.sd_counit.sdo_trans o)
       = Spec.base_transform_check.tfk_eqs
           (if b then Spec.base_transform_check.tfc_types_only
            else Spec.base_transform_check.tfc_ok)).
Proof. exact CqlCoq.Proofs.sd_valid.sd_counit_valid_proof. Qed.
Print Assumptions main_sd_counit_valid.

End M_sd_valid.

(* ------------------------------------------------------------------ *)
(* The unit and counit are natural.  Statements: Spec/sd_natural_lits.v *)
(* ------------------------------------------------------------------ *)
Module M_sd_natural_lits.
Import List.
Import ListNotations.
Import Spec.base_term Spec.base_term_type Spec.base_decide
  Spec.base_decide_free Spec.base_decide_sound Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.base_transform
  Spec.base_transform_id_comp Spec.base_transform_check
  Spec.base_saturate_correct Spec.base_schema_check Spec.base_mapping_check
  Spec.base_instance_check Spec.base_mapping_eqs Spec.delta_inst
  Spec.sigma_tables Spec.sigma_trans Spec.delta_trans Spec.sd_unit
  Spec.sd_counit.
Set Warnings "-register-all".
Import Spec.sd_natural_lits.

(* The unit is natural: its square commutes for every transform h: I1 -> I2.
   (Restated from Spec/sd_natural.v, whose unit square is false as first
   written; see README.) *)
Theorem main_sd_unit_natural_lits :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentations of the two composites *)
         (PresD1_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk1 Att2) Obj,
              {P = Q} + {P <> Q})
         (PresI2_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           Gen2 Sk2 Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1
                Gen2 Sk2 Obj)
         (u1 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Obj)
         (u2 : Spec.sd_unit.sd_unit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Obj)
         (s : Spec.sigma_trans.sigma_trans_out V Ty Sym En2 Fk2 Att2
                Gen1 Sk1 Gen2 Sk2 Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* I1 and I2 are instance presentations on S *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_src h) ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_src M)
      (Spec.base_transform.tf_dst h) ->
    (* h is a transform I1 -> I2, its literals typed from the typeside *)
    sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk1_eq_dec Att1_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec En1_eq_dec h ->
    (* Sigma's deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec d1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec d2 ->
    (* the unit of I1 finishes, with I1's block *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
      Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
    = Spec.sd_unit.sdu_ok u1 ->
    (* the unit of I2 finishes, with I2's block *)
    Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
    = Spec.sd_unit.sdu_ok u2 ->
    (* sigma_M(h) finishes, with I1's block first and I2's second *)
    Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      o1 d1 fuel1 o2 d2 fuel2 M h
    = Spec.sigma_trans.str_ok s ->
    exists dh c1 c2,
      (* delta_M(sigma_M(h)), on the tables and type algebras sigma built *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M (Spec.sigma_trans.sto_trans s)
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src s))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src s))
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_dst s))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_dst s))
      = Spec.delta_trans.dtr_ok dh /\
      (* u1; dh *)
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
        PresD1_eq_dec
        (Spec.sd_unit.sdu_out_trans u1) (Spec.delta_trans.dto_trans dh)
      = inl c1 /\
      (* h; u2 *)
      Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec PresI2_eq_dec
        h (Spec.sd_unit.sdu_out_trans u2)
      = inl c2 /\
      tf_prov_same_lits java_tys obj_test
        V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec Att1_eq_dec
        Gen1_eq_dec Sk1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
        Obj_eq_dec En1_eq_dec c1 c2.
Proof. exact CqlCoq.Proofs.sd_natural_lits.sd_unit_natural_lits_proof. Qed.
Print Assumptions main_sd_unit_natural_lits.

(* The counit is natural: its square commutes for every transform h: J1 -> J2. *)
Theorem main_sd_counit_natural_lits :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (En1_eq_dec  : forall x y : En1,  {x = y} + {x <> y})
         (Fk1_eq_dec  : forall x y : Fk1,  {x = y} + {x <> y})
         (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
         (En2_eq_dec  : forall x y : En2,  {x = y} + {x <> y})
         (Fk2_eq_dec  : forall x y : Fk2,  {x = y} + {x <> y})
         (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (* equality of the middle presentations of the two composites *)
         (PresS2_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk2 Att2) Obj,
              {P = Q} + {P <> Q})
         (PresJ1_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           Gen1 Sk1 Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J1's and J2's own deciders and step limits *)
         (dJ1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj))
         (fuelJ1 : nat)
         (dJ2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj))
         (fuelJ2 : nat)
         (* the option blocks of the two sides *)
         (o1 : Spec.base_diverge_guard.diverge_opts)
         (d1 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk1 Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk1 Att2) Obj))
         (fuel1 : nat)
         (o2 : Spec.base_diverge_guard.diverge_opts)
         (d2 : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk2 Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk2 Att2) Obj))
         (fuel2 : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (h : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen1 Sk1
                Gen2 Sk2 Obj)
         (JT1 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen1 Sk1 Obj)
         (JA1 : Spec.base_talg.talg V Ty Sym Sk1 Att2 Obj)
         (JT2 : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen2 Sk2 Obj)
         (JA2 : Spec.base_talg.talg V Ty Sym Sk2 Att2 Obj)
         (k1 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Obj)
         (k2 : Spec.sd_counit.sd_counit_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.map_respects_lits.map_respects_lits java_tys obj_test
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec M ->
    (* J1 and J2 are instance presentations on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
      (Spec.base_transform.tf_src h) ->
    Spec.sd_natural.sdn_inst_on java_tys obj_test (Spec.base_mapping.map_dst M)
      (Spec.base_transform.tf_dst h) ->
    (* h is a transform J1 -> J2, its literals typed from the typeside *)
    sdn_tf_valid_lits java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      Obj_eq_dec En2_eq_dec h ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen1_eq_dec Sk1_eq_dec Obj_eq_dec En2_eq_dec dJ1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec dJ2 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
      Obj_eq_dec En2_eq_dec d1 ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
      Obj_eq_dec En2_eq_dec d2 ->
    (* J1's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen1_eq_dec
      dJ1 fuelJ1 (Spec.base_transform.tf_src h)
    = Spec.base_saturate.run_ok JT1 ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_src h))
      (Spec.base_collage.inst_collage (Spec.base_transform.tf_src h)) JT1
    = Spec.base_talg.ta_ok JA1 ->
    (* J2's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen2_eq_dec
      dJ2 fuelJ2 (Spec.base_transform.tf_dst h)
    = Spec.base_saturate.run_ok JT2 ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch (Spec.base_transform.tf_dst h))
      (Spec.base_collage.inst_collage (Spec.base_transform.tf_dst h)) JT2
    = Spec.base_talg.ta_ok JA2 ->
    (* the counit of J1 finishes, with J1's block *)
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec
      Sk1_eq_dec Obj_eq_dec o1 d1 fuel1 M (Spec.base_transform.tf_src h)
      JT1 JA1
    = Spec.sd_counit.sdr_ok k1 ->
    (* the counit of J2 finishes, with J2's block *)
    Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen2_eq_dec
      Sk2_eq_dec Obj_eq_dec o2 d2 fuel2 M (Spec.base_transform.tf_dst h)
      JT2 JA2
    = Spec.sd_counit.sdr_ok k2 ->
    exists dh,
      (* delta_M(h), on J1's and J2's tables and type algebras *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen1_eq_dec Sk1_eq_dec
        Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
        M h JT1 JA1 JT2 JA2
      = Spec.delta_trans.dtr_ok dh /\
      forall s,
        (* sigma_M(delta_M(h)) finishes, J1's block first, J2's second *)
        Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
          Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
          (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
          (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
          Obj_eq_dec o1 d1 fuel1 o2 d2 fuel2 M
          (Spec.delta_trans.dto_trans dh)
        = Spec.sigma_trans.str_ok s ->
        exists c1 c2,
          (* s; k2 *)
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk2_eq_dec)
            PresS2_eq_dec
            (Spec.sigma_trans.sto_trans s) (Spec.sd_counit.sdo_trans k2)
          = inl c1 /\
          (* k1; h *)
          Spec.base_transform_id_comp.tf_comp
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen1_eq_dec Sk1_eq_dec PresJ1_eq_dec
            (Spec.sd_counit.sdo_trans k1) h
          = inl c2 /\
          tf_prov_same_lits java_tys obj_test
            V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec
            (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
            (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk1_eq_dec)
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec En2_eq_dec c1 c2.
Proof. exact CqlCoq.Proofs.sd_natural_lits.sd_counit_natural_lits_proof. Qed.
Print Assumptions main_sd_counit_natural_lits.

End M_sd_natural_lits.

(* ------------------------------------------------------------------ *)
(* The triangle identities.  Statements: Spec/sd_triangles.v *)
(* ------------------------------------------------------------------ *)
Module M_sd_triangles.
Import List.
Import ListNotations.
Import Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.base_transform
  Spec.base_transform_id_comp Spec.delta_inst Spec.sigma_tables
  Spec.sigma_trans Spec.delta_trans Spec.sd_unit Spec.sd_counit
  Spec.sd_natural.
Set Warnings "-register-all".
Import Spec.sd_triangles.

(* First triangle law: Sigma_M(unit(I)) followed by counit(Sigma_M(I)) is the
   identity on Sigma_M(I). *)
Theorem main_sd_triangle_left :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (* equality of the middle presentation of the composite:
            sigma_M(delta_M(sigma_M(I))) *)
         (PresM_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen Sk Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* block A: sigma_M(I) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelA : nat)
         (* block B: sigma_M(delta_M(sigma_M(I))) *)
         (oB : Spec.base_diverge_guard.diverge_opts)
         (dB : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuelB : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (s1 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 Gen Sk Obj)
         (K : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s2 : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* I is an instance presentation on S *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_src M) I ->
    (* both blocks' deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dA ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec dB ->
    (* sigma_M(I) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec oA dA fuelA M I
    = Spec.sigma_tables.sgt_ok s1 ->
    (* delta_M of sigma_M(I), on the tables and type algebra it built *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M (Spec.sigma_tables.sgt_out_tables s1)
      (Spec.sigma_tables.sgt_out_talg s1)
    = Spec.delta_inst.dl_ok K ->
    (* sigma_M(delta_M(sigma_M(I))) finishes, with block B *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec oB dB fuelB M (Spec.delta_inst.dlo_pres K)
    = Spec.sigma_tables.sgt_ok s2 ->
    exists u t k c,
      (* u = unit at I, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      (* t = sigma_M(u), block A first, block B second *)
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M (Spec.sd_unit.sdu_out_trans u)
      = Spec.sigma_trans.str_ok t /\
      (* k = counit at sigma_M(I), block B, on sigma_M(I) as computed *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oB dB fuelB M
        (Spec.sigma_tables.sgt_out_pres s1)
        (Spec.sigma_tables.sgt_out_tables s1)
        (Spec.sigma_tables.sgt_out_talg s1)
      = Spec.sd_counit.sdr_ok k /\
      (* c = t; k *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresM_eq_dec
        (Spec.sigma_trans.sto_trans t) (Spec.sd_counit.sdo_trans k)
      = inl c /\
      (* c is the identity on sigma_M(I) *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
        En2_eq_dec c
        (Spec.base_transform_id_comp.tf_id (Spec.sigma_tables.sgt_out_pres s1)).
Proof. exact CqlCoq.Proofs.sd_triangles.sd_triangle_left_proof. Qed.
Print Assumptions main_sd_triangle_left.

(* Second triangle law: unit(Delta_M(J)) followed by Delta_M(counit(J)) is the
   identity on Delta_M(J). *)
Theorem main_sd_triangle_right :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj Cls : Type)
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
         (* equality of the middle presentation of the composite:
            delta_M(sigma_M(delta_M(J))) *)
         (PresM_eq_dec :
            forall P Q : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1
                           (Spec.delta_inst.delta_row En1)
                           (Spec.base_talg.talg_gen
                              (Spec.base_talg.talg_gen Sk Att2) Att2) Obj,
              {P = Q} + {P <> Q})
         (java_tys : list (Ty * Cls))
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (fk_var : V)
         (* J's own decider and step limit *)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 Gen Sk Obj))
         (fuelJ : nat)
         (* block A: sigma_M(delta_M(J)) *)
         (oA : Spec.base_diverge_guard.diverge_opts)
         (dA : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2
                 (Spec.delta_inst.delta_row En1)
                 (Spec.base_talg.talg_gen Sk Att2) Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2
                    (Spec.delta_inst.delta_row En1)
                    (Spec.base_talg.talg_gen Sk Att2) Obj))
         (fuelA : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (J : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 Gen Sk Obj)
         (JA : Spec.base_talg.talg V Ty Sym Sk Att2 Obj)
         (D : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 Sk Att2 Obj)
         (s : Spec.sigma_tables.sigma_tables_out V Ty Sym En2 Fk2 Att2
                (Spec.delta_inst.delta_row En1)
                (Spec.base_talg.talg_gen Sk Att2) Obj),
    (* M is a schema mapping S -> T that respects S's equations *)
    Spec.sd_natural.sdn_mapping_ok java_tys obj_test fk_var M ->
    Spec.sd_natural.sdn_mapping_respects V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Obj_eq_dec M ->
    (* J is an instance presentation on T *)
    Spec.sd_natural.sdn_inst_on java_tys obj_test
      (Spec.base_mapping.map_dst M) J ->
    (* all deciders answer rightly *)
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec En2_eq_dec dJ ->
    Spec.sd_natural.sdn_decider_right V_eq_dec Ty_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec En2_eq_dec dA ->
    (* J's tables and type algebra *)
    Spec.base_saturate.saturate_inst En2_eq_dec Fk2_eq_dec Gen_eq_dec
      dJ fuelJ J
    = Spec.base_saturate.run_ok JT ->
    Spec.base_talg.talg_of V_eq_dec Ty_eq_dec En2_eq_dec Sym_eq_dec
      Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      (Spec.base_instance.inst_sch J) (Spec.base_collage.inst_collage J) JT
    = Spec.base_talg.ta_ok JA ->
    (* D = delta_M(J), on J's tables and type algebra *)
    Spec.delta_inst.delta_inst V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj
      V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
      En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      M JT JA
    = Spec.delta_inst.dl_ok D ->
    (* sigma_M(D) finishes, with block A *)
    Spec.sigma_tables.sigma_tables V_eq_dec En1_eq_dec Fk1_eq_dec
      Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
      (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
      Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D)
    = Spec.sigma_tables.sgt_ok s ->
    exists u k e c,
      (* u = unit at D, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec oA dA fuelA M (Spec.delta_inst.dlo_pres D)
      = Spec.sd_unit.sdu_ok u /\
      (* k = counit at J, block A *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* e = delta_M(k), on k's source tables and on JT, JA *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        (Spec.delta_inst.delta_row En1) (Spec.base_talg.talg_gen Sk Att2)
        Gen Sk Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Gen_eq_dec Sk_eq_dec Obj_eq_dec
        M (Spec.sd_counit.sdo_trans k)
        (Spec.sigma_tables.sgt_out_tables (Spec.sd_counit.sdo_sigma k))
        (Spec.sigma_tables.sgt_out_talg (Spec.sd_counit.sdo_sigma k))
        JT JA
      = Spec.delta_trans.dtr_ok e /\
      (* c = u; e *)
      Spec.base_transform_id_comp.tf_comp
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec
           (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec))
        PresM_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans e)
      = inl c /\
      (* c is the identity on D *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        Obj_eq_dec En1_eq_dec c
        (Spec.base_transform_id_comp.tf_id (Spec.delta_inst.dlo_pres D)).
Proof. exact CqlCoq.Proofs.sd_triangles.sd_triangle_right_proof. Qed.
Print Assumptions main_sd_triangle_right.

End M_sd_triangles.

(* ------------------------------------------------------------------ *)
(* The universal property of Sigma and Delta.  Statements: Spec/sd_universal.v *)
(* ------------------------------------------------------------------ *)
Module M_sd_universal.
Import List.
Import ListNotations.
Import Spec.base_term Spec.base_term_type Spec.base_decide Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_collage Spec.base_saturate
  Spec.base_talg Spec.base_diverge_guard Spec.base_transform
  Spec.base_transform_id_comp Spec.delta_inst Spec.sigma_tables
  Spec.sigma_trans Spec.delta_trans Spec.sd_unit Spec.sd_counit
  Spec.sd_natural.
Set Warnings "-register-all".
Import Spec.sd_universal.

(* Round trip starting from g: Sigma_M(I) -> J gives back g. *)
Theorem main_sd_universal_from_sigma :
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
         (g : Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 Gen Sk
                GenJ SkJ Obj),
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
    (* g is a transform sigma_M(I) -> J *)
    Spec.base_transform.tf_src g = Spec.sigma_tables.sgt_out_pres s1 ->
    Spec.base_transform.tf_dst g = J ->
    Spec.sd_natural.sdn_tf_valid V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
      En2_eq_dec g ->
    exists u dg f sf k g',
      (* u = unit at I, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      (* dg = delta_M(g), on s1's tables and type algebra and on JT, JA *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables s1)
        (Spec.sigma_tables.sgt_out_talg s1)
        JT JA
      = Spec.delta_trans.dtr_ok dg /\
      (* f = u; dg: I -> delta_M(J) *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f /\
      (* sf = sigma_M(f), block A first, block B second *)
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      (* k = counit at J, block B, on J's tables and type algebra *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* g' = sf; k: sigma_M(I) -> J *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g' /\
      (* g' is g *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec
        Att2_eq_dec Gen_eq_dec Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        En2_eq_dec g' g.
Proof. exact CqlCoq.Proofs.sd_universal.sd_universal_from_sigma_proof. Qed.
Print Assumptions main_sd_universal_from_sigma.

(* Round trip starting from f: I -> Delta_M(J) gives back f. *)
Theorem main_sd_universal_from_delta :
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
    exists sf k g u dg f',
      (* sf = sigma_M(f), block A first, block B second *)
      Spec.sigma_trans.sigma_trans V_eq_dec En1_eq_dec Fk1_eq_dec
        Att1_eq_dec Ty_eq_dec Sym_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec oA dA fuelA oB dB fuelB M f
      = Spec.sigma_trans.str_ok sf /\
      (* k = counit at J, block B, on J's tables and type algebra *)
      Spec.sd_counit.sd_counit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
        SkJ_eq_dec Obj_eq_dec oB dB fuelB M J JT JA
      = Spec.sd_counit.sdr_ok k /\
      (* g = sf; k: sigma_M(I) -> J *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        PresSD_eq_dec
        (Spec.sigma_trans.sto_trans sf) (Spec.sd_counit.sdo_trans k)
      = inl g /\
      (* u = unit at I, block A *)
      Spec.sd_unit.sd_unit V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
        Sk_eq_dec Obj_eq_dec oA dA fuelA M I
      = Spec.sd_unit.sdu_ok u /\
      (* dg = delta_M(g), on the tables and type algebra of g's source
         (sigma_M(I) as sf computed it) and on JT, JA *)
      Spec.delta_trans.delta_trans
        V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj
        V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
        En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec Sk_eq_dec
        GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M g
        (Spec.sigma_tables.sgt_out_tables (Spec.sigma_trans.sto_src sf))
        (Spec.sigma_tables.sgt_out_talg (Spec.sigma_trans.sto_src sf))
        JT JA
      = Spec.delta_trans.dtr_ok dg /\
      (* f' = u; dg: I -> delta_M(J) *)
      Spec.base_transform_id_comp.tf_comp Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec Sk_eq_dec)
        PresDS_eq_dec
        (Spec.sd_unit.sdu_out_trans u) (Spec.delta_trans.dto_trans dg)
      = inl f' /\
      (* f' is f *)
      Spec.sd_natural.tf_prov_same V_eq_dec Ty_eq_dec Sym_eq_dec Fk1_eq_dec
        Att1_eq_dec Gen_eq_dec Sk_eq_dec
        (Spec.delta_inst.delta_row_eq_dec En1_eq_dec)
        (Spec.base_talg.talg_gen_eq_dec Att2_eq_dec SkJ_eq_dec)
        Obj_eq_dec En1_eq_dec f' f.
Proof. exact CqlCoq.Proofs.sd_universal.sd_universal_from_delta_proof. Qed.
Print Assumptions main_sd_universal_from_delta.

(* Sigma is left adjoint to Delta, in hom-set form: both round trips give back
   what they started from. *)
Theorem main_sd_universal :
  sd_universal_from_sigma /\ sd_universal_from_delta.
Proof. exact CqlCoq.Proofs.sd_universal.sd_universal_proof. Qed.
Print Assumptions main_sd_universal.

End M_sd_universal.

(* ------------------------------------------------------------------ *)
(* Pi is a functor.  Statements: Spec/pi_functor.v *)
(* ------------------------------------------------------------------ *)
Module M_pi_functor.
Import List PeanoNat.
Import ListNotations.
Import Spec.base_term Spec.base_decide Spec.base_instance Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_transform
  Spec.base_transform_id_comp Spec.base_mapping Spec.base_term_type
  Spec.pi_inst Spec.pi_trans.
Set Warnings "-register-all".
Import Spec.pi_functor.

(* Pi of the identity transform on I is the identity on Pi_M(I). *)
Theorem main_pi_functor_id :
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
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (I : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                Gen Sk Gen Sk Obj)
         (R : Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj ->
              Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj -> Prop),
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen_eq_dec Sk_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
      dI dI dY fuel size M (Spec.base_transform_id_comp.tf_id I)
    = Spec.pi_trans.ptr_ok o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    pf_dec_fits
      (dI fuel (Spec.pi_inst.pi_dec_collage I
                  (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst o)))) R ->
    Spec.pi_trans.pto_src o = Spec.pi_trans.pto_dst o
    /\ Spec.pi_trans.pto_map o
       = map (fun p => (fst p, fst p)) (Spec.pi_trans.pto_map o)
    /\ Spec.pi_trans.pto_vals o
       = Spec.pi_inst.po_atts (Spec.pi_trans.pto_src o).
Proof. exact CqlCoq.Proofs.pi_functor.pi_functor_id_proof. Qed.
Print Assumptions main_pi_functor_id.

(* Pi of a composite [t; u] is Pi of t followed by Pi of u. *)
Theorem main_pi_functor_comp :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen1 Sk1 Gen2 Sk2 Gen3 Sk3 Obj Cls
            : Type)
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
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (Gen3_eq_dec : forall x y : Gen3, {x = y} + {x <> y})
         (Sk3_eq_dec  : forall x y : Sk3,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (Pres2_eq_dec :
            forall I J : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj,
              {I = J} + {I <> J})
         (dI1 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Obj))
         (dI2 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj))
         (dI3 : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj
                  (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (t : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen2 Sk2 Obj)
         (u : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Gen3 Sk3 Obj)
         (c : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 Gen1 Sk1 Gen3 Sk3 Obj)
         (ot : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Gen2 Sk2 Obj)
         (ou : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen2 Sk2 Gen3 Sk3 Obj)
         (oc : Spec.pi_trans.pi_trans_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
                 Gen1 Sk1 Gen3 Sk3 Obj)
         (IT2 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen2 Sk2 Obj)
         (IT3 : Spec.base_saturate.sat_tables V Ty En1 Sym Fk1 Att1 Gen3 Sk3 Obj)
         (R2 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj ->
               Spec.base_term.term V Ty Sym Fk1 Att1 Gen2 Sk2 Obj -> Prop)
         (R3 : Spec.base_term.term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj ->
               Spec.base_term.term V Ty Sym Fk1 Att1 Gen3 Sk3 Obj -> Prop),
    Spec.base_transform_id_comp.tf_comp Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec
      Sk2_eq_dec Pres2_eq_dec t u = inl c ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec Obj_eq_dec
      dI1 dI2 dY fuel size M t = Spec.pi_trans.ptr_ok ot ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI2 dI3 dY fuel size M u = Spec.pi_trans.ptr_ok ou ->
    Spec.pi_trans.pi_trans java_tys obj_test cls_enum V_eq_dec Ty_eq_dec
      Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
      Att2_eq_dec Gen1_eq_dec Sk1_eq_dec Gen3_eq_dec Sk3_eq_dec Obj_eq_dec
      dI1 dI3 dY fuel size M c = Spec.pi_trans.ptr_ok oc ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen2_eq_dec
      dI2 fuel (Spec.base_transform.tf_dst t) = Spec.base_saturate.run_ok IT2 ->
    Spec.base_saturate.saturate_inst En1_eq_dec Fk1_eq_dec Gen3_eq_dec
      dI3 fuel (Spec.base_transform.tf_dst u) = Spec.base_saturate.run_ok IT3 ->
    pf_respects_rows Fk1_eq_dec Gen2_eq_dec Sk2_eq_dec Gen3_eq_dec IT2 IT3 u ->
    pf_dec_fits
      (dI2 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst t)
                   (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst ot)))) R2 ->
    pf_dec_fits
      (dI3 fuel (Spec.pi_inst.pi_dec_collage (Spec.base_transform.tf_dst u)
                   (Spec.pi_inst.po_declared (Spec.pi_trans.pto_dst ou)))) R3 ->
    pf_respects_eq Gen2_eq_dec Sk2_eq_dec u R2 R3 ->
    Spec.pi_trans.pto_src oc = Spec.pi_trans.pto_src ot
    /\ Spec.pi_trans.pto_dst oc = Spec.pi_trans.pto_dst ou
    /\ pf_map_comp En2_eq_dec (Spec.pi_trans.pto_map ot) (Spec.pi_trans.pto_map ou)
       = inl (Spec.pi_trans.pto_map oc)
    /\ pf_vals_after Gen2_eq_dec Sk2_eq_dec u (Spec.pi_trans.pto_vals ot)
       = inl (Spec.pi_trans.pto_vals oc).
Proof. exact CqlCoq.Proofs.pi_functor.pi_functor_comp_proof. Qed.
Print Assumptions main_pi_functor_comp.

End M_pi_functor.

(* ------------------------------------------------------------------ *)
(* The universal property of Delta and Pi.  Statements: Spec/pi_universal_nodup.v *)
(* ------------------------------------------------------------------ *)
Module M_pi_universal_nodup.
Import List.
Import ListNotations.
Set Warnings "-register-all".
Import Spec.pi_universal_nodup.

(* Pi is right adjoint to Delta, on schemas that list no entity twice: a
   bijection between transforms J -> Pi_M(I) and transforms Delta_M(J) -> I,
   natural in J. (Spec/pi_universal.v, without the no-repeat hypothesis, is
   false; see README.) *)
Theorem main_pi_universal_nodup :
  forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK
          Obj Cls : Type)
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
         (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
         (SkJ_eq_dec  : forall x y : SkJ,  {x = y} + {x <> y})
         (GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y})
         (SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y})
         (Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y})
         (fk_var : V)
         (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
                 (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
         (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit
                    Empty_set Obj))
         (fuel size : nat)
         (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
         (IP : Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj)
         (o : Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
         (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
                 (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
         (fuelJ : nat)
         (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
         (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
         (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj),
    Spec.pi_universal.pu_enum_complete java_tys obj_test cls_enum ->
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_src M)) ->
    List.NoDup (Spec.base_schema.sch_ens (Spec.base_mapping.map_dst M)) ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    pun_bijection java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
      Sk_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec IP o JP JT DJ
    /\
    (forall (dK : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenK SkK Obj
                    (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenK SkK
                       Obj))
            (fuelK : nat)
            (KP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj)
            (KT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK
                    Obj)
            (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
            (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj),
       Spec.pi_universal.pu_setting_K java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenK_eq_dec
         SkK_eq_dec Obj_eq_dec M dK fuelK KP KT KA DK ->
       pun_natural_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
         Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec Gen_eq_dec
         Sk_eq_dec GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec Obj_eq_dec
         IP o JP JT JA DJ M KP KT KA DK).
Proof. exact CqlCoq.Proofs.pi_universal_nodup.pi_universal_nodup_proof. Qed.
Print Assumptions main_pi_universal_nodup.

End M_pi_universal_nodup.
