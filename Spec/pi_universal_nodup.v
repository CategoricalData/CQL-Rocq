(* Piece pi-universal-nodup: Pi is right adjoint to Delta, on schemas
   that list no entity twice.
   For a mapping M: S -> T, an S-instance I and a T-instance J,
   transforms J -> Pi_M(I) correspond one-to-one with transforms
   Delta_M(J) -> I (paper Prop. `Pidef`, Lean `adjPi`), naturally in J.

   This is the proposition pi_universal of pi_universal.v with two
   changes:
     1. two hypotheses added: no entity is listed twice in M's source
        schema S, and none twice in M's target schema T (List.NoDup on
        sch_ens of each), worded and placed as in pi_fk_sound.v. CQL
        reads a schema's entities into a set (SchExpRaw.java: ens =
        LocStr.set1(..), a LinkedHashSet), so a name written twice is
        kept once; the lists here are read by first match and cannot
        tell repeated copies apart.
     2. every judgment about terms of I made in the bijection and in
        naturality in J is read as in pi_inst_complete.v:
          - the sort of a term u of I: pic_sort, its sort in the theory
            of I's collage with the accepted external values of u
            declared;
          - u and v provably equal in I: pic_eq, provable in the theory
            of I's collage with some finite list of accepted external
            values declared (and those of u and v); that is, provable
            in the theory where every external value the class test
            accepts at a declared type is a constant.
        pi_universal.v reads them instead as pu_sortI / pu_eqI: the
        theory with only pi_inst.v's declared values (po_declared o)
        and those of the judged terms. Judgments about terms of J (the
        validity of k: J' -> J in naturality) are read as in
        pi_universal.v, unchanged.

   Change 2 is made by copying each definition of pi_universal.v that
   names pu_eqI or pu_sortI (directly, or through another such
   definition), with only that judgment changed; each copy is named
   pun_<its name without pu_> and says which original it copies.
   Everything else -- the reading of a transform J -> Pi_M(I) as data
   on Pi's tables (pu_hom), evaluation in Pi's tables (pu_eval), the map
   h |-> h^b (pu_flat), the rows of Pi (pu_row), precomposition
   (pu_precomp), the generic transform conditions (pu_tf_valid,
   pu_tf_same), the setting hypotheses (pu_enum_complete,
   pu_setting_pi, pu_setting_J, pu_setting_K) -- is pi_universal.v's,
   used by its full name.
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.pi_universal Spec.pi_inst_complete
  Spec.base_term Spec.base_schema Spec.base_mapping Spec.base_instance
  Spec.base_saturate Spec.base_decide Spec.base_collage
  Spec.base_term_type Spec.base_talg Spec.base_transform
  Spec.pi_inst Spec.delta_inst Spec.delta_trans.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

Section PiUniversalNodup.

  (* As in pi_universal.v's sections PiFlat and PiUniversal: V, Ty,
     Sym, Obj shared; En1, Fk1, Att1 those of S (M's source); En2, Fk2,
     Att2 those of T (M's target); Gen, Sk the generators and labelled
     nulls of I (on S); GenJ, SkJ those of J (on T); GenK, SkK those of
     J' (on T); Cls the classes of external types. *)
  Context {V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ GenK SkK
    Obj Cls : Type}.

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
  Variable GenK_eq_dec : forall x y : GenK, {x = y} + {x <> y}.
  Variable SkK_eq_dec  : forall x y : SkK,  {x = y} + {x <> y}.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.

  Local Abbreviation mp :=
    (Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj).
  Local Abbreviation tmI := (Spec.base_term.term V Ty Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation presI :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 Gen Sk Obj).
  Local Abbreviation presJ :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation presK :=
    (Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenK SkK Obj).
  Local Abbreviation tabJ :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj).
  Local Abbreviation tabK :=
    (Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenK SkK Obj).
  Local Abbreviation row := (Spec.delta_inst.delta_row En1).
  Local Abbreviation yJ := (Spec.base_talg.talg_gen SkJ Att2).
  Local Abbreviation yK := (Spec.base_talg.talg_gen SkK Att2).
  Local Abbreviation presD :=
    (Spec.base_instance.inst_pres V Ty En1 Sym Fk1 Att1 row yJ Obj).
  Local Abbreviation TFD :=
    (Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yJ Gen Sk Obj).
  Local Abbreviation TFK :=
    (Spec.base_transform.transform V Ty En2 Sym Fk2 Att2 GenK SkK GenJ SkJ Obj).
  Local Abbreviation out :=
    (Spec.pi_inst.pi_out V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj).
  Local Abbreviation hom := (Spec.pi_universal.pu_hom En2 GenJ SkJ tmI).
  Local Abbreviation homK := (Spec.pi_universal.pu_hom En2 GenK SkK tmI).
  Local Abbreviation val := (Spec.pi_universal.pu_val En2 tmI).

  (* The two judgments about terms of I, as in pi_inst_complete.v. *)
  Local Abbreviation eqI :=
    (Spec.pi_inst_complete.pic_eq java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       En1_eq_dec).
  Local Abbreviation sortI :=
    (Spec.pi_inst_complete.pic_sort java_tys obj_test V_eq_dec Ty_eq_dec
       Sym_eq_dec Fk1_eq_dec Att1_eq_dec Gen_eq_dec Sk_eq_dec Obj_eq_dec
       En1_eq_dec).

  (* pi_universal.v's definitions that make no judgment in I, used as
     they are. *)
  Local Abbreviation prow := (Spec.pi_universal.pu_row En2_eq_dec).
  Local Abbreviation flatJ :=
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       GenJ_eq_dec SkJ_eq_dec).
  Local Abbreviation flatK :=
    (Spec.pi_universal.pu_flat En1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
       GenK_eq_dec SkK_eq_dec).
  Local Abbreviation precomp :=
    (Spec.pi_universal.pu_precomp En2_eq_dec Fk2_eq_dec Att2_eq_dec
       GenJ_eq_dec SkJ_eq_dec GenK_eq_dec SkK_eq_dec).
  Local Abbreviation rowEq := (Spec.pi_universal.pu_row_eq_dec En1_eq_dec).
  Local Abbreviation yJEq :=
    (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkJ_eq_dec).
  Local Abbreviation yKEq :=
    (Spec.pi_universal.pu_yJ_eq_dec Att2_eq_dec SkK_eq_dec).

  (* ---------------------------------------------------------------- *)
  (* Transforms J -> Pi_M(I), and their equality.                      *)
  (* ---------------------------------------------------------------- *)

  (* Copy of pi_universal.v's pu_val_same, with pu_eqI IP o replaced
     by pic_eq IP (o is then not used and is left out). Two values are
     the same in Pi_M(I): the same row, or provably equal terms of I. *)
  Definition pun_val_same (IP : presI) (a b : val) : Prop :=
    match a, b with
    | Spec.pi_universal.pv_row r, Spec.pi_universal.pv_row r' => r = r'
    | Spec.pi_universal.pv_tm u, Spec.pi_universal.pv_tm u' => eqI IP u u'
    | _, _ => False
    end.

  (* Copy of pi_universal.v's pu_hom_valid, with pu_sortI IP o replaced
     by pic_sort IP and pu_val_same IP o by pun_val_same IP. The
     generators and labelled nulls of J are of types G and S, with
     equality G_eq_dec and S_eq_dec, so that the one definition serves
     at J (GenJ, SkJ) and at J' (GenK, SkK), as pi_universal.v's
     section variables GenJ, SkJ do for pu_hom_valid.
     h is a transform J -> Pi_M(I):
     - every generator g of J, of entity t, goes to a row (t, j) that
       Pi_M(I) has;
     - every labelled null of J, of type ty, goes to a term of I of
       sort ty;
     - every equation of J holds in Pi_M(I) under h. *)
  Definition pun_hom_valid {G S : Type}
      (G_eq_dec : forall x y : G, {x = y} + {x <> y})
      (S_eq_dec : forall x y : S, {x = y} + {x <> y})
      (IP : presI) (o : out)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 G S Obj)
      (h : Spec.pi_universal.pu_hom En2 G S tmI) : Prop :=
    (forall g t,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
       exists j alpha,
         Spec.base_saturate.key_lookup G_eq_dec g (Spec.pi_universal.ph_gens h)
           = Some (t, j)
         /\ prow o (t, j) = Some alpha) /\
    (forall s ty,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
       exists u,
         Spec.base_saturate.key_lookup S_eq_dec s (Spec.pi_universal.ph_sks h)
           = Some u
         /\ sortI IP u = Some (inl ty)) /\
    (forall e,
       In e (Spec.base_instance.inst_eqs JP) ->
       exists a b,
         Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
           G_eq_dec S_eq_dec o h (Spec.base_instance.ieq_lhs e)
           = Spec.pi_universal.pu_ok a /\
         Spec.pi_universal.pu_eval En2_eq_dec Fk2_eq_dec Att2_eq_dec
           G_eq_dec S_eq_dec o h (Spec.base_instance.ieq_rhs e)
           = Spec.pi_universal.pu_ok b /\
         pun_val_same IP a b).

  (* Copy of pi_universal.v's pu_hom_same, with pu_eqI IP o replaced by
     pic_eq IP (o is then not used and is left out). h1 and h2 are the
     same transform J -> Pi_M(I): the same row for every generator of
     J, provably equal values for every labelled null of J. *)
  Definition pun_hom_same (IP : presI) (JP : presJ) (h1 h2 : hom) : Prop :=
    (forall g t,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_gens JP) g t ->
       exists r,
         Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h1)
           = Some r /\
         Spec.base_saturate.key_lookup GenJ_eq_dec g (Spec.pi_universal.ph_gens h2)
           = Some r) /\
    (forall s ty,
       Spec.base_term_type.maps_to (Spec.base_instance.inst_sks JP) s ty ->
       exists u1 u2,
         Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h1)
           = Some u1 /\
         Spec.base_saturate.key_lookup SkJ_eq_dec s (Spec.pi_universal.ph_sks h2)
           = Some u2 /\
         eqI IP u1 u2).

  (* ---------------------------------------------------------------- *)
  (* Transforms Delta_M(J) -> I, and their equality.                   *)
  (* ---------------------------------------------------------------- *)

  (* Copy of pi_universal.v's pu_flat_valid_tf, with pu_sortI IP o and
     pu_eqI IP o replaced by pic_sort IP and pic_eq IP (o is then not
     used and is left out): f is a transform Delta_M(J) -> I. *)
  Definition pun_flat_valid_tf (IP : presI) (D : presD) (f : TFD) : Prop :=
    Spec.pi_universal.pu_tf_valid rowEq yJEq (sortI IP) (eqI IP) D IP f.

  (* Copy of pi_universal.v's pu_flat_same_tf, with pu_eqI IP o
     replaced by pic_eq IP (o is then not used and is left out): f1, f2
     are the same transform Delta_M(J) -> I. *)
  Definition pun_flat_same_tf (IP : presI) (D : presD) (f1 f2 : TFD) : Prop :=
    Spec.pi_universal.pu_tf_same rowEq yJEq (eqI IP) D f1 f2.

  (* ---------------------------------------------------------------- *)
  (* The claims.                                                       *)
  (* ---------------------------------------------------------------- *)

  (* Copy of pi_universal.v's pu_bijection, with pu_hom_valid,
     pu_hom_same, pu_flat_valid_tf and pu_flat_same_tf replaced by the
     pun_ copies above. In the setting (Pi_M(I) = o, Delta_M(J) = DJ):
     (1) h^b is a transform when h is;
     (2) equal h give equal h^b;
     (3) equal h^b come from equal h (one-to-one);
     (4) every transform Delta_M(J) -> I is some h^b (onto). *)
  Definition pun_bijection (IP : presI) (o : out) (JP : presJ) (JT : tabJ)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      : Prop :=
    let D := Spec.delta_inst.dlo_pres DJ in
    (forall h,
       pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h ->
       exists f, flatJ IP o JT D h = Spec.pi_universal.pu_ok f
                 /\ pun_flat_valid_tf IP D f)
    /\
    (forall h1 h2 f1 f2,
       pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h1 ->
       pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h2 ->
       pun_hom_same IP JP h1 h2 ->
       flatJ IP o JT D h1 = Spec.pi_universal.pu_ok f1 ->
       flatJ IP o JT D h2 = Spec.pi_universal.pu_ok f2 ->
       pun_flat_same_tf IP D f1 f2)
    /\
    (forall h1 h2 f1 f2,
       pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h1 ->
       pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h2 ->
       flatJ IP o JT D h1 = Spec.pi_universal.pu_ok f1 ->
       flatJ IP o JT D h2 = Spec.pi_universal.pu_ok f2 ->
       pun_flat_same_tf IP D f1 f2 ->
       pun_hom_same IP JP h1 h2)
    /\
    (forall f,
       pun_flat_valid_tf IP D f ->
       exists h f', pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h
         /\ flatJ IP o JT D h = Spec.pi_universal.pu_ok f'
         /\ pun_flat_same_tf IP D f' f).

  (* Copy of pi_universal.v's pu_natural_J, with pu_hom_valid (at J and
     at J') replaced by pun_hom_valid and pu_eqI IP o by pic_eq IP. The
     validity of k: J' -> J is judged in J's collage exactly as there
     (pu_sort_with / pu_eq_with on JP with no further values).
     Naturality in J: for a transform k: J' -> J whose Delta
     dk = Delta_M(k) finished, and a transform h: J -> Pi_M(I) whose
     h^b = f: h o k (pu_precomp) is found, is a transform J' -> Pi_M(I),
     its (h o k)^b is found, and (h o k)^b equals h^b o Delta_M(k): on
     every generator and labelled null of Delta_M(J'), the image under
     (h o k)^b is provably equal in I to f applied to its image under
     Delta_M(k). *)
  Definition pun_natural_J (IP : presI) (o : out) (JP : presJ) (JT : tabJ)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (M : mp) (KP : presK) (KT : tabK)
      (KA : Spec.base_talg.talg V Ty Sym SkK Att2 Obj)
      (DK : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkK Att2 Obj)
      : Prop :=
    forall (k : TFK) (h : hom) (f : TFD)
           (dk : Spec.delta_trans.delta_trans_out V Ty Sym En1 Fk1 Att1 SkK
                   SkJ Att2 Obj),
      Spec.pi_universal.pu_tf_valid GenK_eq_dec SkK_eq_dec
        (Spec.pi_universal.pu_sort_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
           En2_eq_dec JP [])
        (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
           En2_eq_dec JP [])
        KP JP k ->
      pun_hom_valid GenJ_eq_dec SkJ_eq_dec IP o JP h ->
      flatJ IP o JT (Spec.delta_inst.dlo_pres DJ) h = Spec.pi_universal.pu_ok f ->
      Spec.delta_trans.delta_trans V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2
        GenK SkK GenJ SkJ Obj V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
        Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
        GenK_eq_dec SkK_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec
        M k KT KA JT JA = Spec.delta_trans.dtr_ok dk ->
      exists (hk : homK)
             (fk : Spec.base_transform.transform V Ty En1 Sym Fk1 Att1 row yK
                     Gen Sk Obj),
        precomp o KP h k = Spec.pi_universal.pu_ok hk
        /\ pun_hom_valid GenK_eq_dec SkK_eq_dec IP o KP hk
        /\ flatK IP o KT (Spec.delta_inst.dlo_pres DK) hk
           = Spec.pi_universal.pu_ok fk
        /\ (forall r en,
              Spec.base_term_type.maps_to
                (Spec.base_instance.inst_gens (Spec.delta_inst.dlo_pres DK))
                r en ->
              exists w u1 u2,
                Spec.base_transform.tf_gen_img rowEq
                  (Spec.delta_trans.dto_trans dk) r = Some w
                /\ Spec.base_transform.tf_gen_img rowEq fk r = Some u1
                /\ Spec.base_transform.tf_apply rowEq yJEq f w
                   = inl u2
                /\ eqI IP u1 u2)
        /\ (forall y ty,
              Spec.base_term_type.maps_to
                (Spec.base_instance.inst_sks (Spec.delta_inst.dlo_pres DK))
                y ty ->
              exists w u1 u2,
                Spec.base_transform.tf_sk_img yKEq
                  (Spec.delta_trans.dto_trans dk) y = Some w
                /\ Spec.base_transform.tf_sk_img yKEq fk y = Some u1
                /\ Spec.base_transform.tf_apply rowEq yJEq f w
                   = inl u2
                /\ eqI IP u1 u2).

End PiUniversalNodup.

(* ------------------------------------------------------------------ *)
(* The statement.                                                      *)
(* ------------------------------------------------------------------ *)

(* For a mapping M: S -> T with no entity listed twice in S or in T,
   an S-instance I and a T-instance J: whenever the class listing is
   complete, Pi_M(I) finished (answer o) and Delta_M(J) finished
   (answer DJ), h |-> h^b is a bijection, up to equality, between
   transforms J -> Pi_M(I) and transforms Delta_M(J) -> I; and it is
   natural in J: for every J' whose Delta_M(J') finished and every
   transform k: J' -> J, (h o k)^b = h^b o Delta_M(k). Judgments in I
   are pic_sort / pic_eq (pun_bijection, pun_natural_J). *)
Definition pi_universal_nodup : Prop :=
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
