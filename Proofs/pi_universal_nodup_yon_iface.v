(* Interface for the shared "Yoneda comparison" of piece
   pi-universal-nodup: y(t)'s saturated tables against J's.
   Three closed Props, Definitions only, no proofs. They are used by
   three steps of Proofs/pi_universal_nodup_iface.v:
     pun_step_claim3_rows, pun_step_onto_HB, pun_step_onto_HS.

   The comparison in words. y(t) (Spec.pi_repr.repr_pres over T =
   map_dst M, generator tt of entity t, no equations) has tables
   YT = pp_ytab P for the part P of Pi_M(I) at t (pu_part o t = Some P;
   Proofs.pi_fk_path_comp_reduce.pfc_part_facts gives
   repr_tables... dY fuel (map_dst M) tt t = rr_ok YT). Every row of YT
   is a path p applied to tt (Spec.pi_repr.repr_rows_are_paths). For a
   path u of J ending at t (pun_path, e.g. u = t_gen g for a generator
   g of J at t), grafting (pun_graft u: tt.p becomes u.p) is the
   transform y(t) -> J sending tt to u, so
     (Y1) pun_yon_row:  each row of YT grafts to a path of J that has a
          J row (provably equal representative);
     (Y2) pun_yon_nf:   what YT says is equal (talg_nf of a path is the
          row whose representative is w) is provably equal in J after
          grafting;
     (Y3) pun_yon_J_rows_unique: J's tables follow provable equality:
          two rows of JT with provably equal representatives are one.
   Hypotheses: only the parts of the setting each fact needs
   (pu_setting_pi for the part and for dY answering rightly,
   pu_setting_J for J's saturation and dJ answering rightly). The steps
   carry more (pu_enum_complete, NoDup of both entity lists); they are
   not needed here.

   Hand checks of each Prop on two small cases are in the comment above
   it: (A) T with entities t, t' and one fk f: t -> t', no equations,
   J with one generator g: t, so JT has rows g (at t) and f(g) (at t');
   (B) T with one entity t and no fks, J with generators g1, g2: t and
   the equation g1 = g2, so JT has one row, representative g1 (say).
   In both, y(t) for the relevant t has rows tt and (in A) f(tt);
   in (A) y(t') has the one row tt.

   Nothing here is assumed: this file has only Definitions. *)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.pi_universal_nodup Spec.pi_universal
  Spec.pi_inst Spec.pi_repr Spec.base_term Spec.base_schema
  Spec.base_mapping Spec.base_instance Spec.base_saturate Spec.base_decide
  Spec.base_collage Spec.base_term_type Spec.base_talg
  Spec.delta_inst
  Proofs.pi_universal_nodup_onto Proofs.pi_universal_nodup_iface.
Set Warnings "-register-all".

(* ================================================================== *)
(* (Y1) Rows of y(t) graft to rows of J.                               *)
(* ================================================================== *)

(* pun_yon_row. Plain words: let u be a path of J ending at t and P the
   part of Pi_M(I) at t. Every row x' of y(t)'s tables (entity e,
   representative w) grafts onto u: pun_graft u w = Some u', u' is a
   path of J ending at e, and J has a row x at e whose representative rx
   is provably equal to u' in J (pu_eq_with JP []).
   Used by:
     - pun_step_onto_HB (u = t_gen g): defines T_g at each generator
       (s, x') of Delta_M(y t) (x' a row of y(t) at M(s), from
       Proofs.delta_inst_valid.delta_inst_rows_proof) as f(s, x), and
       at each null x'.att as f(x.att); it gives exactly the witnesses
       w, u', x, rx of pun_inv's two clauses; (s, x) is a generator of
       Delta_M(J) because x is at entity e = M(s).
     - pun_step_claim3_rows (u = t_gen g): names the J row x of
       g.(repr x'); h_i^b(s, x) is then compared with alpha_i(s, x')
       through pun_eval_sound_wide (rx ~ u') and Pi's fk table along the
       path of x' (pi_fk_target_sound / pfc_reach, ytab_nf_repr).
     - pun_step_onto_HS: not needed (the J row comes with pun_inv_e).
   Comes from: pfc_part_facts (YT = repr tables of y(t)),
   Proofs.pi_repr's repr_rows_are_paths_proof (w = fk_path p (t_gen tt),
   fk_path_end (map_dst M) t p = Some e), pun_graft of fk_path p tt is
   fk_path p u (induction on p), pun_path extended along p (fks_from vs
   fk_path_end: same first entry), u' is pres_en_term of sort e in J
   (sort of a pun_path; cf. pun_ent_on in _base.v, the other way round),
   Proofs.base_saturate_correct.saturate_correct_proof on J (dJ right,
   via declare_monotone_nil_proof as in pun_repr_on) for sat_nf JT u' =
   x with In (x, (e, rx)) and pres_provable u' rx, NoDup of row ids for
   sat_repr JT x = Some rx, and pres_provable -> pu_eq_with JP [] (u',
   rx entity terms: no external values; declare_monotone).
   Size: ~200 lines (the sort of a pun_path term in J ~80 of them).
   Hand check (A), u = g, t: row 0 of y(t) = tt (at t): graft g, a path
   at t, J row g, refl. Row 1 = f(tt) at t': graft f(g), path at t',
   J row f(g), refl. u = f(g) at t': y(t') has row tt only; graft f(g),
   J row f(g). (B), u = g2: y(t) has row tt; graft g2; J's one row has
   representative g1 and g2 = g1 is provable (J's equation). Holds. *)
Definition pun_yon_row : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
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
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) (t : En2)
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (x' : nat) (e : En2)
      (w : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u t ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    In (x', (e, w)) (Spec.base_saturate.sat_rows (Spec.pi_inst.pp_ytab P)) ->
    exists u' x rx,
      Proofs.pi_universal_nodup_iface.pun_graft u w = Some u'
      /\ (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u' e
      /\ In (x, (e, rx)) (Spec.base_saturate.sat_rows JT)
      /\ Spec.base_saturate.sat_repr JT x = Some rx
      /\ (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u' rx.

(* ================================================================== *)
(* (Y2) Equality in y(t)'s tables gives provable equality in J.        *)
(* ================================================================== *)

(* pun_yon_nf. Plain words: let u be a path of J ending at t and P the
   part at t. If a path p from t (ending at e in T) applied to tt is
   read by y(t)'s tables as the row x (talg_nf), and x's representative
   is w, then both graft onto u and the two grafts are provably equal
   in J: u.p = u.(w's path).
   Used by:
     - pun_step_onto_HS: a' is alpha precomposed with Delta_M(y fk)
       (pi_fk_target_sound / pi_fk_row), so a' at (s, x'') is alpha at
       (s, x) with x = talg_nf YT (pi_shift fk w''), w'' = repr x'' in
       y(t'). Take p = fk:: p'' (w'' = fk_path p'' tt, so
       pi_shift fk w'' = fk_path (fk:: p'') tt); Y2 gives
       graft u (pi_shift fk w'') ~ graft u w in J. With the small
       syntactic fact pun_graft (t_fk fk u) w'' = pun_graft u
       (pi_shift fk w'') and pu_eq_with transitivity (Spec/
       pu_eq_with_trans; all entity terms, no values declared), pun_inv
       at a' reuses the J row x_J of pun_inv at a. Same for nulls.
     - pun_step_onto_HB: validity of T_g on Delta_M(y t)'s foreign-key
       equations: (s, x').fk1 = (s', x''), x'' the row of the M(fk1)
       path applied to repr x'; Y2 makes g.(that path) ~ g.(repr x'')
       in J (then Y3 identifies J's rows).
   Comes from: pfc_part_facts and pfc_dY_right_nil (dY answers rightly
   on y(t)'s entity collage), Proofs.base_saturate_correct.
   saturate_correct_proof on y(t) (fk_path p tt is pres_en_term at e;
   sat_nf = talg_nf, Proofs.ytab_nf_compose_b.yb_nf; so it is
   pres_provable in y(t) to w), then Proofs.prov_eq_transform_cong.
   prov_eq_transform_cong_proof on the transform y(t) -> J with tt |-> u
   (Build_transform (repr_pres (map_dst M) tt t) JP [(tt, u)] []; valid:
   u has sort t in J, no nulls, no equations; same schema by
   inst_sch JP = map_dst M), tf_apply of a path = pun_graft, and
   pres_provable -> pu_eq_with JP [] (declare_monotone).
   Compare Proofs.pi_fk_sound_u1.u1_core, which does the y(t) half.
   Size: ~250 lines (tf_apply = graft on paths ~60, the transform's
   validity ~80).
   Hand check (A), u = g, t, p = [f]: talg_nf YT f(tt) = row 1, repr
   f(tt); grafts f(g), f(g): refl. p = []: row 0, repr tt; g, g.
   Variant of (A) with f: t -> t and the schema equation f(f(x)) = x:
   y(t) has rows tt, f(tt); p = [f; f] is read as row 0, repr tt;
   grafts f(f(g)) and g, provable in J by the schema equation. (B),
   u = g2, p = []: g2, g2. Holds. *)
Definition pun_yon_nf : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (cls_enum : Cls -> option (list Obj))
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
      (Sk_eq_dec : forall x y : Sk, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (fk_var : V)
      (dI : Spec.base_decide.decider V Ty En1 Sym Fk1 Att1 Gen Sk Obj
              (Spec.base_collage.collage V Ty En1 Sym Fk1 Att1 Gen Sk Obj))
      (dY : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 unit Empty_set Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 unit Empty_set Obj))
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
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (u : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj) (t : En2)
      (P : Spec.pi_inst.pi_part V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Gen Sk Obj)
      (p : list Fk2) (e : En2) (x : nat)
      (w : Spec.base_term.term V Ty Sym Fk2 Att2 unit Empty_set Obj),
    Spec.pi_universal.pu_setting_pi java_tys obj_test cls_enum V_eq_dec Ty_eq_dec Sym_eq_dec
      En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec
      Gen_eq_dec Sk_eq_dec Obj_eq_dec fk_var dI dY fuel size M IP o ->
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    (Proofs.pi_universal_nodup_onto.pun_path En2_eq_dec Fk2_eq_dec M JP) u t ->
    Spec.pi_universal.pu_part En2_eq_dec o t = Some P ->
    Spec.pi_repr.fk_path_end En2_eq_dec Fk2_eq_dec (Spec.base_mapping.map_dst M) t p
      = Some e ->
    Spec.base_talg.talg_nf Fk2_eq_dec Spec.pi_inst.pi_unit_eq_dec (Spec.pi_inst.pp_ytab P)
      (Spec.pi_repr.fk_path p
         (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt))
      = Some x ->
    Spec.base_saturate.sat_repr (Spec.pi_inst.pp_ytab P) x = Some w ->
    exists u1 u2,
      Proofs.pi_universal_nodup_iface.pun_graft u
        (Spec.pi_repr.fk_path p
           (@Spec.base_term.t_gen V Ty Sym Fk2 Att2 unit Empty_set Obj tt))
        = Some u1
      /\ Proofs.pi_universal_nodup_iface.pun_graft u w = Some u2
      /\ (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) u1 u2.

(* ================================================================== *)
(* (Y3) J's tables follow provable equality.                           *)
(* ================================================================== *)

(* pun_yon_J_rows_unique. Plain words: two rows of J's tables whose
   representatives are provably equal in J (pu_eq_with JP []) are the
   same row.
   Used by:
     - pun_step_onto_HB: validity of T_g. f is valid on Delta_M(J), so
       f((s, x).fk1) ~ f(s', y) with y = sat_fk JT (M fk1 path) x; Y2
       and the fk clause of J's sat_presents make repr y and the J row
       x'' chosen for x'' (by Y1) both ~ g.(path of x''), so y = x''
       by Y3, and T_g's image of the equation is f's image of one of
       Delta_M(J)'s equations. Same for the attribute nulls x'.att.
     - pun_step_claim3_rows, pun_step_onto_HS: not needed (pun_inv
       quantifies the J row existentially, and pun_eval_sound_wide
       absorbs the choice).
   (pun_step_onto_HRG's comment asks for the same fact.)
   Comes from: Proofs.base_saturate_correct.saturate_correct_proof on J
   (fourth clause of sat_presents: pres_provable r1 r2 -> x1 = x2), dJ
   answering rightly (pu_setting_J, declare_monotone_nil_proof as in
   pun_repr_on), and pu_eq_with JP [] -> pres_provable for the
   representatives (entity terms with no external values: the declared
   list is empty, pi_dec_collage JP [] is J's collage).
   Size: ~70 lines.
   Hand check (A): JT's rows g, f(g) have different entities and are
   not provably equal: vacuous; x1 = x2 = 0: trivial. (B): one row;
   any two rows are it. Variant of (B) without the equation: rows g1,
   g2, and g1 = g2 is not provable, so vacuous. Holds. *)
Definition pun_yon_J_rows_unique : Prop :=
    forall (V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 GenJ SkJ Obj Cls : Type)
      (java_tys : list (Ty * Cls))
      (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
      (V_eq_dec : forall x y : V, {x = y} + {x <> y})
      (Ty_eq_dec : forall x y : Ty, {x = y} + {x <> y})
      (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
      (En1_eq_dec : forall x y : En1, {x = y} + {x <> y})
      (Fk1_eq_dec : forall x y : Fk1, {x = y} + {x <> y})
      (Att1_eq_dec : forall x y : Att1, {x = y} + {x <> y})
      (En2_eq_dec : forall x y : En2, {x = y} + {x <> y})
      (Fk2_eq_dec : forall x y : Fk2, {x = y} + {x <> y})
      (Att2_eq_dec : forall x y : Att2, {x = y} + {x <> y})
      (GenJ_eq_dec : forall x y : GenJ, {x = y} + {x <> y})
      (SkJ_eq_dec : forall x y : SkJ, {x = y} + {x <> y})
      (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
      (M : Spec.base_mapping.mapping V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj)
      (dJ : Spec.base_decide.decider V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj
              (Spec.base_collage.collage V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj))
      (fuelJ : nat)
      (JP : Spec.base_instance.inst_pres V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JT : Spec.base_saturate.sat_tables V Ty En2 Sym Fk2 Att2 GenJ SkJ Obj)
      (JA : Spec.base_talg.talg V Ty Sym SkJ Att2 Obj)
      (DJ : Spec.delta_inst.delta_out V Ty Sym En1 Fk1 Att1 SkJ Att2 Obj)
      (x1 x2 : nat) (e1 e2 : En2)
      (r1 r2 : Spec.base_term.term V Ty Sym Fk2 Att2 GenJ SkJ Obj),
    Spec.pi_universal.pu_setting_J java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec
      Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec
      SkJ_eq_dec Obj_eq_dec M dJ fuelJ JP JT JA DJ ->
    In (x1, (e1, r1)) (Spec.base_saturate.sat_rows JT) ->
    In (x2, (e2, r2)) (Spec.base_saturate.sat_rows JT) ->
    (Spec.pi_universal.pu_eq_with java_tys obj_test V_eq_dec Ty_eq_dec Sym_eq_dec Fk2_eq_dec Att2_eq_dec GenJ_eq_dec SkJ_eq_dec Obj_eq_dec En2_eq_dec JP []) r1 r2 ->
    x1 = x2.
