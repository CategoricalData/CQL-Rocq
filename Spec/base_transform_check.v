(* Piece base-transform-check: the equation part of checking a transform
   (CQL: the end of Transform.validate, run on a literal transform).
   The input is the record `transform` of base_transform.v, the switch
   dont_validate_unsafe, and the target instance's decider as CQL holds
   it (dst().dp()). For each equation  a = b  of the source instance the
   two sides are translated (tf_apply of base_transform.v, CQL: trans).
   Then, in CQL's order:
     pass 1, always run, every source equation in order: translate a,
        translate b, take the sort of each translation in the target
        (tsh_type of base_transform_shape.v, CQL: dst().type); the two
        sorts must be the same ("Equation... has two different types");
     pass 2, run only when the switch is off, every source equation in
        order: the same translations and target sorts again, the two
        sides' sorts in the source (CQL: src().type) must be the same,
        the target sort of the translated left side must be the source
        sort of the left side, and the target's decider, asked in the
        empty context, must answer "equal" ("Source instance equation
... which is not provable in the target instance").
   The first complaint met is returned. Also here: the switch for a
   literal transform (its own option over the program's, default
   false), the check run after the shape check, the conditions stated
   without computing anything (for any relation on translated pairs;
   with provability in the target this is the paper's "respects the
   equations"), and CQL's refusal text, given printers.
   Not here: the shape check (base-transform-shape, run first); the
   checks on the two instances themselves; which decider the target is
   given, and saturation (the base-decide and base-saturate rows);
   reading an option's text as a boolean; how terms and instances are
   printed.*)

From Stdlib Require Import List String Ascii.
Import ListNotations.
From CqlCoq Require Import Spec.base_sig Spec.base_term Spec.base_term_type
  Spec.base_typeside Spec.base_schema Spec.base_instance Spec.base_transform
  Spec.base_decide Spec.base_transform_shape.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* ------------------------------------------------------------------ *)
(* The switch.                                                         *)
(* ------------------------------------------------------------------ *)

(* The value of dont_validate_unsafe a literal transform is checked
   with.  CQL: TransExpRaw.eval0 builds new CqlOptions(options,
   env.defaults), a copy of the program's options with the transform's
   own put over them, and reads getOrDefault(dont_validate_unsafe):
   the transform's own value if its block gives one, else the program's,
   else the default false.  The two values are given already read as
   booleans (None: the block does not name the option). *)
Definition tf_dont_validate (prog_val own_val : option bool) : bool :=
  match own_val with
  | Some b => b
  | None =>
      match prog_val with
      | Some b => b
      | None => false
      end
  end.

(* ------------------------------------------------------------------ *)
(* The check.                                                          *)
(* ------------------------------------------------------------------ *)

Section TransformCheck.

  (* What a transform is built from (see base_transform.v), and Cls, the
     class of an external type, LEFT OPEN as in base_term_type.v. *)
  Variables V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type.

  Local Abbreviation TF  := (transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj).
  Local Abbreviation stm := (inst_term V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation dtm := (inst_term V Ty Sym Fk Att Gen2 Sk2 Obj).
  Local Abbreviation ieq := (inst_eq V Ty Sym Fk Att Gen1 Sk1 Obj).
  Local Abbreviation srt := (sort Ty En).
  Local Abbreviation sreason :=
    (type_reason V Ty En Sym Fk Att Gen1 Sk1 Obj Cls).
  Local Abbreviation dreason :=
    (type_reason V Ty En Sym Fk Att Gen2 Sk2 Obj Cls).
  Local Abbreviation miss := (tf_missing Gen1 Sk1).
  (* The target's decider, built (or refused when built): questions
     are about target instance terms. CQL: dst().dp(). *)
  Local Abbreviation dst_dp :=
    (built V Ty En Sym Fk Att Gen2 Sk2 Obj).

  (* The external types and the test of an external value, passed in as
     for base_transform_shape.v (CQL: schema().typeSide.js). *)
  Variable java_tys : list (Ty * Cls).
  Variable obj_test : Cls -> Obj -> obj_verdict.

  Variable V_eq_dec    : forall x y : V,    {x = y} + {x <> y}.
  Variable Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y}.
  Variable En_eq_dec   : forall x y : En,   {x = y} + {x <> y}.
  Variable Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y}.
  Variable Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y}.
  Variable Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y}.
  Variable Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y}.
  Variable Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y}.
  Variable Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y}.
  Variable Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y}.

  (* What src().type hands to Term.type besides the two (empty)
     contexts: the source schema's typeside types and symbols, the
     external types, the source schema's entities, attributes and
     foreign keys, and the source's generators and labelled nulls.
     CQL: Instance.type. *)
  Definition tfc_src_decls (T : TF) : term_decls Ty En Sym Fk Att Gen1 Sk1 Cls :=
    Build_term_decls (ts_sig (sch_ts (inst_sch (tf_src T)))) java_tys
      (sch_ens (inst_sch (tf_src T))) (sch_atts (inst_sch (tf_src T)))
      (sch_fks (inst_sch (tf_src T)))
      (inst_gens (tf_src T)) (inst_sks (tf_src T)).

  (* The sort of a term of the source instance.  CQL: src().type. *)
  Definition tfc_src_type (T : TF) (t : stm)
    : type_result V Ty En Sym Fk Att Gen1 Sk1 Obj Cls :=
    term_type obj_test (tfc_src_decls T) [] []
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen1_eq_dec Sk1_eq_dec t.

  (* The sort of a term of the target instance.  CQL: dst().type.
     tsh_type of base_transform_shape.v, unchanged. *)
  Definition tfc_dst_type (T : TF) (u : dtm)
    : type_result V Ty En Sym Fk Att Gen2 Sk2 Obj Cls :=
    tsh_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u.

  (* A source term carried over.  CQL: trans. *)
  Definition tfc_trans (T : TF) (t : stm) : dtm + miss :=
    tf_apply Gen1_eq_dec Sk1_eq_dec T t.

  (* Are two sorts the same?  CQL: Chc.equals. *)
  Definition tfc_sort_eqb (s1 s2 : srt) : bool :=
    sort_eqb Ty_eq_dec En_eq_dec s1 s2.

  (* Asking the target's decider, as validate does:
     dst().dp().eq(null, lhs, rhs), the null context being the empty
     list. *)
  Definition tfc_ask (dp : dst_dp) (l r : dtm) : decide_answer :=
    ask dp [] l r.

  (* Which side of an equation. *)
  Inductive tfc_side : Type := tside_lhs | tside_rhs.

  Definition side_term (sd : tfc_side) (e : ieq) : stm :=
    match sd with
    | tside_lhs => ieq_lhs e
    | tside_rhs => ieq_rhs e
    end.

  (* Why a transform is refused by this check. Each names the source
     equation concerned. *)
  Inductive tfc_error : Type :=
  (* Pass 1 (and the start of pass 2, which repeats it). *)
  | tce_trans (e : ieq) (sd : tfc_side) (m : miss)
      (* that side of e cannot be carried over: a generator or labelled
         null in it has no image (CQL: trans meets a null image) *)
  | tce_dst_type (e : ieq) (sd : tfc_side) (w : dtm) (r : dreason)
      (* the translation of that side of e has no sort in the target:
         Term.type stops at w for r (CQL: dst().type throws) *)
  | tce_two_types (e : ieq) (sl sr : srt)
      (* the two translated sides have the different target sorts sl
         and sr (CQL: "Equation... has two different types"; in pass
         2, "(Target) Cannot equate terms at different type") *)
  (* Pass 2 only. *)
  | tce_src_type (e : ieq) (sd : tfc_side) (w : stm) (r : sreason)
      (* that side of e has no sort in the source (CQL: src().type
         throws) *)
  | tce_source_types (e : ieq) (sa sb : srt)
      (* the two sides of e have the different source sorts sa and sb
         (CQL: "(Source) Cannot equate terms at different type") *)
  | tce_source_target (e : ieq) (st ss : srt)
      (* the translated left side has target sort st and the left side
         has source sort ss, st <> ss (CQL: "(Source/Target) Cannot
         equate terms at different type") *)
  | tce_not_provable (e : ieq) (l r : dtm)
      (* e translates to l = r and the target's decider answers "not
         equal" (CQL: "Source instance equation... which is not
         provable in the target instance") *)
  | tce_undecided (e : ieq) (l r : dtm) (why : decide_reason).
      (* e translates to l = r and the target's decider did not decide,
         or was refused when built (CQL: an exception from dp().eq) *)

  (* The answer of the check. *)
  Inductive tfc_result : Type :=
  | tfc_ok
      (* the switch was off; both passes ran without complaint *)
  | tfc_types_only
      (* the switch was on; pass 1 ran without complaint and pass 2
         was skipped *)
  | tfc_bad (err : tfc_error).

  (* Pass 1 for one equation: both translations and their target sorts,
     in Java's order (translate a, translate b, sort of a's translation,
     sort of b's translation, compare). The answer is the two
     translations and their common sort, or the complaint. *)
  Definition tfc_pass1_one (T : TF) (e : ieq)
    : (dtm * dtm * srt) + tfc_error :=
    match tfc_trans T (ieq_lhs e) with
    | inr m => inr (tce_trans e tside_lhs m)
    | inl l =>
    match tfc_trans T (ieq_rhs e) with
    | inr m => inr (tce_trans e tside_rhs m)
    | inl r =>
    match tfc_dst_type T l with
    | type_bad w why => inr (tce_dst_type e tside_lhs w why)
    | type_ok sl =>
    match tfc_dst_type T r with
    | type_bad w why => inr (tce_dst_type e tside_rhs w why)
    | type_ok sr =>
        if tfc_sort_eqb sl sr then inl (l, r, sl)
        else inr (tce_two_types e sl sr)
    end end end end.

  (* Pass 2 for one equation: pass 1's steps again (CQL recomputes
     trans and dst().type), then the source sorts of a and b, the
     comparison of the target sort of l with the source sort of a, and
     the decider. *)
  Definition tfc_pass2_one (dp : dst_dp) (T : TF) (e : ieq)
    : option tfc_error :=
    match tfc_pass1_one T e with
    | inr err => Some err
    | inl (l, r, st) =>
    match tfc_src_type T (ieq_lhs e) with
    | type_bad w why => Some (tce_src_type e tside_lhs w why)
    | type_ok sa =>
    match tfc_src_type T (ieq_rhs e) with
    | type_bad w why => Some (tce_src_type e tside_rhs w why)
    | type_ok sb =>
        if tfc_sort_eqb sa sb then
          if tfc_sort_eqb st sa then
            match tfc_ask dp l r with
            | d_equal => None
            | d_not_equal => Some (tce_not_provable e l r)
            | d_undecided why => Some (tce_undecided e l r why)
            end
          else Some (tce_source_target e st sa)
        else Some (tce_source_types e sa sb)
    end end end.

  (* The first complaint of pass 1 along the equations, in order. *)
  Fixpoint tfc_pass1 (T : TF) (l : list ieq) : option tfc_error :=
    match l with
    | [] => None
    | e :: l' =>
        match tfc_pass1_one T e with
        | inr err => Some err
        | inl _ => tfc_pass1 T l'
        end
    end.

  (* The first complaint of pass 2 along the equations, in order. *)
  Fixpoint tfc_pass2 (dp : dst_dp) (T : TF) (l : list ieq)
    : option tfc_error :=
    match l with
    | [] => None
    | e :: l' =>
        match tfc_pass2_one dp T e with
        | Some err => Some err
        | None => tfc_pass2 dp T l'
        end
    end.

  (* The check.  CQL: the end of Transform.validate(dontValidateEqs),
     with dp = dst().dp() and the equations src().eqs. Every step goes
     down a list or a term once, and the decider is asked a fixed number
     of times; there is no step limit (the decider carries its own). *)
  Definition tf_eqs_check (dont_validate : bool) (dp : dst_dp) (T : TF)
    : tfc_result :=
    match tfc_pass1 T (inst_eqs (tf_src T)) with
    | Some err => tfc_bad err
    | None =>
        if dont_validate then tfc_types_only
        else
          match tfc_pass2 dp T (inst_eqs (tf_src T)) with
          | Some err => tfc_bad err
          | None => tfc_ok
          end
    end.

  (* ---------------------------------------------------------------- *)
  (* The conditions, stated without computing anything.               *)
  (* ---------------------------------------------------------------- *)

  (* The two sides of e carry over to l and r. *)
  Definition tfc_images (T : TF) (e : ieq) (l r : dtm) : Prop :=
    tfc_trans T (ieq_lhs e) = inl l /\ tfc_trans T (ieq_rhs e) = inl r.

  (* Pass 1's condition for e: both sides carry over, and the two
     translations have one and the same sort in the target. *)
  Definition tfc_eq_types_agree (T : TF) (e : ieq) : Prop :=
    exists l r s, tfc_images T e l r
      /\ tfc_dst_type T l = type_ok s /\ tfc_dst_type T r = type_ok s.

  (* CQL's whole condition for e: both sides carry over, the two
     translations, and the two sides in the source, all have one and
     the same sort, and the target's decider answers "equal". *)
  Definition tfc_eq_holds_cql (dp : dst_dp) (T : TF) (e : ieq) : Prop :=
    exists l r s, tfc_images T e l r
      /\ tfc_dst_type T l = type_ok s /\ tfc_dst_type T r = type_ok s
      /\ tfc_src_type T (ieq_lhs e) = type_ok s
      /\ tfc_src_type T (ieq_rhs e) = type_ok s
      /\ tfc_ask dp l r = d_equal.

  (* T respects the source equations under R: every source equation
     a = b carries over to a pair l, r related by R. With R the
     provable equality of the target (typeside, schema and target
     instance equations, all terms ground) this is the paper's
     condition u[x:=t] ~=_{E u E''} v[x:=t] for each equation u = v of
     E' (def:presented_algebra, Lean AlgPresentation.Hom); with R "the
     target's decider answers equal" it is CQL's. *)
  Definition tf_respects_eqs (R : dtm -> dtm -> Prop) (T : TF) : Prop :=
    forall e, In e (inst_eqs (tf_src T)) ->
      exists l r, tfc_images T e l r /\ R l r.

  (* The equation a complaint is about. *)
  Definition tfc_error_eq (err : tfc_error) : ieq :=
    match err with
    | tce_trans e _ _ | tce_dst_type e _ _ _ | tce_two_types e _ _
    | tce_src_type e _ _ _ | tce_source_types e _ _
    | tce_source_target e _ _ | tce_not_provable e _ _
    | tce_undecided e _ _ _ => e
    end.

  (* Is the complaint one that only pass 2 makes? *)
  Definition tfc_error_pass2 (err : tfc_error) : bool :=
    match err with
    | tce_trans _ _ _ | tce_dst_type _ _ _ _ | tce_two_types _ _ _ => false
    | _ => true
    end.

  (* When a complaint is true of the transform T and the decider dp.
     Each case also says the steps before it in Java's order passed. *)
  Definition tfc_error_holds (dp : dst_dp) (T : TF) (err : tfc_error)
    : Prop :=
    In (tfc_error_eq err) (inst_eqs (tf_src T)) /\
    match err with
    | tce_trans e tside_lhs m => tfc_trans T (ieq_lhs e) = inr m
    | tce_trans e tside_rhs m =>
        (exists l, tfc_trans T (ieq_lhs e) = inl l)
        /\ tfc_trans T (ieq_rhs e) = inr m
    | tce_dst_type e tside_lhs w why =>
        exists l r, tfc_images T e l r
          /\ tfc_dst_type T l = type_bad w why
    | tce_dst_type e tside_rhs w why =>
        exists l r sl, tfc_images T e l r
          /\ tfc_dst_type T l = type_ok sl
          /\ tfc_dst_type T r = type_bad w why
    | tce_two_types e sl sr =>
        exists l r, tfc_images T e l r
          /\ tfc_dst_type T l = type_ok sl
          /\ tfc_dst_type T r = type_ok sr /\ sl <> sr
    | tce_src_type e tside_lhs w why =>
        tfc_eq_types_agree T e
        /\ tfc_src_type T (ieq_lhs e) = type_bad w why
    | tce_src_type e tside_rhs w why =>
        tfc_eq_types_agree T e
        /\ (exists sa, tfc_src_type T (ieq_lhs e) = type_ok sa)
        /\ tfc_src_type T (ieq_rhs e) = type_bad w why
    | tce_source_types e sa sb =>
        tfc_eq_types_agree T e
        /\ tfc_src_type T (ieq_lhs e) = type_ok sa
        /\ tfc_src_type T (ieq_rhs e) = type_ok sb /\ sa <> sb
    | tce_source_target e st ss =>
        (exists l r, tfc_images T e l r
           /\ tfc_dst_type T l = type_ok st /\ tfc_dst_type T r = type_ok st)
        /\ tfc_src_type T (ieq_lhs e) = type_ok ss
        /\ tfc_src_type T (ieq_rhs e) = type_ok ss /\ st <> ss
    | tce_not_provable e l r =>
        (exists s, tfc_images T e l r
           /\ tfc_dst_type T l = type_ok s /\ tfc_dst_type T r = type_ok s
           /\ tfc_src_type T (ieq_lhs e) = type_ok s
           /\ tfc_src_type T (ieq_rhs e) = type_ok s)
        /\ tfc_ask dp l r = d_not_equal
    | tce_undecided e l r why =>
        (exists s, tfc_images T e l r
           /\ tfc_dst_type T l = type_ok s /\ tfc_dst_type T r = type_ok s
           /\ tfc_src_type T (ieq_lhs e) = type_ok s
           /\ tfc_src_type T (ieq_rhs e) = type_ok s)
        /\ tfc_ask dp l r = d_undecided why
    end.

  (* ---------------------------------------------------------------- *)
  (* The check run after the shape check, as Transform.validate runs   *)
  (* its parts (the shape refusals come first).                        *)
  (* ---------------------------------------------------------------- *)

  Variables TE IM OK OV NM RT : Type.
  Variable Obj_eq_dec  : forall x y : Obj,  {x = y} + {x <> y}.
  Variable TE_eq_dec   : forall x y : TE,   {x = y} + {x <> y}.
  Variable IM_eq_dec   : forall x y : IM,   {x = y} + {x <> y}.
  Variable OK_eq_dec   : forall x y : OK,   {x = y} + {x <> y}.
  Variable OV_eq_dec   : forall x y : OV,   {x = y} + {x <> y}.
  Variable NM_eq_dec   : forall x y : NM,   {x = y} + {x <> y}.
  Variable RT_eq_dec   : forall x y : RT,   {x = y} + {x <> y}.

  Inductive tf_check_result : Type :=
  | tfk_shape_bad (err : tf_shape_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls)
  | tfk_eqs (r : tfc_result).

  Definition tf_check (XS XD : sch_xp TE IM OK OV NM RT)
      (dont_validate : bool) (dp : dst_dp) (T : TF) : tf_check_result :=
    match tf_shape_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
            Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec
            Gen2_eq_dec Sk2_eq_dec Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec
            OV_eq_dec NM_eq_dec RT_eq_dec XS XD T with
    | tf_shape_bad err => tfk_shape_bad err
    | tf_shape_ok => tfk_eqs (tf_eqs_check dont_validate dp T)
    end.

  (* ---------------------------------------------------------------- *)
  (* CQL's refusal text for an equation that is not provable, given    *)
  (* printers (how CQL prints terms and instances is not this piece).  *)
  (* ---------------------------------------------------------------- *)

  Variable show_src : stm -> string.
  Variable show_dst : dtm -> string.

  (* A line break. *)
  Definition tfc_nl : string := String (ascii_of_nat 10) EmptyString.

  (* dst_text is dst().toString(), dst_rows is dst().size(), the number
     of rows of the target's algebra. CQL appends the first
     min(8192, dst_rows) characters of the text. *)
  Definition tfc_not_provable_msg (e : ieq) (l r : dtm)
      (dst_text : string) (dst_rows : nat) : string :=
    append "Source instance equation "
    (append (show_src (ieq_lhs e))
    (append " = "
    (append (show_src (ieq_rhs e))
    (append " translates to "
    (append (show_dst l)
    (append " = "
    (append (show_dst r)
    (append ", which is not provable in the target instance, displayed below.  To proceed, consider removing it or adding more equations to the target instance."%string
    (append tfc_nl
    (append tfc_nl
       (substring 0 (Nat.min (1024 * 8) dst_rows) dst_text))))))))))).

End TransformCheck.

Arguments tfc_src_decls {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} java_tys T.
Arguments tfc_src_type {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec T t.
Arguments tfc_dst_type {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen2_eq_dec Sk2_eq_dec T u.
Arguments tfc_trans {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj}
  Gen1_eq_dec Sk1_eq_dec T t.
Arguments tfc_sort_eqb {Ty En} Ty_eq_dec En_eq_dec s1 s2.
Arguments tfc_ask {V Ty En Sym Fk Att Gen2 Sk2 Obj} dp l r.
Arguments tfc_side : clear implicits.
Arguments side_term {V Ty Sym Fk Att Gen1 Sk1 Obj} sd e.
Arguments tfc_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : clear implicits.
Arguments tce_trans {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e sd m.
Arguments tce_dst_type {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e sd w r.
Arguments tce_two_types {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e sl sr.
Arguments tce_src_type {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e sd w r.
Arguments tce_source_types {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e sa sb.
Arguments tce_source_target {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e st ss.
Arguments tce_not_provable {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e l r.
Arguments tce_undecided {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} e l r why.
Arguments tfc_result V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : clear implicits.
Arguments tfc_ok {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}.
Arguments tfc_types_only {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}.
Arguments tfc_bad {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments tfc_pass1_one {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T e.
Arguments tfc_pass2_one {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T e.
Arguments tfc_pass1 {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T l.
Arguments tfc_pass2 {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T l.
Arguments tf_eqs_check {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
  dont_validate dp T.
Arguments tfc_images {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj}
  Gen1_eq_dec Sk1_eq_dec T e l r.
Arguments tfc_eq_types_agree {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T e.
Arguments tfc_eq_holds_cql {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T e.
Arguments tf_respects_eqs {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj}
  Gen1_eq_dec Sk1_eq_dec R T.
Arguments tfc_error_eq {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments tfc_error_pass2 {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments tfc_error_holds {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T err.
Arguments tf_check_result V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : clear implicits.
Arguments tfk_shape_bad {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} err.
Arguments tfk_eqs {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls} r.
Arguments tf_check {V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls}
  java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
  {TE IM OK OV NM RT}
  Obj_eq_dec TE_eq_dec IM_eq_dec OK_eq_dec OV_eq_dec NM_eq_dec RT_eq_dec
  XS XD dont_validate dp T.
Arguments tfc_not_provable_msg {V Ty Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj}
  show_src show_dst e l r dst_text dst_rows.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/base_transform_check.v.           *)
(* ------------------------------------------------------------------ *)

(* With the switch on, the check answers "types only" exactly when every
   source equation passes pass 1; it never answers "ok". *)
Definition tf_eqs_check_switch_on : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      true dp T <> tfc_ok
    /\ (tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
          true dp T = tfc_types_only
        <-> forall e, In e (inst_eqs (tf_src T)) ->
              tfc_eq_types_agree java_tys obj_test V_eq_dec Ty_eq_dec
                En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T e).

(* With the switch off, the check answers "ok" exactly when every source
   equation meets CQL's whole condition; it never answers "types
   only". *)
Definition tf_eqs_check_ok_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj),
    tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      false dp T <> tfc_types_only
    /\ (tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
          Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
          false dp T = tfc_ok
        <-> forall e, In e (inst_eqs (tf_src T)) ->
              tfc_eq_holds_cql java_tys obj_test V_eq_dec Ty_eq_dec
                En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
                Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T e).

(* Every complaint is true, and is the first one in CQL's order: a pass-1
   complaint is about an equation all of whose predecessors pass pass 1;
   a pass-2 complaint comes only with the switch off, after every
   equation has passed pass 1, and is about an equation all of whose
   predecessors meet CQL's whole condition. *)
Definition tf_eqs_check_error_true : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (dont_validate : bool)
         (dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (err : tfc_error V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls),
    tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      dont_validate dp T = tfc_bad err ->
    tfc_error_holds java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      dp T err
    /\ exists before after,
         inst_eqs (tf_src T) = before ++ tfc_error_eq err :: after
         /\ (if tfc_error_pass2 err
             then dont_validate = false
                  /\ (forall e, In e (inst_eqs (tf_src T)) ->
                        tfc_eq_types_agree java_tys obj_test V_eq_dec Ty_eq_dec
                          En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
                          Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T e)
                  /\ (forall e, In e before ->
                        tfc_eq_holds_cql java_tys obj_test V_eq_dec Ty_eq_dec
                          En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
                          Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec dp T e)
             else forall e, In e before ->
                    tfc_eq_types_agree java_tys obj_test V_eq_dec Ty_eq_dec
                      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec
                      Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec T e).

(* Soundness: if every "equal" the target's decider answers (in the
   empty context) is in the relation R, then a transform the check
   accepts with the switch off respects the source equations under R.
   With R the provable equality of the target, this says an accepted
   transform is a morphism of presentations in the paper's sense, as
   far as its decider is right. *)
Definition tf_eqs_check_sound : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (R : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj ->
              inst_term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop),
    (forall l r, tfc_ask dp l r = d_equal -> R l r) ->
    tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      false dp T = tfc_ok ->
    tf_respects_eqs Gen1_eq_dec Sk1_eq_dec R T.

(* Completeness the other way, as far as the decider is right: if every
   pair in R is answered "equal", every equation passes pass 1 and the
   source sorts agree, and T respects the source equations under R,
   then the check accepts with the switch off. *)
Definition tf_eqs_check_complete : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (R : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj ->
              inst_term V Ty Sym Fk Att Gen2 Sk2 Obj -> Prop),
    (forall l r, R l r -> tfc_ask dp l r = d_equal) ->
    (forall e, In e (inst_eqs (tf_src T)) ->
       exists l r s,
         tfc_images Gen1_eq_dec Sk1_eq_dec T e l r
         /\ tfc_dst_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
              Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec T l
            = type_ok s
         /\ tfc_dst_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
              Sym_eq_dec Fk_eq_dec Att_eq_dec Gen2_eq_dec Sk2_eq_dec T r
            = type_ok s
         /\ tfc_src_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
              Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec T
              (ieq_lhs e) = type_ok s
         /\ tfc_src_type java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec
              Sym_eq_dec Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec T
              (ieq_rhs e) = type_ok s) ->
    tf_respects_eqs Gen1_eq_dec Sk1_eq_dec R T ->
    tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      false dp T = tfc_ok.

(* A "not provable" complaint comes only from a decider that answered
   "not equal": "did not decide" is never reported as "not provable". *)
Definition tf_eqs_not_provable_only_if_not_equal : Prop :=
  forall (V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj Cls : Type)
         (java_tys : list (Ty * Cls)) (obj_test : Cls -> Obj -> obj_verdict)
         (V_eq_dec    : forall x y : V,    {x = y} + {x <> y})
         (Ty_eq_dec   : forall x y : Ty,   {x = y} + {x <> y})
         (En_eq_dec   : forall x y : En,   {x = y} + {x <> y})
         (Sym_eq_dec  : forall x y : Sym,  {x = y} + {x <> y})
         (Fk_eq_dec   : forall x y : Fk,   {x = y} + {x <> y})
         (Att_eq_dec  : forall x y : Att,  {x = y} + {x <> y})
         (Gen1_eq_dec : forall x y : Gen1, {x = y} + {x <> y})
         (Sk1_eq_dec  : forall x y : Sk1,  {x = y} + {x <> y})
         (Gen2_eq_dec : forall x y : Gen2, {x = y} + {x <> y})
         (Sk2_eq_dec  : forall x y : Sk2,  {x = y} + {x <> y})
         (dont_validate : bool)
         (dp : built V Ty En Sym Fk Att Gen2 Sk2 Obj)
         (T : transform V Ty En Sym Fk Att Gen1 Sk1 Gen2 Sk2 Obj)
         (e : inst_eq V Ty Sym Fk Att Gen1 Sk1 Obj)
         (l r : inst_term V Ty Sym Fk Att Gen2 Sk2 Obj),
    tf_eqs_check java_tys obj_test V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec
      Fk_eq_dec Att_eq_dec Gen1_eq_dec Sk1_eq_dec Gen2_eq_dec Sk2_eq_dec
      dont_validate dp T = tfc_bad (tce_not_provable e l r) ->
    dont_validate = false /\ ask dp [] l r = d_not_equal.

(* The switch: the transform's own value first, then the program's,
   then false. *)
Definition tf_dont_validate_spec : Prop :=
  forall prog_val own_val : option bool,
    tf_dont_validate prog_val own_val
    = match own_val, prog_val with
      | Some b, _ => b
      | None, Some b => b
      | None, None => false
      end.
