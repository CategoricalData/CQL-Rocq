(* Piece term-sort-transport (bridge).
   A term's sort, as base-term-type's sort check term_type computes it,
   carries over from one set of declarations D1 to another D2 of the
   same type, with the same two variable contexts and the same class
   test, when D2 keeps every part of D1 that the check reads at the
   term's nodes:
     tst_kept      the condition, read node by node down the term;
     term_sort_transport
                   if term_type answers type_ok s under D1, it answers
                   type_ok s under D2.
   Rejections are not compared.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.base_sig Spec.base_term Spec.base_term_type.

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in (as in base_term_type.v). *)
#[local] Arguments Spec.base_term.t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments Spec.base_term.t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments Spec.base_term.t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments Spec.base_term.t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments Spec.base_term.t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments Spec.base_term.t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments Spec.base_term.t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

Section TermSortTransport.

  Variables V Ty En Sym Fk Att Gen Sk Obj Cls : Type.

  Local Abbreviation tm := (Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation srt := (Spec.base_term_type.sort Ty En).
  Local Abbreviation decls :=
    (Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls).

  (* The test of an external value against a class (the same for both
     declarations), the two declarations, and the two contexts (the
     same for both declarations). *)
  Variable obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict.
  Variables D1 D2 : decls.
  Variable ctxt : list (V * Ty).
  Variable ctxe : list (V * En).

  (* The last test at every node: the sort found is a declared type
     (sig_sorts) or a declared entity (td_ens). If it is declared in D1,
     it is declared in D2. *)
  Definition tst_sort_kept (s : srt) : Prop :=
    Spec.base_term_type.sort_declared D1 s ->
    Spec.base_term_type.sort_declared D2 s.

  (* D2 keeps what the sort check reads at each node of t under D1.
     "First entry" is maps_to: the first entry of the key in the list.
       variable x:      a sort the contexts give x (first entry in ctxt
                        or in ctxe) declared in D1 is declared in D2;
       external value o of type ty:
                        if D1's first class c for ty accepts o, then D2
                        has a first class c' for ty that accepts o;
                        ty declared in D1 is declared in D2;
       symbol f:        D1's first entry (dom, cod) for f is D2's first
                        entry for f; cod declared in D1 is declared in
                        D2; and so for every argument;
       attribute a:     D1's first entry (en, ty) for a is D2's first
                        entry for a; ty declared in D1 is declared in
                        D2; and so for the argument;
       foreign key k:   D1's first entry (en1, en2) for k is D2's first
                        entry for k; en2 declared in D1 is declared in
                        D2; and so for the argument;
       generator g:     D1's first entry en for g is D2's first entry
                        for g; en declared in D1 is declared in D2;
       labelled null s: D1's first entry ty for s is D2's first entry
                        for s; ty declared in D1 is declared in D2. *)
  Fixpoint tst_kept (t : tm) {struct t} : Prop :=
    match t with
    | Spec.base_term.t_var x =>
        (forall ty, Spec.base_term_type.maps_to ctxt x ty ->
                    tst_sort_kept (Spec.base_term_type.s_ty ty)) /\
        (forall en, Spec.base_term_type.maps_to ctxe x en ->
                    tst_sort_kept (Spec.base_term_type.s_en en))
    | Spec.base_term.t_obj o ty =>
        (forall c,
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_java_tys D1) ty c ->
           obj_test c o = Spec.base_term_type.obj_ok ->
           exists c',
             Spec.base_term_type.maps_to
               (Spec.base_term_type.td_java_tys D2) ty c' /\
             obj_test c' o = Spec.base_term_type.obj_ok) /\
        tst_sort_kept (Spec.base_term_type.s_ty ty)
    | Spec.base_term.t_sym f args =>
        (forall dom cod,
           Spec.base_term_type.maps_to
             (Spec.base_sig.sig_syms (Spec.base_term_type.td_sig D1))
             f (dom, cod) ->
           Spec.base_term_type.maps_to
             (Spec.base_sig.sig_syms (Spec.base_term_type.td_sig D2))
             f (dom, cod) /\
           tst_sort_kept (Spec.base_term_type.s_ty cod)) /\
        (fix all_kept (us : list tm) {struct us} : Prop :=
           match us with
           | [] => True
           | u :: us' => tst_kept u /\ all_kept us'
           end) args
    | Spec.base_term.t_att a arg =>
        (forall en ty,
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_atts D1) a (en, ty) ->
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_atts D2) a (en, ty) /\
           tst_sort_kept (Spec.base_term_type.s_ty ty)) /\
        tst_kept arg
    | Spec.base_term.t_fk k arg =>
        (forall en1 en2,
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_fks D1) k (en1, en2) ->
           Spec.base_term_type.maps_to
             (Spec.base_term_type.td_fks D2) k (en1, en2) /\
           tst_sort_kept (Spec.base_term_type.s_en en2)) /\
        tst_kept arg
    | Spec.base_term.t_gen g =>
        forall en,
          Spec.base_term_type.maps_to
            (Spec.base_term_type.td_gens D1) g en ->
          Spec.base_term_type.maps_to
            (Spec.base_term_type.td_gens D2) g en /\
          tst_sort_kept (Spec.base_term_type.s_en en)
    | Spec.base_term.t_sk s =>
        forall ty,
          Spec.base_term_type.maps_to
            (Spec.base_term_type.td_sks D1) s ty ->
          Spec.base_term_type.maps_to
            (Spec.base_term_type.td_sks D2) s ty /\
          tst_sort_kept (Spec.base_term_type.s_ty ty)
    end.

End TermSortTransport.

Arguments tst_sort_kept {Ty En Sym Fk Att Gen Sk Cls} D1 D2 s.
Arguments tst_kept {V Ty En Sym Fk Att Gen Sk Obj Cls}
  obj_test D1 D2 ctxt ctxe t.

(* ------------------------------------------------------------------ *)
(* To be proved (Proofs/term_sort_transport.v). Statement only.    *)
(* ------------------------------------------------------------------ *)

(* If the sort check gives t the sort s under D1, and D2 keeps what the
   check reads at t's nodes under D1, the check gives t the sort s
   under D2 (same contexts, same class test, same deciders). *)
Definition term_sort_transport : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj Cls : Type)
         (obj_test : Cls -> Obj -> Spec.base_term_type.obj_verdict)
         (D1 D2 : Spec.base_term_type.term_decls Ty En Sym Fk Att Gen Sk Cls)
         (ctxt : list (V * Ty)) (ctxe : list (V * En))
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (t : Spec.base_term.term V Ty Sym Fk Att Gen Sk Obj)
         (s : Spec.base_term_type.sort Ty En),
    tst_kept obj_test D1 D2 ctxt ctxe t ->
    Spec.base_term_type.term_type obj_test D1 ctxt ctxe
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec t = Spec.base_term_type.type_ok s ->
    Spec.base_term_type.term_type obj_test D2 ctxt ctxe
      V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
      Gen_eq_dec Sk_eq_dec t = Spec.base_term_type.type_ok s.
