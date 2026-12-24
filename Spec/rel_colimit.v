(* Piece rel-colimit: the colimit of a diagram of instances (gluing
   instances together; a pushout is the case of a span, two edges out of
   one node).
   Input: a schema S and a diagram: a shape graph (nodes, and edges each
   with a source node and a target node), an instance presentation for
   each node and a transform for each edge.
   The colimit is built the way CQL's ColimitInstance does:
     1. a presentation over S whose
          generators      are (n, g) for each node n and each generator
                          g of n's instance, with g's entity;
          labelled nulls  are (n, s) for each node n and each labelled
                          null s of n's instance, with s's type;
          equations       are, first, each equation of each node's
                          instance with every generator g and null s in
                          it renamed (n, g), (n, s); then, for each edge
                          e: a -> b of the shape with transform h, one
                          equation (a, g) = h(g) for each generator g of
                          h's source, and one (a, s) = h(s) for each
                          labelled null s of h's source, the image's
                          generators and nulls renamed with b;
        (colim_pres; CQL: the collage `col` and the list `l`);
     2. CQL's divergence pre-check (checkTermination) on S and that
        presentation's collage, then the entity side saturated into
        tables (saturate_inst_guarded of base_diverge_guard.v; CQL: the
        InitialAlgebra constructor on schema() and col);
     3. the type algebra of those tables (talg_of of base_talg.v; CQL:
        the TalgSimplifier step of the same constructor), unsimplified,
        as CQL builds it with talg_reduction = 0 (CQL's default is
        Integer.MAX_VALUE; its simplification steps are not modelled).
   The answer is the presentation, its tables and its type algebra, or
   why there are none: the presentation could not be built (an edge of
   the shape without a transform, or a generator or null of an edge's
   source without an image), the pre-check refused ("may diverge"),
   saturation stopped (the step limit ran out, the decider refused or
   did not decide,...), or the type algebra could not be built. Running
   out of steps is reported as such, never as tables, and is a
   different answer from the pre-check's refusal.
   Not here: the checks on the diagram (node schemas, edge source and
   target, names that are not nodes or edges of the shape;
   rel-colimit-check), require_consistency (LiteralInstance.validate;
   piece base-consistency), the rest of LiteralInstance's validate and
   its validateMore (run by CQL only when the result has fewer than
   16 * 1024 rows), CQL's type-side decider dp_ty built with
   second_prover (which can throw), the TalgSimplifier's
   "Contradictions" refusal, the printing of rows and nulls by node, the
   inclusions get(n), and the equations CQL reads back from a node that
   is not a literal instance.
   Sources: CQL InstExpColim, ColimitInstance,
   DMG, GraphExpRaw, InitialAlgebra, LiteralInstance; paper Cor.
   `corr:SInst_cocomplete`; Lean `instance_hasColimits`.*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Import Spec.base_term Spec.base_decide Spec.base_schema
  Spec.base_instance Spec.base_transform Spec.base_collage
  Spec.base_saturate Spec.base_talg Spec.base_diverge_guard.

(* Coq warns that no "All" scheme is registered for list when it meets
   a type nested in list. Nothing here uses such a scheme. *)
Set Warnings "-register-all".

(* In this file only: the eight type arguments of the constructors of
   `term` are left for Coq to fill in. *)
#[local] Arguments t_var {V Ty Sym Fk Att Gen Sk Obj} x.
#[local] Arguments t_sym {V Ty Sym Fk Att Gen Sk Obj} f args.
#[local] Arguments t_att {V Ty Sym Fk Att Gen Sk Obj} a arg.
#[local] Arguments t_fk {V Ty Sym Fk Att Gen Sk Obj} k arg.
#[local] Arguments t_gen {V Ty Sym Fk Att Gen Sk Obj} g.
#[local] Arguments t_sk {V Ty Sym Fk Att Gen Sk Obj} s.
#[local] Arguments t_obj {V Ty Sym Fk Att Gen Sk Obj} o ty.

(* ------------------------------------------------------------------ *)
(* Equality of the new names (node, name).  CQL: Pair.equals,          *)
(* componentwise.                                                      *)
(* ------------------------------------------------------------------ *)

Section PairEqDec.

  Variables A B : Type.
  Variable A_eq_dec : forall x y : A, {x = y} + {x <> y}.
  Variable B_eq_dec : forall x y : B, {x = y} + {x <> y}.

  Definition colim_pair_eq_dec (x y : A * B) : {x = y} + {x <> y}.
  Proof.
    destruct x as [a b], y as [a' b'].
    destruct (A_eq_dec a a') as [Ha|Ha]; [|right; congruence].
    destruct (B_eq_dec b b') as [Hb|Hb]; [|right; congruence].
    left; subst; reflexivity.
  Defined.

End PairEqDec.

Arguments colim_pair_eq_dec {A B} A_eq_dec B_eq_dec x y.

(* ------------------------------------------------------------------ *)
(* The diagram and the presentation of its colimit.                    *)
(* ------------------------------------------------------------------ *)

Section Colimit.

  (* The nine types of base_instance.v, and
       N   names of the shape's nodes    (CQL: N, String)
       E   names of the shape's edges    (CQL: E, String)
     Every node's instance has generators Gen and labelled nulls Sk, and
     every edge's transform goes from such an instance to such an
     instance (CQL: Instance<..., Gen, Sk, X, Y> and
     Transform<..., Gen, Sk, Gen, Sk, X, Y, X, Y>). *)
  Variables V Ty En Sym Fk Att Gen Sk Obj N E : Type.

  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.

  Local Abbreviation pres := (inst_pres V Ty En Sym Fk Att Gen Sk Obj).
  Local Abbreviation tfm := (transform V Ty En Sym Fk Att Gen Sk Gen Sk Obj).
  Local Abbreviation tm := (term V Ty Sym Fk Att Gen Sk Obj).
  Local Abbreviation ctm := (term V Ty Sym Fk Att (N * Gen) (N * Sk) Obj).
  Local Abbreviation ceq := (inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj).
  Local Abbreviation cpres :=
    (inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj).

  (* A diagram of instances.
       dg_nodes  the shape's nodes                 (CQL: shape.nodes)
       dg_edges  edge |-> (source node, target node)
                                                   (CQL: shape.edges)
       dg_insts  node |-> its instance             (CQL: nodes)
       dg_trans  edge |-> its transform            (CQL: edges)
     Each is a list read as a map: the first entry of a key counts
     (first_keys, key_lookup of base_saturate.v). dg_nodes is not read
     by the construction (CQL iterates nodes.keySet(), not shape.nodes);
     it is there for the check on the diagram. *)
  Record diagram : Type := Build_diagram {
    dg_nodes : list N;
    dg_edges : list (E * (N * N));
    dg_insts : list (N * pres);
    dg_trans : list (E * tfm)
  }.

  (* Why the presentation could not be built.
       ce_no_transform e   the shape's edge e has no transform (CQL:
                           edges.get(e) is null; a null-pointer error)
       ce_no_image e m     the transform of edge e gives no image to the
                           generator or labelled null m of its source
                           (CQL: h.gens().apply / h.sks().apply has
                           nothing to give) *)
  Inductive colim_error : Type :=
  | ce_no_transform (e : E)
  | ce_no_image (e : E) (m : tf_missing Gen Sk).

  (* Rename every generator g to (n, g) and every labelled null s to
     (n, s); keep every other part of the term.
     CQL: mapGenSk(x -> new Pair<>(n, x), x -> new Pair<>(n, x)). *)
  Definition tag_term (n : N) (t : tm) : ctm :=
    term_fold (fun x => t_var x) (fun o ty => t_obj o ty)
              (fun f args => t_sym f args) (fun k a => t_fk k a)
              (fun a b => t_att a b) (fun g => t_gen (n, g))
              (fun s => t_sk (n, s)) t.

  Definition tag_eq (n : N)
      (q : inst_eq V Ty Sym Fk Att Gen Sk Obj) : ceq :=
    Build_inst_eq (tag_term n (ieq_lhs q)) (tag_term n (ieq_rhs q)).

  (* The nodes with their instances, each node once (CQL:
     nodes.keySet()), and the shape's edges with their ends, each edge
     once (CQL: shape.edges.keySet()). *)
  Definition colim_nodes (D : diagram) : list (N * pres) :=
    first_keys N_eq_dec (dg_insts D).

  Definition colim_edges (D : diagram) : list (E * (N * N)) :=
    first_keys E_eq_dec (dg_edges D).

  (* What one node contributes.  CQL: col.gens().put(new Pair<>(n, gen),
...), col.sks().put(new Pair<>(n, sk),...), and each equation of
     the node, tagged by n. *)
  Definition node_gens (p : N * pres) : list ((N * Gen) * En) :=
    map (fun q => ((fst p, fst q), snd q))
        (first_keys Gen_eq_dec (inst_gens (snd p))).

  Definition node_sks (p : N * pres) : list ((N * Sk) * Ty) :=
    map (fun q => ((fst p, fst q), snd q))
        (first_keys Sk_eq_dec (inst_sks (snd p))).

  Definition node_eqs (p : N * pres) : list ceq :=
    map (tag_eq (fst p)) (inst_eqs (snd p)).

  (* The equations of one edge e: a -> b with transform h.
     CQL: for each (gen, t) of h.src().gens(),
       Term.Gen(new Pair<>(a, gen)) = h.gens().apply(gen, t), its
       generators paired with b;
     then for each (sk, t) of h.src().sks(),
       Term.Sk(new Pair<>(a, sk)) = h.sks().apply(sk, t), its
       generators and nulls paired with b. *)
  Fixpoint edge_gen_eqs (e : E) (a b : N) (h : tfm) (gs : list (Gen * En))
      : list ceq + colim_error :=
    match gs with
    | [] => inl []
    | (g, _) :: gs' =>
        match tf_gen_img Gen_eq_dec h g with
        | None => inr (ce_no_image e (tfm_gen g))
        | Some u =>
            match edge_gen_eqs e a b h gs' with
            | inl r => inl (Build_inst_eq (t_gen (a, g)) (tag_term b u) :: r)
            | inr x => inr x
            end
        end
    end.

  Fixpoint edge_sk_eqs (e : E) (a b : N) (h : tfm) (ss : list (Sk * Ty))
      : list ceq + colim_error :=
    match ss with
    | [] => inl []
    | (s, _) :: ss' =>
        match tf_sk_img Sk_eq_dec h s with
        | None => inr (ce_no_image e (tfm_sk s))
        | Some u =>
            match edge_sk_eqs e a b h ss' with
            | inl r => inl (Build_inst_eq (t_sk (a, s)) (tag_term b u) :: r)
            | inr x => inr x
            end
        end
    end.

  Definition edge_eqs (D : diagram) (ed : E * (N * N))
      : list ceq + colim_error :=
    let '(e, (a, b)) := ed in
    match key_lookup E_eq_dec e (dg_trans D) with
    | None => inr (ce_no_transform e)
    | Some h =>
        match edge_gen_eqs e a b h
                (first_keys Gen_eq_dec (inst_gens (tf_src h))) with
        | inr x => inr x
        | inl r1 =>
            match edge_sk_eqs e a b h
                    (first_keys Sk_eq_dec (inst_sks (tf_src h))) with
            | inr x => inr x
            | inl r2 => inl (r1 ++ r2)
            end
        end
    end.

  (* All edges, in order; the first that fails is reported. *)
  Fixpoint edges_eqs (D : diagram) (es : list (E * (N * N)))
      : list ceq + colim_error :=
    match es with
    | [] => inl []
    | ed :: es' =>
        match edge_eqs D ed with
        | inr x => inr x
        | inl r =>
            match edges_eqs D es' with
            | inr x => inr x
            | inl r' => inl (r ++ r')
            end
        end
    end.

  (* The presentation of the colimit, over S.  Generators and nulls node
     by node; equations: every node's, then every edge's. *)
  Definition colim_pres (S : schema V Ty En Sym Fk Att Obj) (D : diagram)
      : cpres + colim_error :=
    match edges_eqs D (colim_edges D) with
    | inr x => inr x
    | inl ees =>
        inl (Build_inst_pres S
               (flat_map node_gens (colim_nodes D))
               (flat_map node_sks (colim_nodes D))
               (flat_map node_eqs (colim_nodes D) ++ ees))
    end.

End Colimit.

Arguments diagram V Ty En Sym Fk Att Gen Sk Obj N E : clear implicits.
Arguments Build_diagram {V Ty En Sym Fk Att Gen Sk Obj N E} _ _ _ _.
Arguments dg_nodes {V Ty En Sym Fk Att Gen Sk Obj N E} _.
Arguments dg_edges {V Ty En Sym Fk Att Gen Sk Obj N E} _.
Arguments dg_insts {V Ty En Sym Fk Att Gen Sk Obj N E} _.
Arguments dg_trans {V Ty En Sym Fk Att Gen Sk Obj N E} _.
Arguments colim_error Gen Sk E : clear implicits.
Arguments ce_no_transform {Gen Sk E} e.
Arguments ce_no_image {Gen Sk E} e m.
Arguments tag_term {V Ty Sym Fk Att Gen Sk Obj N} n t.
Arguments tag_eq {V Ty Sym Fk Att Gen Sk Obj N} n q.
Arguments colim_nodes {V Ty En Sym Fk Att Gen Sk Obj N E} N_eq_dec D.
Arguments colim_edges {V Ty En Sym Fk Att Gen Sk Obj N E} E_eq_dec D.
Arguments node_gens {V Ty En Sym Fk Att Gen Sk Obj N} Gen_eq_dec p.
Arguments node_sks {V Ty En Sym Fk Att Gen Sk Obj N} Sk_eq_dec p.
Arguments node_eqs {V Ty En Sym Fk Att Gen Sk Obj N} p.
Arguments edge_gen_eqs {V Ty En Sym Fk Att Gen Sk Obj N E} Gen_eq_dec
  e a b h gs.
Arguments edge_sk_eqs {V Ty En Sym Fk Att Gen Sk Obj N E} Sk_eq_dec
  e a b h ss.
Arguments edge_eqs {V Ty En Sym Fk Att Gen Sk Obj N E} E_eq_dec Gen_eq_dec
  Sk_eq_dec D ed.
Arguments edges_eqs {V Ty En Sym Fk Att Gen Sk Obj N E} E_eq_dec Gen_eq_dec
  Sk_eq_dec D es.
Arguments colim_pres {V Ty En Sym Fk Att Gen Sk Obj N E} N_eq_dec E_eq_dec
  Gen_eq_dec Sk_eq_dec S D.

(* ------------------------------------------------------------------ *)
(* The colimit, saturated, with its type algebra.                      *)
(* ------------------------------------------------------------------ *)

(* What a finished run hands back.
     cl_out_pres    the presentation of the colimit, over S
     cl_out_tables  the entity side: rows, representatives, foreign
                    keys (base_saturate.v), of the collage of
                    cl_out_pres (inst_collage; CQL: `col`)
     cl_out_talg    the type algebra: the generators x.att and the
                    labelled nulls, and its equations (base_talg.v) *)
Record colim_out (V Ty En Sym Fk Att Gen Sk Obj N : Type) : Type :=
  mk_colim_out {
  cl_out_pres   : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj;
  cl_out_tables : sat_tables V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj;
  cl_out_talg   : talg V Ty Sym (N * Sk) Att Obj
}.

Arguments mk_colim_out {V Ty En Sym Fk Att Gen Sk Obj N} _ _ _.
Arguments cl_out_pres {V Ty En Sym Fk Att Gen Sk Obj N} _.
Arguments cl_out_tables {V Ty En Sym Fk Att Gen Sk Obj N} _.
Arguments cl_out_talg {V Ty En Sym Fk Att Gen Sk Obj N} _.

(* The answer.
     cl_ok o        finished: presentation, tables and type algebra
     cl_error x     the presentation could not be built, for the reason x
     cl_diverge fk  the divergence pre-check refused (CQL:
                    checkTermination throws its "may diverge" message;
                    base_diverge_guard.v); fk is the foreign key whose
                    edge closed a cycle. Not a step-limit stop.
     cl_stop w      entity-side saturation stopped for the reason w of
                    base_saturate.v (ss_out_of_steps: the step limit ran
                    out); no tables
     cl_talg w      the type algebra could not be built (base_talg.v) *)
Inductive colim_result (V Ty En Sym Fk Att Gen Sk Obj N E : Type) : Type :=
| cl_ok (o : colim_out V Ty En Sym Fk Att Gen Sk Obj N)
| cl_error (x : colim_error Gen Sk E)
| cl_diverge (fk : Fk)
| cl_stop (w : sat_stop V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj)
| cl_talg (w : talg_stop V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj).

Arguments cl_ok {V Ty En Sym Fk Att Gen Sk Obj N E} o.
Arguments cl_error {V Ty En Sym Fk Att Gen Sk Obj N E} x.
Arguments cl_diverge {V Ty En Sym Fk Att Gen Sk Obj N E} fk.
Arguments cl_stop {V Ty En Sym Fk Att Gen Sk Obj N E} w.
Arguments cl_talg {V Ty En Sym Fk Att Gen Sk Obj N E} w.

Section ColimitRun.

  Variables V Ty En Sym Fk Att Gen Sk Obj N E : Type.

  (* For building the presentation. *)
  Variable N_eq_dec   : forall x y : N,   {x = y} + {x <> y}.
  Variable E_eq_dec   : forall x y : E,   {x = y} + {x <> y}.
  Variable Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y}.
  Variable Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y}.
  (* For saturation and the type algebra. *)
  Variable V_eq_dec   : forall x y : V,   {x = y} + {x <> y}.
  Variable Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y}.
  Variable En_eq_dec  : forall x y : En,  {x = y} + {x <> y}.
  Variable Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y}.
  Variable Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y}.
  Variable Att_eq_dec : forall x y : Att, {x = y} + {x <> y}.
  Variable Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y}.

  (* The colimit of D over S. o holds diverge_warn and diverge_limit in
     force for the colimit (CQL: new CqlOptions(options, env.defaults);
     diverge_opts_default when nothing sets them); d is the entity-side
     decider (CQL: CqlProver.createInstance with the colimit's CQL prover
     options); fuel is the one step limit passed to saturation (CQL: the
     `timeout` option).
     Order: the presentation, then the pre-check, then saturation, then
     the type algebra; the first that stops is reported. *)
  Definition colimit (o : diverge_opts)
      (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                   (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
      (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
      (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
      : colim_result V Ty En Sym Fk Att Gen Sk Obj N E :=
    match colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D with
    | inr x => cl_error x
    | inl P =>
        match saturate_inst_guarded En_eq_dec Fk_eq_dec
                (colim_pair_eq_dec N_eq_dec Gen_eq_dec) o d fuel P with
        | gr_may_diverge fk => cl_diverge fk
        | gr_run (run_stop w) => cl_stop w
        | gr_run (run_ok T) =>
            match talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
                    Att_eq_dec (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
                    (colim_pair_eq_dec N_eq_dec Sk_eq_dec) Obj_eq_dec
                    (inst_sch P) (inst_collage P) T with
            | ta_stop w => cl_talg w
            | ta_ok A => cl_ok (mk_colim_out P T A)
            end
        end
    end.

End ColimitRun.

Arguments colimit {V Ty En Sym Fk Att Gen Sk Obj N E} N_eq_dec E_eq_dec
  Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec
  Att_eq_dec Obj_eq_dec o d fuel S D.

(* ------------------------------------------------------------------ *)
(* Statements only; proofs in Proofs/rel_colimit.v.                    *)
(* ------------------------------------------------------------------ *)

(* A finished answer is exactly: the presentation colim_pres builds, on
   which the guarded saturation (pre-check, then saturation) gives
   tables, and the type algebra of those tables over the presentation's
   collage. *)
Definition colimit_ok_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (o : colim_out V Ty En Sym Fk Att Gen Sk Obj N),
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      = cl_ok o
    <->
    (colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D
       = inl (cl_out_pres o) /\
     saturate_inst_guarded En_eq_dec Fk_eq_dec
       (colim_pair_eq_dec N_eq_dec Gen_eq_dec) dv d fuel (cl_out_pres o)
       = gr_run (run_ok (cl_out_tables o)) /\
     talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
       (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
       (colim_pair_eq_dec N_eq_dec Sk_eq_dec) Obj_eq_dec
       (inst_sch (cl_out_pres o)) (inst_collage (cl_out_pres o))
       (cl_out_tables o)
       = ta_ok (cl_out_talg o)).

(* An error in building the presentation is the answer, unchanged, and
   only then is the answer an error; nothing is saturated. *)
Definition colimit_error_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (x : colim_error Gen Sk E),
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      = cl_error x
    <->
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inr x.

(* Refuses exactly where CQL's checkTermination refuses: the answer is
   "may diverge, at fk" exactly when the presentation was built and the
   divergence pre-check on S and its collage refuses at fk. *)
Definition colimit_diverge_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (fk : Fk),
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      = cl_diverge fk
    <->
    exists P,
      colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P /\
      diverge_guard En_eq_dec Fk_eq_dec
        (colim_pair_eq_dec N_eq_dec Gen_eq_dec) dv
        (inst_sch P) (inst_collage P) = run_ok (dv_may_diverge fk).

(* Stops honestly, exactly where saturation stops: the answer is
   "saturation stopped for w" exactly when the presentation was built
   and its guarded saturation stops for w. With w = ss_out_of_steps the
   step limit ran out: the answer says so and has no tables. *)
Definition colimit_stop_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (w : sat_stop V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj),
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      = cl_stop w
    <->
    exists P,
      colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P /\
      saturate_inst_guarded En_eq_dec Fk_eq_dec
        (colim_pair_eq_dec N_eq_dec Gen_eq_dec) dv d fuel P
        = gr_run (run_stop w).

(* The type algebra's stop is the answer exactly when saturation
   finished with tables T and building the type algebra of T over the
   presentation's collage stops for w. *)
Definition colimit_talg_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (w : talg_stop V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj),
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      = cl_talg w
    <->
    exists P T,
      colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P /\
      saturate_inst_guarded En_eq_dec Fk_eq_dec
        (colim_pair_eq_dec N_eq_dec Gen_eq_dec) dv d fuel P
        = gr_run (run_ok T) /\
      talg_of V_eq_dec Ty_eq_dec En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec
        (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
        (colim_pair_eq_dec N_eq_dec Sk_eq_dec) Obj_eq_dec
        (inst_sch P) (inst_collage P) T
        = ta_stop w.

(* With diverge_warn = false the pre-check never refuses (CQL:
   `if (!check ||...) return;`), so the answer is never cl_diverge. *)
Definition colimit_no_warn : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (fk : Fk),
    dv_warn dv = false ->
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      <> cl_diverge fk.

(* The presentation is over the colimit's schema S. *)
Definition colim_pres_sch : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj),
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
    inst_sch P = S.

(* Its generators are exactly the (n, g) with g a generator of node n's
   instance, of g's entity. *)
Definition colim_pres_gens_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj)
         (n : N) (g : Gen) (en : En),
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
    (In ((n, g), en) (inst_gens P)
     <->
     exists I, In (n, I) (first_keys N_eq_dec (dg_insts D)) /\
               In (g, en) (first_keys Gen_eq_dec (inst_gens I))).

(* Its labelled nulls are exactly the (n, s) with s a labelled null of
   node n's instance, of s's type. *)
Definition colim_pres_sks_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj)
         (n : N) (s : Sk) (ty : Ty),
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
    (In ((n, s), ty) (inst_sks P)
     <->
     exists I, In (n, I) (first_keys N_eq_dec (dg_insts D)) /\
               In (s, ty) (first_keys Sk_eq_dec (inst_sks I))).

(* Its equations are exactly: each equation of each node's instance,
   tagged by that node; for each edge e: a -> b with transform h and
   each generator g of h's source with image u, (a, g) = u tagged by b;
   for each labelled null s of h's source with image u, (a, s) = u
   tagged by b. *)
Definition colim_pres_eqs_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (P : inst_pres V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj)
         (q : inst_eq V Ty Sym Fk Att (N * Gen) (N * Sk) Obj),
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P ->
    (In q (inst_eqs P)
     <->
     (exists n I q0,
        In (n, I) (first_keys N_eq_dec (dg_insts D)) /\
        In q0 (inst_eqs I) /\ q = tag_eq n q0)
     \/
     (exists e a b h g en u,
        In (e, (a, b)) (first_keys E_eq_dec (dg_edges D)) /\
        key_lookup E_eq_dec e (dg_trans D) = Some h /\
        In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) /\
        tf_gen_img Gen_eq_dec h g = Some u /\
        q = Build_inst_eq (t_gen (a, g)) (tag_term b u))
     \/
     (exists e a b h s ty u,
        In (e, (a, b)) (first_keys E_eq_dec (dg_edges D)) /\
        key_lookup E_eq_dec e (dg_trans D) = Some h /\
        In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) /\
        tf_sk_img Sk_eq_dec h s = Some u /\
        q = Build_inst_eq (t_sk (a, s)) (tag_term b u))).

(* The presentation is built exactly when every edge of the shape has a
   transform, and that transform gives an image to every generator and
   every labelled null of its source. *)
Definition colim_pres_built_iff : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E),
    (exists P, colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inl P)
    <->
    (forall e a b, In (e, (a, b)) (first_keys E_eq_dec (dg_edges D)) ->
       exists h,
         key_lookup E_eq_dec e (dg_trans D) = Some h /\
         (forall g en,
            In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) ->
            tf_gen_img Gen_eq_dec h g <> None) /\
         (forall s ty,
            In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) ->
            tf_sk_img Sk_eq_dec h s <> None)).

(* An error names a real gap: an edge of the shape with no transform,
   or an edge whose transform gives no image to a generator or labelled
   null of its source. *)
Definition colim_pres_error_sound : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (x : colim_error Gen Sk E),
    colim_pres N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec S D = inr x ->
    match x with
    | ce_no_transform e =>
        exists ab, In (e, ab) (first_keys E_eq_dec (dg_edges D)) /\
                   key_lookup E_eq_dec e (dg_trans D) = None
    | ce_no_image e m =>
        exists ab h,
          In (e, ab) (first_keys E_eq_dec (dg_edges D)) /\
          key_lookup E_eq_dec e (dg_trans D) = Some h /\
          match m with
          | tfm_gen g =>
              exists en,
                In (g, en) (first_keys Gen_eq_dec (inst_gens (tf_src h))) /\
                tf_gen_img Gen_eq_dec h g = None
          | tfm_sk s =>
              exists ty,
                In (s, ty) (first_keys Sk_eq_dec (inst_sks (tf_src h))) /\
                tf_sk_img Sk_eq_dec h s = None
          end
    end.


(* On a finished answer, every generator g of every node n's instance,
   of entity en, has a row of en in the tables: the row of (n, g). *)
Definition colimit_gen_rows : Prop :=
  forall (V Ty En Sym Fk Att Gen Sk Obj N E : Type)
         (N_eq_dec   : forall x y : N,   {x = y} + {x <> y})
         (E_eq_dec   : forall x y : E,   {x = y} + {x <> y})
         (Gen_eq_dec : forall x y : Gen, {x = y} + {x <> y})
         (Sk_eq_dec  : forall x y : Sk,  {x = y} + {x <> y})
         (V_eq_dec   : forall x y : V,   {x = y} + {x <> y})
         (Ty_eq_dec  : forall x y : Ty,  {x = y} + {x <> y})
         (En_eq_dec  : forall x y : En,  {x = y} + {x <> y})
         (Sym_eq_dec : forall x y : Sym, {x = y} + {x <> y})
         (Fk_eq_dec  : forall x y : Fk,  {x = y} + {x <> y})
         (Att_eq_dec : forall x y : Att, {x = y} + {x <> y})
         (Obj_eq_dec : forall x y : Obj, {x = y} + {x <> y})
         (dv : diverge_opts)
         (d : decider V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj
                      (collage V Ty En Sym Fk Att (N * Gen) (N * Sk) Obj))
         (fuel : nat) (S : schema V Ty En Sym Fk Att Obj)
         (D : diagram V Ty En Sym Fk Att Gen Sk Obj N E)
         (o : colim_out V Ty En Sym Fk Att Gen Sk Obj N)
         (n : N) (I : inst_pres V Ty En Sym Fk Att Gen Sk Obj)
         (g : Gen) (en : En),
    colimit N_eq_dec E_eq_dec Gen_eq_dec Sk_eq_dec V_eq_dec Ty_eq_dec
      En_eq_dec Sym_eq_dec Fk_eq_dec Att_eq_dec Obj_eq_dec dv d fuel S D
      = cl_ok o ->
    In (n, I) (first_keys N_eq_dec (dg_insts D)) ->
    In (g, en) (first_keys Gen_eq_dec (inst_gens I)) ->
    exists x tg,
      sat_gen Fk_eq_dec (colim_pair_eq_dec N_eq_dec Gen_eq_dec)
        (cl_out_tables o) (n, g) = Some x /\
      In (x, (en, tg)) (sat_rows (cl_out_tables o)).
