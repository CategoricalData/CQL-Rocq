(* Proofs for dpf-l-sort.

   dpf_l_sort_proof, at the end of this file, proves it from the helper
   lemmas of Proofs/dpf_l_sort_a.v. Nothing is admitted and no axiom is
   used.

   The proposition is Spec.dpf_l_sort.dpf_l_sort. Its body is
   forall (all parameters of the setting), dls_sort_at, and dls_sort_at
   says: for terms g, s over D's generators, with dls_qok_D g s, and with
   delta_translate g = dl_ok g' and delta_translate s = dl_ok s', then
   base_decide_sound.question_ok of y(t)'s theory declared with the values
   dls_js g' s', in the empty context, on g' s'.

   Outline of what the proof shows:

   Step A (unfolding; mechanical). Intro the parameters and the premises.
     question_ok on g' s' has two parts:
       (i)  ctx_declared (dls_Yth g' s') nil: trivial, the context is nil.
       (ii) exists s, kb_sort (kb_syms th) nil g' = Some s and the same
            for s'. kb_sort is base_decide_cong.v's kb_sort (line 220).
     kb_sort is structural; it needs sym_lookup of each head symbol of g'
     in the symbol table of dls_Yth, with the argument sorts matching.

   Step B (the heads of g' exist in y(t)'s table). Each symbol of g' is
     t_obj, t_sym, t_att, t_fk, t_sk or t_gen, and delta_translate only
     produces t_var, t_obj, t_fk and t_att from M's terms (subst1 and
     fold_left of t_fk), t_sym from typeside symbols, and t_sk from
     delta_reprT (labelled nulls and t_att of sat_repr). Each must be in
     the symbol table of pi_declare dls_Yc (dls_js g' s'). The t_obj ones
     need the obj to be in dls_js, i.e. accepted by obj_test (pu_term_values
     filter). That is the place where the accepted external values of g'
     and s' are needed, and where obj_test enters.

   Step C (sorts agree through M). For each translated head, the sort in
     y(t)'s table equals the sort in D's table of the source head, mapped by
     M (map_en/ map_fk/ map_att). That needs the content of delta_inst
     (mk_delta_out, combine of rows and fk/att images, delta_row_data),
     the schema well-formedness of map_src and map_dst (sch_wf, both sides),
     the same-typeside premise (sch_ts), and map_wf (the mapping's terms
     have the right sorts). Plus the saturation facts of pi_repr (repr_tables
     = rr_ok, the sat tables) and base_talg (talg_of = ta_ok).

   Step D (the sort of g and s in D gives the same sort in y(t)). From
     dls_qok_D g s, kb_sort of g and s in D's table are one sort; by
     Step C the translations have the sort of M's image of that sort.
*)

From Stdlib Require Import List.
Import ListNotations.
From CqlCoq Require Spec.dpf_l_sort.


(* Proof. Helper lemmas are in
   Proofs/dpf_l_sort_a.v: dls_tr_sort (translation keeps sorts,
   s_en en goes to s_en (image of en)), dls_tblD (D's symbol table is
   sound for D's declarations, values via dgv_cls), dls_main (assembly
   with csso_complete on y(t)). *)
From CqlCoq Require Proofs.dpf_l_sort_a.

Theorem dpf_l_sort_proof : Spec.dpf_l_sort.dpf_l_sort.
Proof.
  unfold Spec.dpf_l_sort.dpf_l_sort, Spec.dpf_l_sort.dls_sort_at.
  intros V Ty Sym En1 Fk1 Att1 En2 Fk2 Att2 Obj Cls java_tys obj_test
    V_eq_dec Ty_eq_dec Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec
    En2_eq_dec Fk2_eq_dec Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO
    g s g' s' Hset Hq Hg Hs.
  destruct Hset as (HS & HT & Hts & HM & HR & HA & HD).
  exact (Proofs.dpf_l_sort_a.dls_main java_tys obj_test V_eq_dec Ty_eq_dec
           Sym_eq_dec En1_eq_dec Fk1_eq_dec Att1_eq_dec En2_eq_dec Fk2_eq_dec
           Att2_eq_dec Obj_eq_dec fk_var dY fuel M t YT YA DO
           HS HT Hts HM HR HA HD g s g' s' Hq Hg Hs).
Qed.

Print Assumptions dpf_l_sort_proof.
