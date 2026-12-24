# Reading guide

This is the shortest path to judging whether the main theorems say the right
thing. The theorems are listed in `MainTheorems.v`.

Those definitions are a small part of `Spec/`: about 509 definitions and
7,708 lines in 48 files, out of 213 files and about 92,000 lines. The rest of
`Spec/` holds statements about other parts of CQL (queries and the rest) and
is not needed for the Sigma, Delta and Pi theorems.

How this list was made: starting from the 18 statements in `heads.txt`, follow
every name a definition mentions, through the files it imports. The walk reads
the text, not Coq's own dependency data, so the counts are estimates and the
list may include a few definitions that are not strictly needed.

**How** is a suggestion. "read" marks the files where the meaning of the
theorems is decided: the data, what "equal" means, the three constructions and
the statements. "skim" marks files that are reached only through a hypothesis
or a check, where knowing what the file is for is usually enough.

Read the groups in order. Inside a group, each file comes after the files it
imports. `STATUS.md` lists every piece, including those outside this guide.

## 1. The data

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/base_term.v` | **read** | 121 of 260 | Terms: variables, function symbols, foreign keys, attributes, generators, labelled nulls, literals | `term`, `head`, `term_is_var`, `term_head`, `term_args`, `term_of_head`, and 3 more |
| `Spec/base_sig.v` | skim | 29 of 301 | Algebraic signatures (paper Def. 4.2) | `base_sig`, `sig_has_sort`, `sig_has_sym`, `syms_agree`, `sig_syms_agree`, `base_sig_wf`, and 2 more |
| `Spec/base_typeside.v` | **read** | 13 of 97 | Typeside: types, function symbols, equations | `ts_term`, `ts_ctx`, `ts_eq`, `typeside` |
| `Spec/base_schema.v` | **read** | 31 of 93 | Schema over a typeside: entities, foreign keys, attributes, equations | `sch_term`, `sch_eq`, `schema` |
| `Spec/base_instance.v` | **read** | 13 of 95 | Instance as a presentation: generators, labelled nulls, equations | `inst_term`, `inst_eq`, `inst_pres` |
| `Spec/base_mapping.v` | **read** | 42 of 116 | Mapping between two schemas | `att_image`, `mapping`, `map_en_img`, `map_fk_img`, `map_att_img` |
| `Spec/base_transform.v` | **read** | 75 of 167 | Transform between two instance presentations | `transform`, `tf_gen_img`, `tf_sk_img`, `tf_missing`, `tf_apply` |
| `Spec/base_transform_id_comp.v` | **read** | 114 of 636 | Identity transform, composite of two transforms, and when two transforms count as the same (`tf_same`) | `tf_id`, `tc_error`, `tc_gens`, `tc_sks`, `tf_comp`, `tm_names_in`, and 3 more |

## 2. What "equal" means

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/base_decide.v` | **read** | 26 of 179 | What a decider is: the question it is asked and the answers it may give | `dp_ctx`, `decide_reason`, `decide_answer`, `question_fn`, `built`, `decider`, and 2 more |
| `Spec/base_decide_free.v` | skim | 9 of 237 | CQL's free decider | `kb_eq`, `kb_theory` |
| `Spec/base_collage.v` | **read** | 144 of 360 | The collage: one combined theory of a typeside, schema or instance | `col_ts_lift`, `col_sch_lift`, `col_eq`, `collage`, `ts_ctx_to_col`, `ts_eq_to_col`, and 16 more |
| `Spec/base_decide_cong.v` | skim | 98 of 875 | CQL's congruence decider | `srt_eqb`, `head_eqb`, `sym_lookup`, `ctx_lookup`, `kb_sort` |
| `Spec/base_decide_sound.v` | **read** | 88 of 306 | What "provable from the equations" means, and what it means for a decider to answer rightly | `sort_of`, `ctx_declared`, `tm_subst`, `ctx_morphism`, `provable`, `question_ok`, and 1 more |
| `Spec/base_translate.v` | **read** | 96 of 291 | Translating a term along a mapping | `term_subst1`, `sch_term_lift`, `trans_error`, `trans_result`, `apply_path`, `map_trans_term` |
| `Spec/map_respects_lits.v` | **read** | 55 of 189 | A mapping respects its source schema's equations, with literals declared (see README, "wide literals") | `col_th_lits`, `col_eq_lits`, `map_respects_lits` |

## 3. Computing an instance's tables

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/base_saturate.v` | **read** | 322 of 619 | Entity-side saturation: the rows of each entity and the foreign-key tables, with a step limit | `first_keys`, `key_lookup`, `sat_stop`, `sat_run`, `has_type_type`, `sch_side_is_entity`, and 21 more |
| `Spec/base_diverge_guard.v` | skim | 101 of 418 | CQL's divergence warning, checked before saturation starts | `diverge_opts`, `dag`, `en_mem`, `dag_succs`, `new_vertices`, `dag_reach`, and 11 more |
| `Spec/base_saturate_correct.v` | skim | 19 of 230 | What it means for saturation to be correct | `col_theory`, `pres_provable` |
| `Spec/base_talg.v` | **read** | 249 of 521 | The type algebra of a saturated instance: its data values | `talg_gen`, `talg_term`, `talg`, `empty_set_eq_dec`, `talg_gen_eq_dec`, `talg_term_eqb`, and 16 more |

## 4. Checks CQL makes on its inputs

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/base_term_type.v` | skim | 357 of 606 | The sort check of one term | `no_key`, `has_key`, `maps_to`, `keys_agree`, `assoc_lookup`, `mem_dec`, and 11 more |
| `Spec/base_instance_check.v` | skim | 23 of 349 | Rejecting an ill-formed instance presentation | `ic_decls`, `ic_has_sort`, `ic_eq_wf`, `inst_wf` |
| `Spec/base_typeside_check.v` | skim | 22 of 300 | Rejecting an ill-formed typeside | `ts_decls`, `no_en_ctx`, `ts_has_type`, `ts_eq_wf`, `ts_wf` |
| `Spec/base_schema_check.v` | skim | 30 of 383 | Rejecting an ill-formed schema | `sch_decls`, `eq_ctxt`, `eq_ctxe`, `sch_has_sort`, `sch_eq_wf`, `sch_wf` |
| `Spec/base_mapping_check.v` | skim | 47 of 565 | Rejecting a mapping of the wrong shape | `dst_decls`, `fk_path_term`, `fk_img_has_sort`, `att_img_has_sort`, `fk_image_ok`, `att_image_ok`, and 1 more |
| `Spec/base_mapping_eqs.v` | skim | 28 of 594 | Checking that a mapping respects the source equations | `empty_set_eq_dec`, `trans_sch`, `eq_ctx2`, `eq_respected`, `map_respects_eqs` |
| `Spec/base_transform_shape.v` | skim | 418 of 852 | The shape check of a transform | `same_elems`, `same_map`, `same_elemsb`, `opt_eqb`, `same_mapb`, `same_elems_by`, and 37 more |
| `Spec/base_transform_check.v` | skim | 153 of 722 | The equation part of checking a transform (`tf_check`) | `tfc_src_decls`, `tfc_src_type`, `tfc_dst_type`, `tfc_trans`, `tfc_sort_eqb`, `tfc_ask`, and 12 more |

## 5. Delta

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/delta_inst.v` | **read** | 326 of 565 | Delta on instances | `delta_row`, `delta_row_eq_dec`, `delta_stop`, `delta_run`, `dl_bind`, `dl_of_option`, and 18 more |
| `Spec/delta_trans.v` | **read** | 218 of 414 | Delta on transforms | `delta_trans_stop`, `delta_trans_run`, `delta_trans_out`, `dt_bind`, `dt_of_src`, `dt_of_dst`, and 7 more |
| `Spec/delta_functor.v` | **read** | 162 of 259 | **Statements:** Delta respects identity and composition | `df_respects_rows`, `delta_functor_id`, `delta_functor_comp` |

## 6. Sigma

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/sigma_pres.v` | **read** | 77 of 199 | Sigma on presentations | `sigma_error`, `sigma_result`, `sigma_gens`, `sigma_eq`, `sigma_eqs`, `sigma_pres` |
| `Spec/sigma_tables.v` | **read** | 78 of 384 | Sigma as tables | `sigma_tables_stop`, `sigma_tables_out`, `sigma_tables_result`, `sigma_collage`, `sigma_tables` |
| `Spec/sigma_trans.v` | **read** | 146 of 600 | Sigma on transforms | `sigma_trans_stop`, `sigma_trans_run`, `sigma_trans_out`, `st_bind`, `st_map`, `sigma_trans_gen`, and 2 more |
| `Spec/sigma_functor.v` | **read** | 213 of 293 | **Statements:** Sigma respects identity and composition | `sigma_functor_id`, `sigma_functor_id_defined`, `sigma_functor_comp`, `sigma_functor_comp_defined` |

## 7. Sigma and Delta together

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/sd_counit.v` | **read** | 162 of 495 | The counit Sigma(Delta(J)) -> J | `sd_counit_stop`, `sd_counit_run`, `sd_counit_out`, `sdc_bind`, `sdc_map`, `sd_counit_gen`, and 3 more |
| `Spec/sd_unit.v` | **read** | 148 of 375 | The unit I -> Delta(Sigma(I)) | `sd_unit_stop`, `sd_unit_out`, `sd_unit_result`, `sd_unit_gen`, `sd_unit_convert`, `sd_unit_sk`, and 2 more |
| `Spec/sd_natural.v` | skim | 138 of 539 | The first statement of naturality; only its hypothesis definitions are used (its unit square is false as written, see README) | `tf_prov_same`, `sdn_decider_right`, `sdn_mapping_ok`, `sdn_mapping_respects`, `sdn_inst_on`, `sdn_tf_valid` |
| `Spec/sd_natural_lits.v` | **read** | 326 of 540 | **Statements:** the unit and counit are natural | `tf_prov_same_lits`, `sdn_tf_valid_lits`, `sd_unit_natural_lits`, `sd_counit_natural_lits` |
| `Spec/sd_triangles.v` | **read** | 215 of 349 | **Statements:** the two triangle laws | `sd_triangle_left`, `sd_triangle_right` |
| `Spec/sd_universal.v` | **read** | 311 of 449 | **Statements:** Sigma is left adjoint to Delta, in hom-set form | `sd_universal_from_sigma`, `sd_universal_from_delta`, `sd_universal` |
| `Spec/sd_valid.v` | **read** | 189 of 965 | **Statements:** the unit and counit are valid transforms | `sdv_decider_right`, `sdv_mapping_ok`, `sd_unit_valid`, `sd_counit_valid` |

## 8. Pi

| File | How | Lines reached | What it holds | Definitions reached |
|---|---|---|---|---|
| `Spec/pi_repr.v` | **read** | 27 of 242 | The representable instance of an entity | `repr_pres`, `repr_stop`, `repr_run`, `repr_tables` |
| `Spec/pi_inst.v` | **read** | 676 of 1316 | Pi on instances | `pi_unit_eq_dec`, `pi_stop`, `pi_run`, `pi_elem`, `pi_part`, `pi_out`, and 55 more |
| `Spec/pi_universal.v` | **read** | 724 of 1094 | The first statement that Pi is right adjoint to Delta; false as written (see README), but its definitions of the bijection are the ones the next file uses | `pu_hom`, `pu_val`, `pu_stop`, `pu_run`, `pu_obj_accepted`, `pu_term_values`, and 33 more |
| `Spec/pi_trans.v` | **read** | 259 of 555 | Pi on transforms | `pi_trans_stop`, `pi_trans_run`, `pi_trans_out`, `pt_bind`, `pt_map`, `pi_trans_value`, and 9 more |
| `Spec/pi_functor.v` | **read** | 219 of 316 | **Statements:** Pi respects identity and composition | `pf_row_eq_dec`, `pf_map_comp`, `pf_vals_after`, `pf_dec_fits`, `pf_respects_rows`, `pf_respects_eq`, and 2 more |
| `Spec/pi_inst_complete.v` | skim | 96 of 156 | What it means for Pi's class listing to be complete | `pic_sort`, `pic_eq`, `pi_inst_complete` |
| `Spec/pi_universal_nodup.v` | **read** | 275 of 424 | **Statement:** Pi is right adjoint to Delta, on schemas that list no entity twice | `pun_val_same`, `pun_hom_valid`, `pun_hom_same`, `pun_flat_valid_tf`, `pun_flat_same_tf`, `pun_bijection`, and 2 more |
