(* Piece eval-comp-law: the eval half, eval_comp_iso, assembled
   from the proved steps of eval_comp_law_iface.v and its three
   sub-interfaces (o12, path, o1eqs). The co-eval half (coeval_comp_iso)
   is not proved here. *)

From CqlCoq Require Import Spec.eval_comp_law.
From CqlCoq Require Import Proofs.eval_comp_law_iface
  Proofs.eval_comp_law_o12_iface Proofs.eval_comp_law_path_iface
  Proofs.eval_comp_law_o1eqs_iface.
From CqlCoq Require
  Proofs.eval_comp_law_s_block Proofs.eval_comp_law_s_where_q1
  Proofs.eval_comp_law_s_where_q Proofs.eval_comp_law_s_where_q2
  Proofs.eval_comp_law_s_rows_o Proofs.eval_comp_law_s_rows_o1
  Proofs.eval_comp_law_s_rows_o12 Proofs.eval_comp_law_s_read
  Proofs.eval_comp_law_s_decl Proofs.eval_comp_law_s_split
  Proofs.eval_comp_law_s_w1 Proofs.eval_comp_law_s_maps
  Proofs.eval_comp_law_s_inj Proofs.eval_comp_law_s_onto
  Proofs.eval_comp_law_s_reflect
  Proofs.eval_comp_law_o12_s_entry Proofs.eval_comp_law_o12_s_t2
  Proofs.eval_comp_law_o12_s_o1_fks Proofs.eval_comp_law_o12_s_read_iff
  Proofs.eval_comp_law_o12_s_img Proofs.eval_comp_law_o12_s_dst_where
  Proofs.eval_comp_law_o1eqs_s_carry_typed Proofs.eval_comp_law_o1eqs_s_teq
  Proofs.eval_comp_law_o1eqs_s_ask_provable
  Proofs.eval_comp_law_o1eqs_s_where_val
  Proofs.eval_comp_law_o1eqs_s_t_models
  Proofs.eval_comp_law_o1eqs_s_frozen_sound
  Proofs.eval_comp_law_o1eqs_s_fk_cell Proofs.eval_comp_law_o1eqs_s_cell_path
  Proofs.eval_comp_law_o1eqs_s_rows_eq
  Proofs.eval_comp_law_path_s_pth_side_value
  Proofs.eval_comp_law_path_s_pth_row_canon
  Proofs.eval_comp_law_path_s_w2_eq_typed Proofs.eval_comp_law_path_s_w2_lhs_iff
  Proofs.eval_comp_law_path_s_w2_question
  Proofs.eval_comp_law_path_s_fkc_src Proofs.eval_comp_law_path_s_fkc_dst
  Proofs.eval_comp_law_path_s_fkc_q2_img Proofs.eval_comp_law_path_s_fkc_o_fk
  Proofs.eval_comp_law_path_s_fkc_o12_fk Proofs.eval_comp_law_path_s_fkc_fits.

Theorem ecl_o1_eqs_done : ecl_o12_o1_eqs.
Proof.
  exact (ecl_oe_assemble
    Proofs.eval_comp_law_o1eqs_s_carry_typed.ecl_oe_carry_typed_proof
    Proofs.eval_comp_law_o1eqs_s_teq.ecl_oe_teq_proof
    Proofs.eval_comp_law_o1eqs_s_ask_provable.ecl_oe_ask_provable_proof
    Proofs.eval_comp_law_o1eqs_s_where_val.ecl_oe_where_val_proof
    Proofs.eval_comp_law_o1eqs_s_t_models.ecl_oe_t_models_proof
    Proofs.eval_comp_law_o1eqs_s_frozen_sound.ecl_oe_frozen_sound_proof
    Proofs.eval_comp_law_o1eqs_s_fk_cell.ecl_oe_fk_cell_proof
    Proofs.eval_comp_law_o1eqs_s_cell_path.ecl_oe_cell_path_proof
    Proofs.eval_comp_law_o1eqs_s_rows_eq.ecl_oe_rows_eq_proof).
Qed.

Theorem ecl_o12_closed_done : ecl_s_o12_closed.
Proof.
  exact (ecl_o12_assemble
    Proofs.eval_comp_law_s_block.ecl_s_block_proof
    Proofs.eval_comp_law_s_where_q2.ecl_s_where_q2_proof
    Proofs.eval_comp_law_s_rows_o12.ecl_s_rows_o12_proof
    Proofs.eval_comp_law_o12_s_entry.ecl_o12_entry_proof
    Proofs.eval_comp_law_o12_s_t2.ecl_o12_t2_proof
    Proofs.eval_comp_law_o12_s_o1_fks.ecl_o12_o1_fks_proof
    ecl_o1_eqs_done
    Proofs.eval_comp_law_o12_s_read_iff.ecl_o12_read_iff_proof
    Proofs.eval_comp_law_o12_s_img.ecl_o12_img_proof
    Proofs.eval_comp_law_o12_s_dst_where.ecl_o12_dst_where_proof).
Qed.

Theorem ecl_w2_done : ecl_s_w2.
Proof.
  exact (ecl_w2_assemble
    Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
    Proofs.eval_comp_law_path_s_pth_side_value.ecl_pth_side_value_proof
    Proofs.eval_comp_law_path_s_pth_row_canon.ecl_pth_row_canon_proof
    Proofs.eval_comp_law_path_s_w2_eq_typed.ecl_w2_eq_typed_proof
    Proofs.eval_comp_law_path_s_w2_lhs_iff.ecl_w2_lhs_iff_proof
    Proofs.eval_comp_law_path_s_w2_question.ecl_w2_question_proof).
Qed.

Theorem ecl_fk_commute_done : ecl_s_fk_commute.
Proof.
  exact (ecl_fkc_assemble ecl_w2_done
    Proofs.eval_comp_law_s_rows_o12.ecl_s_rows_o12_proof
    Proofs.eval_comp_law_path_s_pth_side_value.ecl_pth_side_value_proof
    Proofs.eval_comp_law_path_s_pth_row_canon.ecl_pth_row_canon_proof
    Proofs.eval_comp_law_path_s_fkc_src.ecl_fkc_src_proof
    Proofs.eval_comp_law_path_s_fkc_dst.ecl_fkc_dst_proof
    Proofs.eval_comp_law_path_s_fkc_q2_img.ecl_fkc_q2_img_proof
    Proofs.eval_comp_law_path_s_fkc_o_fk.ecl_fkc_o_fk_proof
    Proofs.eval_comp_law_path_s_fkc_o12_fk.ecl_fkc_o12_fk_proof
    Proofs.eval_comp_law_path_s_fkc_fits.ecl_fkc_fits_proof).
Qed.

Theorem eval_comp_iso_half : Spec.eval_comp_law.eval_comp_iso.
Proof.
  exact (ecl_assemble_eval
    Proofs.eval_comp_law_s_block.ecl_s_block_proof
    Proofs.eval_comp_law_s_where_q1.ecl_s_where_q1_proof
    Proofs.eval_comp_law_s_where_q.ecl_s_where_q_proof
    Proofs.eval_comp_law_s_where_q2.ecl_s_where_q2_proof
    Proofs.eval_comp_law_s_rows_o.ecl_s_rows_o_proof
    Proofs.eval_comp_law_s_rows_o1.ecl_s_rows_o1_proof
    Proofs.eval_comp_law_s_rows_o12.ecl_s_rows_o12_proof
    Proofs.eval_comp_law_s_read.ecl_s_read_proof
    Proofs.eval_comp_law_s_decl.ecl_s_decl_proof
    Proofs.eval_comp_law_s_split.ecl_s_split_proof
    Proofs.eval_comp_law_s_w1.ecl_s_w1_proof
    ecl_w2_done
    Proofs.eval_comp_law_s_maps.ecl_s_maps_proof
    Proofs.eval_comp_law_s_inj.ecl_s_inj_proof
    Proofs.eval_comp_law_s_onto.ecl_s_onto_proof
    Proofs.eval_comp_law_s_reflect.ecl_s_reflect_proof
    ecl_fk_commute_done ecl_o12_closed_done).
Qed.

Print Assumptions eval_comp_iso_half.
