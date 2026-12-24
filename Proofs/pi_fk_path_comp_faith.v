(* pfc_faithful_all on its own, piece pi-fk-path-comp.
   Split out of Proofs/pi_fk_path_comp.v so that the wide chain
   (Proofs/pi_fk_path_comp_wide_long.v) can depend on it without
   depending on Proofs/pi_fk_path_comp.v, which needs the wide chain
   for pi_fk_path_comp_proof (Proofs/pi_fk_path_comp_enum_iface.v).
   Proofs.pi_fk_path_comp.pfc_faithful_all is defined as this term. *)
From CqlCoq Require Proofs.delta_pres_decider_faithful Proofs.dpf_to_ppf_bridge.

(* ppf_delta_faithful holds at every argument. *)
Definition pfc_faithful_all :=
  Proofs.dpf_to_ppf_bridge.dpf_to_ppf_bridge_proof
    Proofs.delta_pres_decider_faithful.delta_pres_decider_faithful_proof.
