import PinsC514

/-! Proof of the frozen closed pins `RootEdge487.DefsPins` (node n93, RootEdgeDefs487.lean,
sha256 61c14e72...), assembled from the lemmas of PinsA514, PinsB514 and PinsC514 in the order of
the frozen statement. Proof only: no frozen definition is restated. -/

namespace RootEdgeDefsProof514
open Reg Count Dirty Engine EngineRoot RootDecomp479 RootEdge487 MeasureTheory
open PinsA514 PinsB514 PinsC514

theorem pins : RootEdge487.DefsPins := by
  unfold RootEdge487.DefsPins
  exact ⟨valid_F, not_valid_F, U_F, U_F', v_F, cp_F, size_kz, size_ku, sum_F, sum_F', u_F,
    alpha_val, CT_F, W_F, CM_F, D1_F, D2_F, CN_F, CB_F, D1_F0, D2_F0,
    mk_kp_ff, mk_kp_ft, mk_kp_tf, mk_kp_tt, mk_km_ff, mk_km_ft, mk_km_tf, mk_km_tt,
    mk_zero, mk_kuY, Q_set, Q_vol, Q_valid, cellUnion_Q, cellUnion_empty, Q0_pins, Q_not_valid,
    arithK_modes,
    fun X => ⟨at_Xe X, f_Xe X, not_active_Xe X, active_X0 X, lists_Xe X, lists_X0 X,
      keys_Xe X, keys_X0_card X, keys_X0_half X, keys_X0_neg X, rfl, rfl, rfl,
      weight_Xe X, weight_X0 X, densG_Xe X, density_Xe X, primes_Xe X, modulus_Xe X,
      not_bad_Xe X ku ∅ 0, not_badRoot_Xe X ku 0 ∅ 0, bad_X0 X ∅ 0, badRoot_X0 X 1 ∅ 0,
      region_Xe X, region_X0 X, linesAt_Xe X, count_Xe X, count_X0 X, count_X0_00 X,
      region_X0_00 X, inner_comp_rev X, card_X0 X, model_X0_pt X, modelInt_X0 X, oneMass_X0 X,
      H_Xe X, rootBound_Xe X, boundary_Xe X, badCuts_Xe X, badCuts_X0 X⟩⟩


end RootEdgeDefsProof514
