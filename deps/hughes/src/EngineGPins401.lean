import EngineGThree401

/-!
# Proof of `EngineG.GPins` (n23)

(i) A non-list `G` is the list of no state, so every term of `u_G`, `u_{ω,G}` vanishes.
(ii) `(A_ω A_ω^*)^0 = 1`.
(iii) `k0` has no site, so every state's list is `∅`.
(iv), (v) Kernel evaluation and the computation of `M_1^{(G01)}` in `EngineGThree401`.
-/

namespace EngineGPins401

open Reg Matrix Engine EngineG EngineGThree401

theorem pins_i (D : Setup) (G : Finset D.S) (hG : ¬ IsG D G) :
    uG D G = 0 ∧ (∀ ω : Omega D, uomG D ω G = 0) ∧
      ∀ (AAA : Matrix (State D) (State D) ℂ) (R : ℕ), momentG D AAA R G = 0 := by
  have hs : ∀ s : State D, grp s ≠ G := by
    intro s h
    apply hG
    rw [← h]
    exact s.2
  have hu : ∀ ω : Omega D, uomG D ω G = 0 := by
    intro ω
    unfold uomG
    exact Finset.sum_eq_zero (fun s _ => if_neg (fun h => hs s h.2))
  refine ⟨?_, hu, fun AAA R => ?_⟩
  · funext x
    simp only [uG, Pi.zero_apply, if_neg (hs x.1.1)]
  · unfold momentG
    simp only [hu, star_zero, Matrix.mulVec_zero, dotProduct_zero, Finset.sum_const_zero,
      mul_zero]

theorem pins_ii (D : Setup) (AAA : Matrix (State D) (State D) ℂ) (G : Finset D.S) :
    momentG D AAA 0 G =
      (Fintype.card (Omega D) : ℂ)⁻¹ * ∑ ω : Omega D, star (uomG D ω G) ⬝ᵥ uomG D ω G := by
  unfold momentG
  simp only [pow_zero, Matrix.one_mulVec]

theorem grp_k0 (s : State k0) : grp s = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun p _ => Fin.elim0 (p : Fin 0))

theorem uG_k0 : uG k0 ∅ = bu k0 := by
  funext x
  simp only [uG, if_pos (grp_k0 x.1.1)]

theorem uomG_k0 (ω : Omega k0) : uomG k0 ω ∅ = uom k0 ω := by
  unfold uomG uom
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp only [grp_k0 s, and_true]

theorem momentG_k0 (AAA : Matrix (State k0) (State k0) ℂ) (R : ℕ) :
    momentG k0 AAA R ∅ = moment k0 AAA R := by
  unfold momentG moment
  simp only [uomG_k0]

theorem gPins : EngineG.GPins :=
  ⟨pins_i, pins_ii, filter_k0, uG_k0, momentG_k0, filter_noList, card_omega_three, C_three_sq,
    card_lists_three, momentG_value⟩

end EngineGPins401
