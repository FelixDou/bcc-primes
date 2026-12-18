import MajFoldPlan

/-!
Proof of the frozen `ArcsFold.ArcsMJ.AdmSupport` (the paper line 1043).

From Adm: M <= M1 <= M2 <= 2M, so 0 <= M, and every m in the window (M1, M2] is a
positive integer, where |m^(iv)| = 1, |g0| <= 1, |mu| <= 1 and the indicator is 0 or 1.
Outside the window alpha m = 0.
-/

namespace Op844AdmS

open Complex ArcsFold.ArcsAL

/-- |r^(iv)| = 1 for a positive real r. -/
lemma norm_rpow_I (r : ℝ) (hr : 0 < r) (v : ℝ) : ‖(r : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
  simp

/-- The window of Adm lies in the positive reals. -/
lemma window_pos {M M1 M2 : ℝ} (hM1 : M ≤ M1) (h12 : M1 ≤ M2) (hM2 : M2 ≤ 2 * M)
    {m : ℤ} (hm : M1 < (m : ℝ)) : (0 : ℝ) < (m : ℝ) := by
  have hM : 0 ≤ M := by linarith
  linarith

lemma intCast_eq_ofReal (m : ℤ) : (m : ℂ) = (((m : ℝ)) : ℂ) := by
  push_cast
  rfl

theorem admSupport : ArcsFold.ArcsMJ.AdmSupport := by
  intro x κ M α hα
  obtain ⟨v, M1, M2, g0, _hv, hM1, h12, hM2, hg, hrep⟩ := hα
  refine ⟨fun m hm => ?_, fun m => ?_⟩
  · rw [hrep m] at hm
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    · rw [ite_eq_right hc] at hm
      exact absurd rfl hm
  · rw [hrep m]
    by_cases hc : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [ite_eq_left hc]
      have hpos := window_pos hM1 h12 hM2 hc.1
      have h1 : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        rw [intCast_eq_ofReal]
        exact norm_rpow_I (m : ℝ) hpos v
      have h3 : ∀ k : ℕ, ‖(((ArithmeticFunction.moebius k : ℤ) : ℂ))‖ ≤ 1 := by
        intro k
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have h4 : ∀ P : Prop, ∀ [Decidable P], ‖(if P then (1 : ℂ) else 0)‖ ≤ 1 := by
        intro P _
        split_ifs <;> simp
      rw [norm_mul, norm_mul, norm_mul, h1, one_mul]
      calc _ ≤ (1 : ℝ) * 1 * 1 := by
            gcongr
            · exact hg _
            · exact h3 _
            · exact h4 _
        _ = 1 := by ring
    · rw [ite_eq_right hc, norm_zero]
      exact zero_le_one

end Op844AdmS
