import ArcL2Plan

/-! A direct proof from the frozen admissibility definition; no analytic input. -/
namespace ArcsALAdm766

open Complex

/-- The support and norm conclusions hold without a separate positivity hypothesis on M. -/
theorem allBounds766 (x κ M : ℝ) (α : ℤ → ℂ) (hα : ArcsAL.Adm x κ M α) :
    (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
    (∀ m : ℤ, ‖α m‖ ≤ 1) := by
  rcases hα with ⟨v, M1, M2, g0, hv, hM1, h12, hM2, hg0, hformula⟩
  have hM : 0 ≤ M := by linarith
  constructor
  · intro m hm
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · exact ⟨lt_of_le_of_lt hM1 hw.1, hw.2.trans hM2⟩
    · have hz : α m = 0 := by rw [hformula m, if_neg hw]
      exact (hm hz).elim
  · intro m
    rw [hformula m]
    by_cases hw : M1 < (m : ℝ) ∧ (m : ℝ) ≤ M2
    · rw [if_pos hw]
      have hm : 0 < (m : ℝ) := lt_of_le_of_lt (hM.trans hM1) hw.1
      have hphase : ‖(m : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
        have hcast : (m : ℂ) = ((m : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos hm]
        simp
      have hmob : ‖((ArithmeticFunction.moebius
          (ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat) : ℤ) : ℂ)‖ ≤ 1 := by
        have hh := ArithmeticFunction.abs_moebius_le_one
          (n := ArcsAL.rPart (Real.exp (Real.log x ^ (1 - κ))) m.toNat)
        rw [Complex.norm_intCast]
        exact_mod_cast hh
      split_ifs
      · simp only [mul_one, norm_mul, hphase, one_mul]
        exact mul_le_one₀ (hg0 _) (norm_nonneg _) hmob
      · simp
    · rw [if_neg hw]
      simp

/-- The exact frozen statement of n18. -/
theorem admBounds766 : ArcsALPlan.AdmBounds := by
  intro x κ M α _ hα
  exact allBounds766 x κ M α hα

end ArcsALAdm766
