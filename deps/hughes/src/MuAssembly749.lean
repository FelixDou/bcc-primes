import MsChain

open Complex Finset ArcsMSChain

namespace MuAssembly749

lemma mu_abs_sum_le {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ x := by
  calc
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        ∑ n ∈ Icc 1 ⌊x⌋₊, |((ArithmeticFunction.moebius n : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
    _ = (⌊x⌋₊ : ℝ) := by simp
    _ ≤ x := Nat.floor_le hx

lemma norm_complex_sum (x : ℝ) :
    ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ =
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| := by
  have hcast : (∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)) =
      ((∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- The extension also holds for A = 0, and returns an explicit constant. -/
theorem assembly_nonneg (A K X1 : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ x : ℝ, X1 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        K * x * Real.log x ^ (-A)) :
    ∀ x : ℝ, 2 ≤ x →
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
        max K (Real.log (max X1 2) ^ A) * x * Real.log x ^ (-A) := by
  intro x hx
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hweight : 0 ≤ Real.log x ^ (-A) := (Real.rpow_pos_of_pos hlogpos _).le
  by_cases hlarge : X1 ≤ x
  · rw [← norm_complex_sum]
    exact (hbound x hlarge).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) hweight)
  · have hxm : x ≤ max X1 2 := (le_of_not_ge hlarge).trans (le_max_left _ _)
    have hlogs : Real.log x ≤ Real.log (max X1 2) := Real.log_le_log hxpos hxm
    have hp : Real.log x ^ A ≤ Real.log (max X1 2) ^ A :=
      Real.rpow_le_rpow hlogpos.le hlogs hA
    have hcancel : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
      rw [← Real.rpow_add hlogpos]
      simp
    have hone : 1 ≤ max K (Real.log (max X1 2) ^ A) * Real.log x ^ (-A) := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_right (hp.trans (le_max_right _ _)) hweight
    calc
      |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ x :=
        mu_abs_sum_le hxpos.le
      _ ≤ x * (max K (Real.log (max X1 2) ^ A) * Real.log x ^ (-A)) := by
        simpa using mul_le_mul_of_nonneg_left hone hxpos.le
      _ = max K (Real.log (max X1 2) ^ A) * x * Real.log x ^ (-A) := by ring

theorem muAssembly : MuAssembly := by
  intro A K X1 hA hbound
  exact ⟨max K (Real.log (max X1 2) ^ A), assembly_nonneg A K X1 hA.le hbound⟩

end MuAssembly749
