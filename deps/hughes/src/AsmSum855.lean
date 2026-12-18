import EngAsmDefs

/-! Local-only final arithmetic, the paper 1039; assembly step (5). -/
namespace Asm855

/-- The last exponent comparison has a half power to spare, uniformly in real D. -/
theorem final_power (L D F : ℝ) (hL : 1 ≤ L) (hF : F = 2 * D + 2) :
    L ^ ((1 : ℝ)/2 - F/2) ≤ L ^ (-D) := by
  apply Real.rpow_le_rpow_of_exponent_le hL
  have hexp : (1 : Real)/2 - F/2 = -D - 1/2 := by rw [hF]; ring
  rw [hexp]
  linarith

/-- F=2D+2 allows theta<=1, uniformly in real D. -/
theorem sum_bound {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N L θ D F K cX x : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hcX : 0 ≤ cX) (hx : 0 ≤ x)
    (hL : 1 ≤ L) (hθ : θ ≤ 1) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * K * L ^ θ + 1)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * L ^ (-F/2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * K + 1) * B * cX) * x * L ^ (-D) := by
  have hLp : 0 < L := by linarith
  have hpow : 0 ≤ L ^ (-F/2) := (Real.rpow_pos_of_pos hLp _).le
  have htheta : L ^ θ ≤ L := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL hθ
  have hcnt : (S.card : ℝ) ≤ (2 * K + 1) * L := by
    nlinarith [mul_le_mul_of_nonneg_left htheta (show 0 ≤ 2 * K by positivity)]
  have hcx : 0 ≤ cX * x := mul_nonneg hcX hx
  have hper : ∀ j ∈ S, ‖T j‖ ≤ B * (cX * x) * L ^ (-F/2) := by
    intro j hj
    apply (hT j hj).trans
    calc
      B * M * N * L ^ (-F/2) = (B * (M * N)) * L ^ (-F/2) := by ring
      _ ≤ (B * (cX * x)) * L ^ (-F/2) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hB) hpow
  have hc : 0 ≤ B * (cX * x) * L ^ (-F/2) := by positivity
  calc
    ‖∑ j ∈ S, T j‖ ≤ ∑ j ∈ S, ‖T j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, B * (cX * x) * L ^ (-F/2) := Finset.sum_le_sum hper
    _ = (S.card : ℝ) * (B * (cX * x) * L ^ (-F/2)) := by simp
    _ ≤ ((2 * K + 1) * L) *
        (B * (cX * x) * L ^ (-F/2)) := mul_le_mul_of_nonneg_right hcnt hc
    _ = (((2 * K + 1) * B * cX) * x) * L ^ (1 - F/2) := by
      rw [sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_one]
      ring
    _ = (((2 * K + 1) * B * cX) * x) * L ^ (-D) := by
      have hexp : (1 : ℝ) - F/2 = -D := by rw [hF]; ring
      rw [hexp]

/-- The requested log-x form, with natural K0 and theta<1/2. -/
theorem log_sum_bound {ι : Type*} (S : Finset ι) (T : ι → ℂ)
    (B M N θ D F cX x : ℝ) (K0 : ℕ)
    (hB : 0 ≤ B) (hcX : 0 ≤ cX) (hx : 0 ≤ x)
    (hL : 1 ≤ Real.log x) (hθ : θ < (1 : ℝ)/2) (hF : F = 2 * D + 2)
    (hcard : (S.card : ℝ) ≤ 2 * (K0 : ℝ) * Real.log x ^ θ + 1)
    (hMN : M * N ≤ cX * x)
    (hT : ∀ j ∈ S, ‖T j‖ ≤ B * M * N * Real.log x ^ (-F/2)) :
    ‖∑ j ∈ S, T j‖ ≤ ((2 * (K0 : ℝ) + 1) * B * cX) * x * Real.log x ^ (-D) := by
  exact sum_bound S T B M N (Real.log x) θ D F K0 cX x hB
    (Nat.cast_nonneg K0) hcX hx hL (by linarith) hF hcard hMN hT

end Asm855