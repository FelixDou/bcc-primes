import MellinAbel721

namespace MellinWork721
open Finset Complex

theorem sqrt_mul_mstt_term (l : ℕ) (hl : 0 < l) (z : ℂ) (t : ℝ) :
    (Real.sqrt l : ℂ) * (z / (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) =
      z * (l : ℂ) ^ ((t : ℂ) * I) := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hs : (Real.sqrt l : ℂ) = (l : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg l)]
    push_cast
    rfl
  rw [hs]
  simp only [div_eq_mul_inv]
  rw [← Complex.cpow_neg]
  calc
    (l : ℂ) ^ (1 / 2 : ℂ) *
        (z * (l : ℂ) ^ (-((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I))) =
        z * ((l : ℂ) ^ (1 / 2 : ℂ) *
          (l : ℂ) ^ (-((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I))) := by ring
    _ = z * (l : ℂ) ^ ((t : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ hl0]
      congr 2
      push_cast
      ring

/-- The elementary unweighted consequence of Mstt, with the same scale X.
The constant is nonnegative and uniform in character, twist and interval. -/
theorem mstt_unweighted_at_scale (hmstt : ArcsMS.MsttBody)
    (α E : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hE : 0 < E) :
    ∃ K X0 : ℝ, 0 ≤ K ∧ 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → (q : ℝ) ≤ Real.log X ^ E →
      ∀ t : ℝ, |t| ≤ X → ∀ a b : ℝ, X ^ α ≤ a → b ≤ 2 * X ^ α →
        ‖∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
            (l : ℂ) ^ ((t : ℂ) * I)‖ ≤ K * X ^ α * Real.log X ^ (-E) := by
  obtain ⟨K, X0, h⟩ := hmstt α E hα hα1 hE
  refine ⟨2 * Real.sqrt 2 * max K 0, max X0 1, by positivity, le_max_right _ _, ?_⟩
  intro X hX q χ hq hqE t ht a b ha hb
  have hX1 : 1 ≤ X := (le_max_right X0 1).trans hX
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX1
  have hH : 0 < X ^ α := Real.rpow_pos_of_pos hX0 α
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
  let M := max K 0 * X ^ (α / 2) * Real.log X ^ (-E)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : (⌊b⌋₊ : ℝ) ≤ 2 * X ^ α := by
    by_cases hb0 : 0 ≤ b
    · exact (Nat.floor_le hb0).trans hb
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb0)]
      simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hH).le
  let c : ℕ → ℂ := fun l => ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
    (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)
  have hp : ∀ k, ⌈a⌉₊ ≤ k → k ≤ ⌊b⌋₊ → ‖∑ l ∈ Icc ⌈a⌉₊ k, c l‖ ≤ M := by
    intro k hmk hkn
    have hkbound : (k : ℝ) ≤ 2 * X ^ α := (Nat.cast_le.mpr hkn).trans hn
    have h' := h X ((le_max_left X0 1).trans hX) q χ hq hqE (-t)
      (by simpa only [abs_neg] using ht) a (k : ℝ) ha hkbound
    simp only [Nat.floor_natCast] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (Real.rpow_nonneg hX0.le _)) (Real.rpow_nonneg hlog _))
  have habel := norm_sum_Icc_sqrt_mul_le c ⌈a⌉₊ ⌊b⌋₊ M (X ^ α) hM hn hp
  have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, (Real.sqrt l : ℂ) * c l) =
      ∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
        (l : ℂ) ^ ((t : ℂ) * I) := by
    apply sum_congr rfl
    intro l hl
    apply sqrt_mul_mstt_term
    exact lt_of_lt_of_le ((Nat.ceil_pos.mpr (hH.trans_le ha))) (mem_Icc.mp hl).1
  rw [heq] at habel
  have hhalf : X ^ (α / 2) = Real.sqrt (X ^ α) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hs : Real.sqrt (2 * X ^ α) = Real.sqrt 2 * Real.sqrt (X ^ α) :=
    Real.sqrt_mul (by norm_num) _
  calc
    _ ≤ 2 * M * Real.sqrt (2 * X ^ α) := habel
    _ = (2 * Real.sqrt 2 * max K 0) * X ^ α * Real.log X ^ (-E) := by
      dsimp [M]
      rw [hhalf, hs]
      calc
        _ = (2 * Real.sqrt 2 * max K 0) * (Real.sqrt (X ^ α)) ^ 2 *
            Real.log X ^ (-E) := by ring
        _ = _ := by rw [Real.sq_sqrt hH.le]

end MellinWork721
