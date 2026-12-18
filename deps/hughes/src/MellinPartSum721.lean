import MsPlan
import MellinUnweight721

namespace MellinWork721
open Finset Complex

theorem partSum : ArcsMSPlan.PartSum := by
  intro hscale δ B C A hδ hB hC hA
  obtain ⟨K, x0, h⟩ := hscale δ B C A hδ hB hC hA
  refine ⟨2 * Real.sqrt 2 * max K 0, max x0 2, ?_⟩
  intro x hx H hHlo hHhi q χ hq hqB t ht a b ha hb
  have hx2 : 2 ≤ x := (le_max_right x0 2).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hH : 0 < H := (Real.rpow_pos_of_pos hxpos (δ / 2)).trans_le hHlo
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  let M := max K 0 * H ^ (1 / 2 : ℝ) * Real.log x ^ (-A)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hn : (⌊b⌋₊ : ℝ) ≤ 2 * H := by
    by_cases hb0 : 0 ≤ b
    · exact (Nat.floor_le hb0).trans hb
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb0)]
      simpa using (mul_pos (by norm_num : (0 : ℝ) < 2) hH).le
  let c : ℕ → ℂ := fun l => ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
    (l : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)
  have hp : ∀ k, ⌈a⌉₊ ≤ k → k ≤ ⌊b⌋₊ → ‖∑ l ∈ Icc ⌈a⌉₊ k, c l‖ ≤ M := by
    intro k hmk hkn
    have hkbound : (k : ℝ) ≤ 2 * H := (Nat.cast_le.mpr hkn).trans hn
    have h' := h x ((le_max_left x0 2).trans hx) H hHlo hHhi q χ hq hqB t ht a
      (k : ℝ) ha hkbound
    simp only [Nat.floor_natCast] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left K 0)
        (Real.rpow_nonneg hH.le _)) (Real.rpow_nonneg hlog _))
  have habel := norm_sum_Icc_sqrt_mul_le c ⌈a⌉₊ ⌊b⌋₊ M H hM hn hp
  have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, (Real.sqrt l : ℂ) * c l) =
      ∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊, ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l *
        (l : ℂ) ^ ((t : ℂ) * I) := by
    apply sum_congr rfl
    intro l hl
    apply sqrt_mul_mstt_term
    exact lt_of_lt_of_le (Nat.ceil_pos.mpr (hH.trans_le ha)) (mem_Icc.mp hl).1
  rw [heq] at habel
  calc
    _ ≤ 2 * M * Real.sqrt (2 * H) := habel
    _ = (2 * Real.sqrt 2 * max K 0) * H * Real.log x ^ (-A) := by
      dsimp [M]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = (2 * Real.sqrt 2 * max K 0) * (Real.sqrt H) ^ 2 * Real.log x ^ (-A) := by ring
        _ = _ := by rw [Real.sq_sqrt hH.le]

end MellinWork721
