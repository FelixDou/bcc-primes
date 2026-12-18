import HalfAbel750
namespace PartSumHalf750
open Finset Complex ArcsMS ArcsMSCore ArcsMSChain

/-- The real square-root factor agrees with the principal complex power at positive naturals. -/
theorem term_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (l : ℕ) (hl : 0 < l) :
    ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
      (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) =
    (1 / Real.sqrt l) • mc χ t l := by
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hs : (Real.sqrt l : ℂ) = (l : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg l)]
    push_cast
    rfl
  rw [Complex.real_smul, mc]
  push_cast
  rw [hs, Complex.cpow_add _ _ hl0, Complex.cpow_neg]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- A prefix on the closed interval from 1 equals the range sum, since `mc 0 = 0`. -/
theorem prefix_nat {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (i : ℕ) :
    pre χ t (i : ℝ) = ∑ j ∈ range (i + 1), mc χ t j := by
  have hset : Icc 1 i = Ico 1 (i + 1) := by ext j; simp
  simp only [pre, Nat.floor_natCast]
  rw [hset, sum_Ico_eq_sub _ (by omega : 1 ≤ i + 1)]
  simp [mc]

/-- C11, with no dependencies on other graph statements. -/
theorem main : PartSumHalf := by
  intro q χ t N K E hN hK hE hp a b ha hb
  have hN0 : 0 ≤ N := by linarith
  have hR : 0 ≤ K * E := mul_nonneg hK hE
  have hright : 0 ≤ 3 * K * N ^ (1 / 2 : ℝ) * E := by positivity
  have hmR : N ≤ (⌈a⌉₊ : ℝ) := ha.trans (Nat.le_ceil a)
  have hm : 2 ≤ ⌈a⌉₊ := by exact_mod_cast (show (2 : ℝ) ≤ (⌈a⌉₊ : ℝ) by linarith)
  by_cases hb0 : 0 ≤ b
  · by_cases hmn : ⌈a⌉₊ ≤ ⌊b⌋₊
    · have hnR : (⌊b⌋₊ : ℝ) ≤ 2 * N := (Nat.floor_le hb0).trans hb
      have hlow : N / 2 ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ ⌈a⌉₊)]
        norm_num
        linarith
      have hprefix : ∀ i : ℕ, ⌈a⌉₊ - 1 ≤ i → i ≤ ⌊b⌋₊ →
          ‖∑ j ∈ range (i + 1), mc χ t j‖ ≤ (K * E) * i := by
        intro i hi hi2
        rw [← prefix_nat]
        have h := hp (i : ℝ) (hlow.trans (Nat.cast_le.mpr hi)) ((Nat.cast_le.mpr hi2).trans hnR)
        convert h using 1 <;> ring
      have H := HalfAbel750.norm_abel (mc χ t) ⌈a⌉₊ ⌊b⌋₊ (K * E) (by omega) hmn hR hprefix
      have hset : Icc ⌈a⌉₊ ⌊b⌋₊ = Ico ⌈a⌉₊ (⌊b⌋₊ + 1) := by ext j; simp
      have heq : (∑ l ∈ Icc ⌈a⌉₊ ⌊b⌋₊,
          ((ArithmeticFunction.moebius l : ℤ) : ℂ) * χ l /
            (l : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ l ∈ Ico ⌈a⌉₊ (⌊b⌋₊ + 1), (1 / Real.sqrt l) • mc χ t l := by
        rw [← hset]
        apply sum_congr rfl
        intro l hl
        exact term_eq χ t l (by have := (mem_Icc.1 hl).1; omega)
      rw [heq]
      have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
      have hs : 2 * Real.sqrt (⌊b⌋₊ : ℝ) ≤ 3 * Real.sqrt N := by
        have hs0 := Real.sqrt_nonneg (⌊b⌋₊ : ℝ)
        have hs1 := Real.sq_sqrt (Nat.cast_nonneg ⌊b⌋₊ : (0 : ℝ) ≤ ⌊b⌋₊)
        have hs2 := Real.sq_sqrt hN0
        nlinarith
      calc _ ≤ 2 * (K * E) * Real.sqrt ⌊b⌋₊ := H
        _ ≤ 3 * K * N ^ (1 / 2 : ℝ) * E := by
          rw [← Real.sqrt_eq_rpow]
          nlinarith [mul_le_mul_of_nonneg_left hs hR]
    · rw [Icc_eq_empty_of_lt (by omega : ⌊b⌋₊ < ⌈a⌉₊), sum_empty, norm_zero]
      exact hright
  · rw [Nat.floor_of_nonpos (le_of_not_ge hb0), Icc_eq_empty_of_lt (by omega : 0 < ⌈a⌉₊), sum_empty, norm_zero]
    exact hright
end PartSumHalf750
