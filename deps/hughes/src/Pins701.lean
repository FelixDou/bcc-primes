import ZsPlan

/-!
# Proof of `ArcsZSPlan.Pins` (node n17, stage step 2), unit.

Fresh namespace `ArcsPins701`. Imports the frozen `ZsPlan` by name and restates nothing.
-/

namespace ArcsPins701

open ArcsMV ArcsZS ArcsZSPlan

theorem lit762 : (76.2 : ℝ) = 381 / 5 := by norm_num

theorem lit445 : (4.45 : ℝ) = 89 / 20 := by norm_num

theorem fordIff : (FordZeta ↔ ∀ σ t : ℝ, 3 ≤ t → 1 / 2 ≤ σ → σ ≤ 1 →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        381 / 5 * t ^ (89 / 20 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ)) := by
  unfold FordZeta
  rw [lit762, lit445]

theorem sigmaOne : ∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * Real.log t ^ (2 / 3 : ℝ) := by
  intro t
  rw [sub_self, Real.zero_rpow (by norm_num), mul_zero, Real.rpow_zero, mul_one]

theorem sigmaHalf : ∀ t : ℝ, 76.2 * t ^ (4.45 * (1 - (1 / 2 : ℝ)) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) =
      76.2 * t ^ (4.45 * (1 / 2 : ℝ) ^ (3 / 2 : ℝ)) * Real.log t ^ (2 / 3 : ℝ) := by
  intro t
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]

theorem halfPow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt 2 / 4 := by
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hhalf : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    nlinarith [hsq]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
    ← Real.sqrt_eq_rpow, hhalf]
  ring

theorem zetaTwo : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

theorem single : ∀ (m : ℕ) (u : ℝ), 1 ≤ m →
      ∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) =
        (m : ℂ) ^ ((u : ℂ) * Complex.I) ∧
      ‖∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  intro m u hm
  have hsum : ∑ n ∈ Finset.Icc ⌈(m : ℝ)⌉₊ ⌊(m : ℝ)⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) =
      (m : ℂ) ^ ((u : ℂ) * Complex.I) := by
    rw [Nat.ceil_natCast, Nat.floor_natCast, Finset.Icc_self, Finset.sum_singleton]
  refine ⟨hsum, ?_⟩
  rw [hsum, Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem empty : ∀ a b u : ℝ, 0 ≤ b → b < a →
      ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * Complex.I) = 0 := by
  intro a b u hb hab
  have h1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb
  have h2 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hlt : ⌊b⌋₊ < ⌈a⌉₊ := by
    have : (⌊b⌋₊ : ℝ) < (⌈a⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

theorem signPin : (2 : ℂ) ^ (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) = Complex.I := by
  have hlog : Real.log 2 ≠ 0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact ne_of_gt this
  have hlogC : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hlog
  rw [Complex.cpow_def_of_ne_zero (by norm_num)]
  have hl : Complex.log (2 : ℂ) = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]
    norm_num
  rw [hl]
  have : (Real.log 2 : ℂ) * (((Real.pi / (2 * Real.log 2) : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    field_simp
  rw [this, Complex.exp_pi_div_two_mul_I]

theorem main : ArcsZSPlan.Pins :=
  ⟨lit762, lit445, fordIff, sigmaOne, sigmaHalf, halfPow, zetaTwo, single, empty, signPin⟩

end ArcsPins701
