import PairHolder

/-!
# Proof of `EnginePairPlan.Hol` (node n27; the paper line 1023)

Three-term Hölder inequality in weight form, with the weights `1/2`, `(R-1)/(2R)`, `1/(2R)`.
Route: weighted AM-GM (`Real.geom_mean_le_arith_mean3_weighted`) applied to the normalized terms
`a_j/A`, `b_j/B`, `c_j/C` when all three sums are positive. Edge cases:
* `A = 0` or `C = 0`: every term has a factor `0^w` with `w > 0`, so the left side is `0`;
* `B = 0` and `R ≥ 2`: same, the middle weight is positive;
* `B = 0` and `R = 1`: the middle weight is `0`, every `x^0 = 1` (also at `x = 0`), and the
 statement is the same as with `b` replaced by `a`, which has positive sum.
Fresh namespace `PairHolPf`; nothing of the frozen files is restated.
-/

namespace PairHolPf

open Finset

/-- Weight-form Hölder for three families with positive sums and weights summing to one. -/
theorem hol3_pos (s : Finset ℤ) (a b c : ℤ → ℝ) (α β γ : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hw : α + β + γ = 1)
    (ha : ∀ j ∈ s, 0 ≤ a j) (hb : ∀ j ∈ s, 0 ≤ b j) (hc : ∀ j ∈ s, 0 ≤ c j)
    (hA : 0 < ∑ j ∈ s, a j) (hB : 0 < ∑ j ∈ s, b j) (hC : 0 < ∑ j ∈ s, c j) :
    ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ ≤
      (∑ j ∈ s, a j) ^ α * (∑ j ∈ s, b j) ^ β * (∑ j ∈ s, c j) ^ γ := by
  set A := ∑ j ∈ s, a j with hAdef
  set B := ∑ j ∈ s, b j with hBdef
  set C := ∑ j ∈ s, c j with hCdef
  have hAa : 0 < A ^ α := Real.rpow_pos_of_pos hA α
  have hBb : 0 < B ^ β := Real.rpow_pos_of_pos hB β
  have hCc : 0 < C ^ γ := Real.rpow_pos_of_pos hC γ
  have hP : 0 < A ^ α * B ^ β * C ^ γ := by positivity
  have key : ∀ j ∈ s, a j ^ α * b j ^ β * c j ^ γ ≤
      (A ^ α * B ^ β * C ^ γ) * (α * (a j / A) + β * (b j / B) + γ * (c j / C)) := by
    intro j hj
    have h1 := Real.geom_mean_le_arith_mean3_weighted hα hβ hγ (div_nonneg (ha j hj) hA.le)
      (div_nonneg (hb j hj) hB.le) (div_nonneg (hc j hj) hC.le) hw
    rw [Real.div_rpow (ha j hj) hA.le, Real.div_rpow (hb j hj) hB.le,
      Real.div_rpow (hc j hj) hC.le] at h1
    have e : a j ^ α * b j ^ β * c j ^ γ = (A ^ α * B ^ β * C ^ γ) *
        (a j ^ α / A ^ α * (b j ^ β / B ^ β) * (c j ^ γ / C ^ γ)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 hP.le
  have hsum : ∑ j ∈ s, (α * (a j / A) + β * (b j / B) + γ * (c j / C)) =
      α * (A / A) + β * (B / B) + γ * (C / C) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div]
  calc ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ
      ≤ ∑ j ∈ s, (A ^ α * B ^ β * C ^ γ) * (α * (a j / A) + β * (b j / B) + γ * (c j / C)) :=
        Finset.sum_le_sum key
    _ = (A ^ α * B ^ β * C ^ γ) * (α * (A / A) + β * (B / B) + γ * (C / C)) := by
        rw [← Finset.mul_sum, hsum]
    _ = A ^ α * B ^ β * C ^ γ := by
        rw [div_self hA.ne', div_self hB.ne', div_self hC.ne', mul_one, mul_one, mul_one, hw,
          mul_one]

/-- If a nonnegative family has sum zero, it vanishes on `s`. -/
theorem zero_of_sum_zero (s : Finset ℤ) (a : ℤ → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j)
    (h : ∑ j ∈ s, a j = 0) : ∀ j ∈ s, a j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg ha).1 h

/-- `Hol`, for every natural `R ≥ 1` (including `R = 1`). -/
theorem hol : EnginePairPlan.Hol := by
  intro s a b c R hR ha hb hc
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set α : ℝ := 1 / 2 with hαdef
  set β : ℝ := ((R : ℝ) - 1) / (2 * (R : ℝ)) with hβdef
  set γ : ℝ := 1 / (2 * (R : ℝ)) with hγdef
  have hα : 0 < α := by norm_num [hαdef]
  have hβ : 0 ≤ β := div_nonneg (by linarith) (by positivity)
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hw : α + β + γ = 1 := by
    rw [hαdef, hβdef, hγdef]
    field_simp
    ring
  have hA0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha
  have hB0 : 0 ≤ ∑ j ∈ s, b j := Finset.sum_nonneg hb
  have hC0 : 0 ≤ ∑ j ∈ s, c j := Finset.sum_nonneg hc
  have hRHS : 0 ≤ (∑ j ∈ s, a j) ^ α * (∑ j ∈ s, b j) ^ β * (∑ j ∈ s, c j) ^ γ := by
    have h1 : 0 ≤ (∑ j ∈ s, a j) ^ α := Real.rpow_nonneg hA0 α
    have h2 : 0 ≤ (∑ j ∈ s, b j) ^ β := Real.rpow_nonneg hB0 β
    have h3 : 0 ≤ (∑ j ∈ s, c j) ^ γ := Real.rpow_nonneg hC0 γ
    positivity
  by_cases hA : ∑ j ∈ s, a j = 0
  · have hz := zero_of_sum_zero s a ha hA
    have hL : ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz j hj, Real.zero_rpow hα.ne']
      ring
    rw [hL]
    exact hRHS
  by_cases hC : ∑ j ∈ s, c j = 0
  · have hz := zero_of_sum_zero s c hc hC
    have hL : ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz j hj, Real.zero_rpow hγ.ne']
      ring
    rw [hL]
    exact hRHS
  have hApos : 0 < ∑ j ∈ s, a j := lt_of_le_of_ne hA0 (Ne.symm hA)
  have hCpos : 0 < ∑ j ∈ s, c j := lt_of_le_of_ne hC0 (Ne.symm hC)
  by_cases hB : ∑ j ∈ s, b j = 0
  · have hz := zero_of_sum_zero s b hb hB
    rcases eq_or_lt_of_le hβ with hβ0 | hβpos
    · -- `R = 1`: the middle weight is `0`; replace `b` by `a`.
      have e1 : ∀ x : ℝ, x ^ β = 1 := fun x => by rw [← hβ0, Real.rpow_zero]
      have h := hol3_pos s a a c α β γ hα.le hβ hγ.le hw ha ha hc hApos hApos hCpos
      simp only [e1] at h ⊢
      exact h
    · have hL : ∑ j ∈ s, a j ^ α * b j ^ β * c j ^ γ = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hz j hj, Real.zero_rpow hβpos.ne']
        ring
      rw [hL]
      exact hRHS
  · exact hol3_pos s a b c α β γ hα.le hβ hγ.le hw ha hb hc hApos
      (lt_of_le_of_ne hB0 (Ne.symm hB)) hCpos

end PairHolPf
