import TypeIPlan

namespace Price890

open Finset

/-- Weighted Holder, with nonnegativity only on the finite summation set. -/
theorem weightedHolder {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, a i * b i ≤
      (∑ i ∈ s, a i ^ (3 : ℕ) * b i) ^ (1 / 3 : ℝ) *
        (∑ i ∈ s, b i) ^ (2 / 3 : ℝ) := by
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun i => a i * b i ^ (1 / 3 : ℝ))
    (g := fun i => b i ^ (2 / 3 : ℝ)) hpq
    (fun i hi => mul_nonneg (ha i hi) (Real.rpow_nonneg (hb i hi) _))
    (fun i hi => Real.rpow_nonneg (hb i hi) _)
  have hleft : ∀ i ∈ s,
      (a i * b i ^ (1 / 3 : ℝ)) * b i ^ (2 / 3 : ℝ) = a i * b i := by
    intro i hi
    rw [mul_assoc, ← Real.rpow_add_of_nonneg (hb i hi) (by norm_num) (by norm_num)]
    norm_num
  have hfirst : ∀ i ∈ s,
      (a i * b i ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = a i ^ (3 : ℕ) * b i := by
    intro i hi
    rw [Real.mul_rpow (ha i hi) (Real.rpow_nonneg (hb i hi) _),
      ← Real.rpow_mul (hb i hi)]
    norm_num [Real.rpow_natCast]
  have hsecond : ∀ i ∈ s, (b i ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = b i := by
    intro i hi
    rw [← Real.rpow_mul (hb i hi)]
    norm_num
  rw [sum_congr rfl hleft, sum_congr rfl hfirst, sum_congr rfl hsecond] at h
  norm_num at h ⊢
  exact h

theorem holderStep : TypeIPlan.HolderStep := by
  intro Q k b hb
  exact weightedHolder (Icc 1 Q) (fun y => (TypeI.tau k y : ℝ)) b
    (fun _ _ => Nat.cast_nonneg _) hb

end Price890
