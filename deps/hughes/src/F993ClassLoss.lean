import TypeIPieces972
noncomputable section
open Finset CofTypeI959 CofTypeICoarse959
namespace F993ClassLoss

/-- A cheaper uniform class-loss bound that avoids fixed-prime counting altogether. -/
theorem class_loss (hs : CofTypeI959.SummatoryTau) (fa : ℕ) (Y : ℝ) (hY : 1 ≤ Y) :
    (∑ y ∈ Icc 1 ⌊Y⌋₊, (TypeI.tau 4 y : ℝ) * (fa * y).totient) ≤
      (fa : ℝ) * Y ^ 2 * (1 + Real.log Y) ^ 3 := by
  have hY0 : 0 < Y := by linarith
  have hM1 : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY0.le).mpr (by simpa using hY)
  have hM : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hlog : Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast hM1) hM
  have hlog0 : 0 ≤ Real.log (⌊Y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hset : Icc 1 ⌊Y⌋₊ = Ioc 0 ⌊Y⌋₊ := by ext n; simp; omega
  have hmoment : (∑ y ∈ Icc 1 ⌊Y⌋₊, (TypeI.tau 4 y : ℝ)) ≤
      Y * (1 + Real.log Y) ^ 3 := by
    rw [hset]
    exact (hs 3 ⌊Y⌋₊).trans (mul_le_mul hM
      (pow_le_pow_left₀ (by linarith) (by linarith) 3) (by positivity) hY0.le)
  calc
    _ ≤ ∑ y ∈ Icc 1 ⌊Y⌋₊, (TypeI.tau 4 y : ℝ) * ((fa : ℝ) * Y) := by
      apply sum_le_sum
      intro y hy
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hφ : ((fa * y).totient : ℝ) ≤ (fa : ℝ) * y := by exact_mod_cast Nat.totient_le (fa * y)
      have hyM : (y : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast (mem_Icc.mp hy).2
      have hyY : (y : ℝ) ≤ Y := hyM.trans hM
      exact hφ.trans (mul_le_mul_of_nonneg_left hyY (Nat.cast_nonneg _))
    _ = ((fa : ℝ) * Y) * ∑ y ∈ Icc 1 ⌊Y⌋₊, (TypeI.tau 4 y : ℝ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ ((fa : ℝ) * Y) * (Y * (1 + Real.log Y) ^ 3) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = _ := by ring

theorem class_loss_log_power (hs : CofTypeI959.SummatoryTau) (fa : ℕ)
    (A L : ℝ) (hA : 0 < A) (hL : 1 ≤ L) :
    (∑ y ∈ Icc 1 ⌊L ^ (2 * A + 10)⌋₊, (TypeI.tau 4 y : ℝ) * (fa * y).totient) ≤
      (fa : ℝ) * (2 * A + 11) ^ 3 * L ^ (4 * A + 23) := by
  have hL0 : 0 < L := by linarith
  have hY : 1 ≤ L ^ (2 * A + 10) := Real.one_le_rpow hL (by linarith)
  have hlog : 1 + Real.log (L ^ (2 * A + 10)) ≤ (2 * A + 11) * L := by
    rw [Real.log_rpow hL0]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hL0)
      (by linarith : 0 ≤ 2 * A + 10)
    nlinarith
  have hp : (1 + Real.log (L ^ (2 * A + 10))) ^ 3 ≤ ((2 * A + 11) * L) ^ 3 :=
    pow_le_pow_left₀ (by have := Real.log_nonneg hY; linarith) hlog 3
  have heq : (L ^ (2 * A + 10)) ^ 2 * L ^ 3 = L ^ (4 * A + 23) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_natCast, ← Real.rpow_add hL0]
    congr 1
    ring
  calc
    _ ≤ (fa : ℝ) * (L ^ (2 * A + 10)) ^ 2 * (1 + Real.log (L ^ (2 * A + 10))) ^ 3 :=
      class_loss hs fa _ hY
    _ ≤ (fa : ℝ) * (L ^ (2 * A + 10)) ^ 2 * ((2 * A + 11) * L) ^ 3 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (fa : ℝ) * (2 * A + 11) ^ 3 * ((L ^ (2 * A + 10)) ^ 2 * L ^ 3) := by ring
    _ = _ := by rw [heq]

theorem main (hs : CofTypeI959.SummatoryTau) : ClassLoss := by
  intro fa A L hA hL
  exact class_loss_log_power hs fa A L hA hL

end F993ClassLoss
