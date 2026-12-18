import Pnt927
import Vp927

namespace MuCauchy927
open Finset

lemma w0_sum (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, w false n * mu n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) := by
  apply sum_congr rfl
  intro n hn
  dsimp [w, mu]
  ring

lemma w1_sum (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, w true n * mu n) =
      ∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) := by
  apply sum_congr rfl
  intro n hn
  dsimp [w, mu]
  ring

theorem muCauchy : RoughPlan.MuCauchy := by
  constructor
  · intro hV
    obtain ⟨d, C, hd, h⟩ := vp_weights hV
    refine ⟨d, C, hd, ?_⟩
    intro t T ht htT
    constructor
    · simpa only [w0_sum, VF] using h t T ht htT false
    · simpa only [w1_sum, VF] using h t T ht htT true
  · intro hP A hA
    obtain ⟨C, h⟩ := pnt_weights hP A hA
    refine ⟨C, ?_⟩
    intro t T ht htT
    constructor
    · simpa only [w0_sum, PF] using h t T ht htT false
    · simpa only [w1_sum, PF] using h t T ht htT true

end MuCauchy927
