import MuConv929
import MuMean929
import MuLimits929
open Finset Filter
namespace MuLog929
lemma muLogSum (hc : RoughPlan.MuCauchy) (hb : RoughPlan.PrimeBounds) : RoughPlan.MuLogSum := by
  intro hp
  obtain ⟨L, hL⟩ := (MuLimits929.limits hc hp).2
  obtain ⟨C, hC0, hC⟩ := hb
  have hz := MuMean929.identify _ L (-1) (C+1) hL (by
    intro K hK
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hpbound := (hC (K : ℝ) (by exact_mod_cast hK)).2.2.2
    simp only [Nat.floor_natCast] at hpbound
    have hlower : Real.log (K : ℝ) ≤ MuMean929.H K := by
      rw [MuMean929.H_eq]
      simpa using log_le_harmonic_floor (K : ℝ) (by positivity)
    have hupper : MuMean929.H K ≤ 1 + Real.log (K : ℝ) := by
      rw [MuMean929.H_eq]
      exact harmonic_le_one_add_log K
    have hh : |MuMean929.H K - Real.log (K : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hlower)]
      linarith
    simp only [MuMean929.mean]
    rw [MuConv929.log_convolution]
    have ht := abs_sub_le (MuMean929.H K) (Real.log (K : ℝ))
      (∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n / (n : ℝ))
    rw [abs_sub_comm (Real.log (K : ℝ))] at ht
    have he : -(∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n / (n : ℝ)) - -1 * MuMean929.H K =
        MuMean929.H K - (∑ n ∈ Icc 1 K, ArithmeticFunction.vonMangoldt n / (n : ℝ)) := by ring
    rw [he]
    linarith)
  rwa [hz] at hL
end MuLog929
