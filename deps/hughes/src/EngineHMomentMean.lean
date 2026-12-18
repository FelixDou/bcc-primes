import EngineHPieces

namespace Engine

/-- Unnormalized weighted power mean for nonnegative weights of positive total mass. -/
theorem weighted_moment_bound {ι : Type} [Fintype ι]
    (w t : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (hN : 0 < ∑ i, w i) (R : ℕ) (hR : 1 ≤ R) :
    (∑ i, w i * t i) ≤
      (∑ i, w i) ^ (1 - 1 / (R : ℝ)) * (∑ i, w i * t i ^ R) ^ (1 / (R : ℝ)) := by
  let N : ℝ := ∑ i, w i
  have hpos : 0 < N := hN
  have hw' : ∑ i, w i / N = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
  have ha := Real.arith_mean_le_rpow_mean Finset.univ
    (fun i => w i / N) t (fun i _ => div_nonneg (hw i) hpos.le) hw'
    (fun i _ => ht i) (show (1 : ℝ) ≤ (R : ℝ) by exact_mod_cast hR)
  have hm : (∑ i, w i * t i) / N ≤
      ((∑ i, w i * t i ^ R) / N) ^ (1 / (R : ℝ)) := by
    simpa only [Real.rpow_natCast, div_mul_eq_mul_div, ← Finset.sum_div] using ha
  have hmR : 0 ≤ ∑ i, w i * t i ^ R :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (pow_nonneg (ht i) R))
  have hmul := (div_le_iff₀ hpos).mp hm
  rw [Real.div_rpow hmR hpos.le] at hmul
  calc
    (∑ i, w i * t i) ≤
        ((∑ i, w i * t i ^ R) ^ (1 / (R : ℝ)) / N ^ (1 / (R : ℝ))) * N := hmul
    _ = N ^ (1 - 1 / (R : ℝ)) * (∑ i, w i * t i ^ R) ^ (1 / (R : ℝ)) := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
      ring

end Engine
