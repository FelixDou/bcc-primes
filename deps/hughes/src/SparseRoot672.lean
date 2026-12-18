import SparseHelpers672

namespace SparseCount672

theorem sparse_count (hMV : ArcsMVPlan.SparseMV) (hArith : ArcsMVPlan.SparseArith) :
    ArcsMV.SparseCount := by
  intro As B θ C c hAs hB hθ0 hθ1 hC hc
  obtain ⟨xA, hxA⟩ := hArith As B θ C c hAs hB hθ0 hθ1 hC hc
  refine ⟨max xA (Real.exp 2), ?_⟩
  intro x hx X P u Pset v S hX hXx hPl hPu hPset hv hS
  have hxA' : xA ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 2 ≤ x := (le_max_right _ _).trans hx
  have hL2 : 2 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hq2 : 2 ≤ 2 * P := hL2.trans
    ((Real.self_le_rpow_of_one_le (by linarith) hC).trans hPl)
  have hPpos : 0 < P := by linarith
  have hY : 0 ≤ X * Real.log x ^ B := by positivity
  have hη : 0 < Real.log x ^ (-As) := Real.rpow_pos_of_pos hLpos _
  obtain ⟨hsmall, hmain⟩ := hxA x hxA' X P hX hXx hPl hPu
  by_cases hcase : 4 * (X * Real.log x ^ B) < 2 * P
  · apply (interval_card (X * Real.log x ^ B) hY S ?_).trans (hsmall hcase)
    intro n hn
    obtain ⟨t, hnt, htn, ht, _⟩ := hS n hn
    exact ⟨t, hnt, htn, ht⟩
  · obtain ⟨j, N, hj, hjlo, hjhi, hN1, hN, hsupport⟩ :=
      cutoff (2 * P) (4 * (X * Real.log x ^ B)) (by linarith)
        (le_of_not_gt hcase) Pset (fun p hp => (hPset p hp).2.2.le)
    have hcard : (Pset.card : ℝ) ≤ 2 * P :=
      positive_finset_card (2 * P) (by linarith) Pset
        (fun p hp => ⟨(hPset p hp).1.one_le, (hPset p hp).2.2.le⟩)
    have hbound := hMV P u (X * Real.log x ^ B) (Real.log x ^ (-As))
      Pset v j N S hPpos hY hη (fun p hp => (hPset p hp).1)
      (fun p _ => hv p) hN1 hsupport hS
    have hscalar := hmain j N hj hjlo hjhi hN1 hN
    let K : ℝ := (2 * (X * Real.log x ^ B) + 1 +
      4 * (N : ℝ) * (1 + Real.log (N : ℝ))) * (1 + 2 * Real.log (N : ℝ))
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hcoef : (j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j) ≤
        (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg Pset.card) hcard j) (Nat.cast_nonneg _)
    have hcoef0 : 0 ≤ (j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j) := by positivity
    have hbridge : 2 * K * ((j.factorial : ℝ) * (Pset.card : ℝ) ^ j / P ^ (2 * j)) ≤
        3 * K * ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) := by
      calc
        _ ≤ 2 * K * ((j.factorial : ℝ) * (2 * P) ^ j / P ^ (2 * j)) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg hK hcoef0]
    have htotal := hbound.trans (hbridge.trans hscalar)
    exact (mul_le_mul_iff_left₀ (pow_pos hη (2 * j))).mp htotal

end SparseCount672
