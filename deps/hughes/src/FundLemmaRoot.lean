import FundLemmaPlan

namespace FundLemmaPlanRoot

open FundLemma FundLemmaPlan

private theorem levelFacts {z D b : ℝ} (hz : 2 ≤ z) (hb : 1 ≤ b)
    (hD : z ^ b ≤ D) : 0 < D ∧ z ≤ D ∧ b ≤ sifting D z := by
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith)
  have hD0 : 0 < D := (Real.rpow_pos_of_pos hz0 b).trans_le hD
  refine ⟨hD0, ?_, ?_⟩
  · calc
      z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
      _ ≤ z ^ b := Real.rpow_le_rpow_of_exponent_le hz1 hb
      _ ≤ D := hD
  · apply (le_div_iff₀ hzlog).mpr
    have h := Real.log_le_log (Real.rpow_pos_of_pos hz0 b) hD
    rw [Real.log_rpow hz0] at h
    exact h

theorem lower_of (hseq : SequenceBounds) (hweight : LowerWeight) : FundLemma.Lower := by
  intro kappa K z D hk hK hz hD g hg hdim A a X ha hX
  have hb : 1 ≤ 9 * kappa + 1 := by linarith
  obtain ⟨hD0, hzD, hs⟩ := levelFacts hz hb hD
  have hw := hweight kappa K z D hk hK hz hD0 hs g hg hdim
  have hq := (hseq (9 * kappa + 1) z D hb hz hzD g A a X ha).1
  have hmul := mul_le_mul_of_nonneg_left hw hX
  unfold sifting at hmul
  nlinarith only [hmul, hq]

theorem upper_of (hseq : SequenceBounds) (hweight : UpperWeight) : FundLemma.Upper := by
  intro kappa K z D hk hK hz hD g hg hdim A a X ha hX
  have hb : 1 ≤ 9 * kappa + 2 := by linarith
  have hb' : 1 ≤ 9 * kappa + 1 := by linarith
  obtain ⟨hD0, hzD, hs⟩ := levelFacts hz hb hD
  have hw := hweight kappa K z D hk hK hz hD0 hs g hg hdim
  have hq := (hseq (9 * kappa + 1) z D hb' hz hzD g A a X ha).2
  have hmul := mul_le_mul_of_nonneg_left hw hX
  unfold sifting at hmul
  nlinarith only [hmul, hq]


end FundLemmaPlanRoot
