import DirtyDefs

/-!
# C3NonVac (n31), part B: the comparison coefficient at frequency 0 on the planned data.

`Dirty.M1 1 1 8 ⊆ [0,1/4] ∪ [3/4,1]` (only the denominator `kk = 1` is allowed since `1^1 = 1`, and
`‖θ - h‖ ≤ 2/8` puts `θ ∈ [0,1)` within `1/4` of `0` or `1`), so its Lebesgue measure is at most `1/2`,
and `cmpM1 1 1 8 0 = |M1|` (the integrand is `exp 0 = 1`). Hence `1 - cmpM1 1 1 8 0 ≠ 0`.
No measurability is needed: only monotonicity and subadditivity of the outer measure.
-/

open MeasureTheory Set

namespace NV342

lemma M1_sub : Dirty.M1 1 1 8 ⊆ Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1 := by
  rintro θ ⟨h0, h1, kk, h, hk1, hkL, -, hd⟩
  have hkk : kk = 1 := by
    have hk : (kk : ℝ) ≤ 1 := by simpa using hkL
    have hk' : kk ≤ 1 := by exact_mod_cast hk
    omega
  subst hkk
  have hd' : Dirty.dZ (θ - (h : ℝ)) ≤ 1 / 4 := by
    have h2 : Dirty.dZ (θ - (h : ℝ)) ≤ 2 / 8 := by simpa using hd
    linarith
  unfold Dirty.dZ at hd'
  obtain ⟨hl, hr⟩ := abs_le.mp hd'
  set j : ℤ := h + round (θ - (h : ℝ)) with hj
  have hjr : (j : ℝ) = (h : ℝ) + (round (θ - (h : ℝ)) : ℝ) := by rw [hj]; push_cast; ring
  rcases (show j ≤ -1 ∨ j = 0 ∨ j = 1 ∨ 2 ≤ j by omega) with hc | hc | hc | hc
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast hc
    exfalso; linarith
  · have : (j : ℝ) = 0 := by exact_mod_cast hc
    left; exact ⟨h0, by linarith⟩
  · have : (j : ℝ) = 1 := by exact_mod_cast hc
    right; exact ⟨by linarith, h1.le⟩
  · have : (2 : ℝ) ≤ j := by exact_mod_cast hc
    exfalso; linarith

lemma vol_M1 : (volume (Dirty.M1 1 1 8)).toReal ≤ 1 / 2 := by
  have hle : volume (Dirty.M1 1 1 8) ≤ ENNReal.ofReal (1 / 2) := by
    calc volume (Dirty.M1 1 1 8) ≤ volume (Icc (0 : ℝ) (1 / 4) ∪ Icc (3 / 4) 1) := measure_mono M1_sub
      _ ≤ volume (Icc (0 : ℝ) (1 / 4)) + volume (Icc (3 / 4 : ℝ) 1) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
          rw [Real.volume_Icc, Real.volume_Icc]; norm_num
      _ = ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hle

lemma cmp0 : Dirty.cmpM1 1 1 8 0 = (((volume (Dirty.M1 1 1 8)).toReal : ℝ) : ℂ) := by
  unfold Dirty.cmpM1
  simp [Measure.real]

/-- The bracket factor of (eq:kernel) at frequency `0` on the planned data is nonzero. -/
theorem one_sub_cmp0_ne : (1 : ℂ) - Dirty.cmpM1 1 1 8 0 ≠ 0 := by
  rw [cmp0]
  intro h
  have hre := congrArg Complex.re h
  simp at hre
  linarith [vol_M1]

end NV342
