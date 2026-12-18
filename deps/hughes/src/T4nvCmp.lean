import DirtyT4

/-! The paper's comparison coefficient at `L = A0 = 1`, `Y = 128`:
`M1 1 1 128 ⊆ [0,1/64] ∪ [63/64,1]`, so its Lebesgue measure is at most `1/32`, and
`‖cmpM1 1 1 128 n‖ ≤ 1/32` for every integer `n`. Imports the frozen `DirtyT4` chain by name;
no frozen definition is restated. -/

namespace Dirty
namespace T4nv

open MeasureTheory

theorem M1_sub : M1 1 1 128 ⊆ Set.Icc (0:ℝ) (1/64) ∪ Set.Icc (63/64) 1 := by
  rintro θ ⟨h0, h1, kk, h, hkk1, hkkL, -, hd⟩
  rw [Real.one_rpow] at hkkL hd
  have hkk : kk = 1 := by
    have : kk ≤ 1 := by exact_mod_cast hkkL
    omega
  subst hkk
  simp only [Nat.cast_one, div_one] at hd
  unfold dZ at hd
  generalize hm : round (θ - (h:ℝ)) = m at hd
  have habs : |θ - ((h + m : ℤ) : ℝ)| ≤ 1/64 := by
    have e : θ - ((h + m : ℤ) : ℝ) = θ - h - m := by push_cast; ring
    rw [e]
    calc |θ - h - m| ≤ 2 * 1 / 128 := hd
      _ = 1/64 := by norm_num
  generalize hn : h + m = n at habs
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hn0 : 0 ≤ n := by
    by_contra hc
    have : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  have hn1 : n ≤ 1 := by
    by_contra hc
    have : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    linarith
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · left
    push_cast at hhi
    exact ⟨h0, by linarith⟩
  · right
    push_cast at hlo
    exact ⟨by linarith, h1.le⟩

theorem vol_M1 : volume (M1 1 1 128) ≤ ENNReal.ofReal (1/32) := by
  calc volume (M1 1 1 128)
      ≤ volume (Set.Icc (0:ℝ) (1/64) ∪ Set.Icc (63/64) 1) := measure_mono M1_sub
    _ ≤ volume (Set.Icc (0:ℝ) (1/64)) + volume (Set.Icc (63/64:ℝ) 1) := measure_union_le _ _
    _ = ENNReal.ofReal (1/64) + ENNReal.ofReal (1/64) := by
        rw [Real.volume_Icc, Real.volume_Icc]; norm_num
    _ = ENNReal.ofReal (1/32) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

theorem volReal_M1 : volume.real (M1 1 1 128) ≤ 1/32 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) vol_M1

/-- `‖∫_{M1} e(θ n) dθ‖ ≤ vol(M1) ≤ 1/32` for every integer `n`. -/
theorem cmp_norm (n : ℤ) : ‖cmpM1 1 1 128 n‖ ≤ 1/32 := by
  have hfin : volume (M1 1 1 128) < ⊤ := lt_of_le_of_lt vol_M1 ENNReal.ofReal_lt_top
  unfold cmpM1
  calc ‖∫ θ in M1 1 1 128, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (n : ℂ))‖
      ≤ 1 * volume.real (M1 1 1 128) := by
        apply norm_setIntegral_le_of_norm_le_const hfin
        intro θ _
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
    _ ≤ 1/32 := by linarith [volReal_M1]

/-- In particular the comparison coefficient is never `1`. -/
theorem one_sub_cmp_ne (n : ℤ) : (1 : ℂ) - cmpM1 1 1 128 n ≠ 0 := by
  intro h
  have h1 : cmpM1 1 1 128 n = 1 := by linear_combination -h
  have := cmp_norm n
  rw [h1, norm_one] at this
  norm_num at this

end T4nv
end Dirty
