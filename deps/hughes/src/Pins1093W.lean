import Pins1093C

/-! Kernel proof of the seven values of `Cof2PlanWeightPins1081.PlanWeightPins` (n132): W1a, W1, W2 at
`x = b^100` (`b = 2, 3, 5`), where `3 < Zc x (19/20) < 4`. Fresh lemma names in namespace `Pins1093`. -/

namespace Pins1093

open Cof2Plan Finset
open Classical

/-- `R_Z` for `3 < Z < 4`: the indicator of `gcd(n, 6) = 1`, `n ≠ 0`. -/
theorem RZ_34 {Z : ℝ} (h3 : 3 < Z) (h4 : Z < 4) (n : ℕ) (hn : n ≠ 0) :
    ArcsMS.RZ Z n = if 2 ∣ n ∨ 3 ∣ n then 0 else 1 := by
  by_cases h : 2 ∣ n ∨ 3 ∣ n
  · rw [if_pos h]
    rcases h with h | h
    · exact RZ_kill hn Nat.prime_two h (by push_cast; linarith)
    · exact RZ_kill hn Nat.prime_three h (by push_cast; linarith)
  · rw [if_neg h]
    unfold ArcsMS.RZ
    rw [if_pos]
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
    by_contra hc
    push_neg at hc
    have hp4 : p < 4 := by
      have : (p : ℝ) < 4 := by linarith
      exact_mod_cast this
    have hp2 := hpp.two_le
    interval_cases p
    · exact h (Or.inl hpn)
    · exact h (Or.inr hpn)

theorem log3_lt : Real.log 3 < 6 / 5 := by
  have h1 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  linarith [Real.log_two_lt_d9]

/-- `3 < Zc (b^100) (19/20) < 4` for `2 ≤ b ≤ 5`. -/
theorem Zc_bounds (b : ℝ) (hb2 : 2 ≤ b) (hb5 : b ≤ 5) :
    3 < Rough.Zc (b ^ (100 : ℕ)) (19 / 20) ∧ Rough.Zc (b ^ (100 : ℕ)) (19 / 20) < 4 := by
  have hL : Real.log (b ^ (100 : ℕ)) = 100 * Real.log b := by rw [Real.log_pow]; norm_num
  have hlb2 : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) hb2
  have hlb5 : Real.log b ≤ Real.log 5 := Real.log_le_log (by linarith) hb5
  have hl5 : Real.log 5 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5); linarith
  have hl2 := Real.log_two_gt_d9
  have hLpos : 0 < 100 * Real.log b := by linarith
  have he : (1 : ℝ) - 19 / 20 = 20⁻¹ := by norm_num
  unfold Rough.Zc
  rw [hL, he]
  have hl3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  constructor
  · rw [← Real.log_lt_iff_lt_exp (by norm_num),
      Real.lt_rpow_inv_iff_of_pos hl3pos.le hLpos.le (by norm_num)]
    have h1 : Real.log 3 ^ (20 : ℝ) = Real.log 3 ^ (20 : ℕ) := by norm_cast
    rw [h1]
    have h2 : Real.log 3 ^ (20 : ℕ) < (6 / 5 : ℝ) ^ (20 : ℕ) :=
      pow_lt_pow_left₀ log3_lt hl3pos.le (by norm_num)
    have h3 : (6 / 5 : ℝ) ^ (20 : ℕ) < 66 := by norm_num
    linarith
  · rw [← Real.lt_log_iff_exp_lt (by norm_num),
      Real.rpow_inv_lt_iff_of_pos hLpos.le (Real.log_pos (by norm_num)).le (by norm_num)]
    have h1 : Real.log 4 ^ (20 : ℝ) = Real.log 4 ^ (20 : ℕ) := by norm_cast
    rw [h1, hl4]
    have h2 : (1386 / 1000 : ℝ) ^ (20 : ℕ) ≤ (2 * Real.log 2) ^ (20 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 20
    have h3 : (400 : ℝ) < (1386 / 1000 : ℝ) ^ (20 : ℕ) := by norm_num
    linarith

theorem S1 : W1a ((3 : ℝ) ^ (100 : ℕ)) 1 1 1 3 = (-1 : ℝ) := by
  have hP : ¬ Pfr 1 1 (Real.exp 1) 3 := np_big (by norm_num) (by push_cast; linarith [e_lt3]) 1 1
  rw [W1a, Zc_one, d3]
  simp only [muE, le_root5 ((3 : ℝ) ^ (100 : ℕ)) (3 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one, hP]

section
variable (b : ℕ)

theorem S2 : W2 ((3 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = -Real.log 5 := by
  obtain ⟨h3, h4⟩ := Zc_bounds 3 (by norm_num) (by norm_num)
  rw [W2, d15]
  simp only [muE, le_root5 ((3 : ℝ) ^ (100 : ℕ)) (3 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  generalize Rough.Zc ((3 : ℝ) ^ (100 : ℕ)) (19 / 20) = Z at h3 h4 ⊢
  have hP3 : Pfr 1 1 Z 3 := Pfr_p (by norm_num) (by decide) h3.le
  norm_num [Finset.sum_insert, RZ_34 h3 h4, mu1, mu3, mu5, mu15, d3, d5, d15, vm3, vm5, vm15, Pfr_one, hP3]

theorem S3 : W2 ((2 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = (0 : ℝ) := by
  obtain ⟨h3, h4⟩ := Zc_bounds 2 (by norm_num) (by norm_num)
  rw [W2, d15]
  simp only [muE, le_root5 ((2 : ℝ) ^ (100 : ℕ)) (2 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((2 : ℝ) ^ (100 : ℕ)) 2 (by positivity) (by norm_num) (by norm_num)]
  generalize Rough.Zc ((2 : ℝ) ^ (100 : ℕ)) (19 / 20) = Z at h3 h4 ⊢
  norm_num [Finset.sum_insert, RZ_34 h3 h4, mu1, mu3, mu5, mu15, d3, d5, d15, vm3, vm5, vm15, Pfr_one]

theorem S4 : W1 ((3 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = -Real.log 5 := by
  obtain ⟨h3, h4⟩ := Zc_bounds 3 (by norm_num) (by norm_num)
  rw [W1, d15]
  simp only [muE, le_root5 ((3 : ℝ) ^ (100 : ℕ)) (3 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  generalize Rough.Zc ((3 : ℝ) ^ (100 : ℕ)) (19 / 20) = Z at h3 h4 ⊢
  have hP3 : Pfr 1 1 Z 3 := Pfr_p (by norm_num) (by decide) h3.le
  norm_num [Finset.sum_insert, RZ_34 h3 h4, mu1, mu3, mu5, mu15, Pfr_one, hP3]

theorem S5 : W1 ((2 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 15 = (0 : ℝ) := by
  obtain ⟨h3, h4⟩ := Zc_bounds 2 (by norm_num) (by norm_num)
  rw [W1, d15]
  simp only [muE, le_root5 ((2 : ℝ) ^ (100 : ℕ)) (2 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((2 : ℝ) ^ (100 : ℕ)) 2 (by positivity) (by norm_num) (by norm_num)]
  generalize Rough.Zc ((2 : ℝ) ^ (100 : ℕ)) (19 / 20) = Z at h3 h4 ⊢
  norm_num [Finset.sum_insert, RZ_34 h3 h4, mu1, mu3, mu5, mu15, Pfr_one]

theorem S6 : W1 ((5 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 25 = (0 : ℝ) := by
  obtain ⟨h3, h4⟩ := Zc_bounds 5 (by norm_num) (by norm_num)
  rw [W1, d25]
  simp only [muE, le_root5 ((5 : ℝ) ^ (100 : ℕ)) (5 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((5 : ℝ) ^ (100 : ℕ)) 5 (by positivity) (by norm_num) (by norm_num)]
  generalize Rough.Zc ((5 : ℝ) ^ (100 : ℕ)) (19 / 20) = Z at h3 h4 ⊢
  have hP5 : ¬ Pfr 1 1 Z 5 := np_big (by norm_num) (by push_cast; linarith) 1 1
  norm_num [Finset.sum_insert, RZ_34 h3 h4, mu1, mu5, mu25, Pfr_one, hP5]

theorem S7 : W2 ((5 : ℝ) ^ (100 : ℕ)) (19 / 20 : ℝ) 1 1 25 = (0 : ℝ) := by
  obtain ⟨h3, h4⟩ := Zc_bounds 5 (by norm_num) (by norm_num)
  rw [W2, d25]
  simp only [muE, le_root5 ((5 : ℝ) ^ (100 : ℕ)) (5 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((5 : ℝ) ^ (100 : ℕ)) 5 (by positivity) (by norm_num) (by norm_num)]
  generalize Rough.Zc ((5 : ℝ) ^ (100 : ℕ)) (19 / 20) = Z at h3 h4 ⊢
  have hP5 : ¬ Pfr 1 1 Z 5 := np_big (by norm_num) (by push_cast; linarith) 1 1
  norm_num [Finset.sum_insert, RZ_34 h3 h4, mu1, mu5, mu25, d5, d25, vm5, vm25, Pfr_one, hP5]

end

end Pins1093
