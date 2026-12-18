import Pins1093B

/-! Conjuncts ME69..WM110 of `Cof2PlanPins2.PlanDefsPins` (n99). -/

namespace Pins1093

open Cof2Plan Finset
open Classical

theorem le_root100 (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (h1 : (k : ℝ) ^ 100 ≤ x)
    (h2 : x < ((k : ℝ) + 1) ^ 100) (d : ℕ) : (d : ℝ) ≤ x ^ (1 / 100 : ℝ) ↔ d ≤ k := by
  rw [le_r100 (Nat.cast_nonneg d) hx]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hk : (k : ℝ) + 1 ≤ d := by exact_mod_cast hc
    have := pow_le_pow_left₀ (by positivity) hk 100
    linarith
  · intro h
    have hk : (d : ℝ) ≤ k := by exact_mod_cast h
    have := pow_le_pow_left₀ (Nat.cast_nonneg d) hk 100
    linarith

theorem fl_eq (a : ℝ) (n : ℕ) (h1 : (n : ℝ) ≤ a) (h2 : a < n + 1) : ⌊a⌋₊ = n :=
  (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) h1)).2 ⟨h1, h2⟩

theorem cZ3 : Rough.cZ 3 = 3 := by
  have hf : ⌊(3 : ℝ)⌋₊ = 3 := by simp
  have hs : (Icc 1 3).filter Nat.Prime = {2, 3} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num
theorem cZ5 : Rough.cZ 5 = 15 / 4 := by
  have hf : ⌊(5 : ℝ)⌋₊ = 5 := by simp
  have hs : (Icc 1 5).filter Nat.Prime = {2, 3, 5} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num
theorem cZ52 : Rough.cZ (5 / 2) = 2 := by
  have hf : ⌊(5 / 2 : ℝ)⌋₊ = 2 := fl_eq _ _ (by norm_num) (by norm_num)
  have hs : (Icc 1 2).filter Nat.Prime = {2} := by decide
  unfold Rough.cZ; rw [hf, hs]; norm_num
theorem cZ0 : Rough.cZ 0 = 1 := by simp [Rough.cZ]

theorem np_coprime2 (w : ℝ) : ¬ Pfr 1 1 w 2 := by
  intro h; have := h.2.1; revert this; decide
theorem np_big {w : ℝ} {p : ℕ} (hp : p.Prime) (hw : w < p) (fa : ℕ) (ν : ℤ) : ¬ Pfr fa ν w p := by
  intro h
  have := h.2.2 p (by rw [Nat.Prime.primeFactors hp]; simp)
  linarith

theorem ME69 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 3 = (-1 : ℝ) := by
  have hP : Pfr 1 1 (5 : ℝ) 3 := Pfr_p (by norm_num) (by decide) (by norm_num)
  simp only [muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [hP, mu3]
theorem ME70 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 5 = (0 : ℝ) := by
  simp only [muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp
theorem ME71 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (2 : ℝ) 3 = (0 : ℝ) := by
  have hP : ¬ Pfr 1 1 (2 : ℝ) 3 := np_big (by norm_num) (by norm_num) 1 1
  simp only [muE]
  simp [hP]
theorem ME72 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 2 = (0 : ℝ) := by
  have hP : ¬ Pfr 1 1 (5 : ℝ) 2 := np_coprime2 _
  simp only [muE]
  simp [hP]
theorem ME73 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 9 = (0 : ℝ) := by
  simp only [muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp
theorem ME74 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 1 = (1 : ℝ) := by
  simp only [muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [Pfr_one, mu1]
theorem ME75 : muE ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 0 = (0 : ℝ) := by
  have hP : ¬ Pfr 1 1 (5 : ℝ) 0 := Pfr_zero _ _ _
  simp only [muE]
  simp [hP]
theorem ME76 : muE (((5 : ℝ) / 2) ^ (100 : ℕ)) 1 1 (5 : ℝ) 3 = (0 : ℝ) := by
  simp only [muE, le_root100 (((5 : ℝ) / 2) ^ (100 : ℕ)) 2 (by positivity) (by norm_num) (by norm_num)]
  simp
theorem ME77 : muE (1 : ℝ) 1 1 (5 : ℝ) 1 = (1 : ℝ) := by
  simp only [muE, le_root100 (1 : ℝ) 1 (by positivity) (by norm_num) (by norm_num)]
  simp [Pfr_one, mu1]
theorem ME78 : muE (1 : ℝ) 1 1 (5 : ℝ) 3 = (0 : ℝ) := by
  simp only [muE, le_root100 (1 : ℝ) 1 (by positivity) (by norm_num) (by norm_num)]
  simp

theorem W1A79 : W1a (243 : ℝ) 1 1 1 0 = 0 := by simp [W1a]
theorem W1A80 : W1a (243 : ℝ) 1 1 1 1 = 1 := by
  rw [W1a, Zc_one]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, Pfr_one]
theorem W1A81 : W1a (243 : ℝ) 1 1 1 2 = 0 := by
  rw [W1a, Zc_one, d2]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, Pfr_one]
theorem W1A82 : W1a (243 : ℝ) 1 1 1 3 = -1 := by
  rw [W1a, Zc_one, d3]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one]
theorem W1A83 : W1a (243 : ℝ) 1 1 1 9 = 0 := by
  rw [W1a, Zc_one, d9]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one]
theorem W1A84 : W1a (81 : ℝ) 1 1 1 3 = 0 := by
  rw [W1a, Zc_one, d3]
  simp only [muE, le_root5 81 2 (by norm_num) (by norm_num) (by norm_num),
    le_root100 81 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one]

theorem W185 : W1 (243 : ℝ) 1 1 1 0 = 0 := by simp [W1]
theorem W186 : W1 (243 : ℝ) 1 1 1 1 = 0 := by simp [W1]
theorem W187 : W1 (243 : ℝ) 1 1 1 2 = 0 := by
  rw [W1, Zc_one, d2]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, Pfr_one]
theorem W188 : W1 (243 : ℝ) 1 1 1 3 = (Real.log 3) := by
  rw [W1, Zc_one, d3]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one]
theorem W189 : W1 (243 : ℝ) 1 1 1 9 = 0 := by
  rw [W1, Zc_one, d9]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one]
theorem W190 : W1 (243 : ℝ) 1 1 1 5 = 0 := by
  rw [W1, Zc_one, d5]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu5, Pfr_one]
theorem W191 : W1 (81 : ℝ) 1 1 1 3 = 0 := by
  rw [W1, Zc_one, d3]
  simp only [muE, le_root5 81 2 (by norm_num) (by norm_num) (by norm_num),
    le_root100 81 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one]

theorem W292 : W2 (243 : ℝ) 1 1 1 0 = 0 := by simp [W2]
theorem W293 : W2 (243 : ℝ) 1 1 1 1 = 0 := by simp [W2]
theorem W294 : W2 (243 : ℝ) 1 1 1 2 = 0 := by
  rw [W2, Zc_one, d2]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, Pfr_one, d2, vm2]
theorem W295 : W2 (243 : ℝ) 1 1 1 3 = (Real.log 3) := by
  rw [W2, Zc_one, d3]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one, d3, vm3]
theorem W296 : W2 (243 : ℝ) 1 1 1 6 = 0 := by
  rw [W2, Zc_one, d6]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, mu3, Pfr_one, d2, d3, d6, vm2, vm3]
theorem W297 : W2 (243 : ℝ) 1 1 1 9 = -(Real.log 3) := by
  rw [W2, Zc_one, d9]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one, d3, d9, vm3]
theorem W298 : W2 (243 : ℝ) 1 1 1 15 = 0 := by
  rw [W2, Zc_one, d15]
  simp only [muE, le_root5 243 3 (by norm_num) (by norm_num) (by norm_num),
    le_root100 243 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one, d3, d5, d15, vm3]
theorem W299 : W2 (81 : ℝ) 1 1 1 3 = 0 := by
  rw [W2, Zc_one, d3]
  simp only [muE, le_root5 81 2 (by norm_num) (by norm_num) (by norm_num),
    le_root100 81 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one, d3]
theorem W2100 : W2 (1025 : ℝ) 1 1 1 15 = 0 := by
  rw [W2, Zc_one, d15]
  simp only [muE, le_root5 1025 4 (by norm_num) (by norm_num) (by norm_num),
    le_root100 1025 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, Pfr_one, d3, d5, d15, vm3]

theorem RZbig3 : ArcsMS.RZ ((3 : ℝ) ^ (100 : ℕ)) 3 = 0 :=
  RZ_kill (by norm_num) (by norm_num : Nat.Prime 3) dvd_rfl (by norm_num)
theorem RZbig5 : ArcsMS.RZ ((3 : ℝ) ^ (100 : ℕ)) 5 = 0 :=
  RZ_kill (by norm_num) (by norm_num : Nat.Prime 5) dvd_rfl (by norm_num)
theorem Pfr_big3 : Pfr 1 1 ((3 : ℝ) ^ (100 : ℕ)) 3 := Pfr_p (by norm_num) (by decide) (by norm_num)

theorem W1AE101 : W1a ((3 : ℝ) ^ (100 : ℕ)) 0 1 1 3 = (-1 : ℝ) := by
  rw [W1a, Zc_zero (by positivity), d3]
  simp only [muE, le_root5 ((3 : ℝ) ^ (100 : ℕ)) (3 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  generalize hZ : ((3 : ℝ) ^ (100 : ℕ)) = Z
  have hR3 : ArcsMS.RZ Z 3 = 0 := hZ ▸ RZbig3
  have hP3 : Pfr 1 1 Z 3 := hZ ▸ Pfr_big3
  norm_num [Finset.sum_insert, RZ_one_n, hR3, mu1, mu3, Pfr_one, hP3]
theorem W1AE102 : W1a ((3 : ℝ) ^ (100 : ℕ)) 0 1 1 5 = (0 : ℝ) := by
  rw [W1a, Zc_zero (by positivity), d5]
  simp only [muE, le_root5 ((3 : ℝ) ^ (100 : ℕ)) (3 ^ 20) (by positivity) (by norm_num) (by norm_num),
    le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  generalize hZ : ((3 : ℝ) ^ (100 : ℕ)) = Z
  have hR5 : ArcsMS.RZ Z 5 = 0 := hZ ▸ RZbig5
  norm_num [Finset.sum_insert, RZ_one_n, hR5, mu1, mu5, Pfr_one]

theorem WM103 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (3 : ℝ) 3 = (-3 : ℝ) := by
  have hP : Pfr 1 1 (3 : ℝ) 3 := Pfr_p (by norm_num) (by decide) (by norm_num)
  simp only [Wmod, cZ3, muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [hP, mu3]
theorem WM104 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 3 = (-15/4 : ℝ) := by
  have hP : Pfr 1 1 (5 : ℝ) 3 := Pfr_p (by norm_num) (by decide) (by norm_num)
  simp only [Wmod, cZ5, muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [hP, mu3]; norm_num
theorem WM105 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 5 = (0 : ℝ) := by
  simp only [Wmod, muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp
theorem WM106 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5/2 : ℝ) 3 = (0 : ℝ) := by
  have hP : ¬ Pfr 1 1 (5/2 : ℝ) 3 := np_big (by norm_num) (by norm_num) 1 1
  simp only [Wmod, muE]
  simp [hP]
theorem WM107 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5/2 : ℝ) 1 = (2 : ℝ) := by
  simp only [Wmod, cZ52, muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [Pfr_one, mu1]
theorem WM108 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (0 : ℝ) 1 = (1 : ℝ) := by
  simp only [Wmod, cZ0, muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [Pfr_one, mu1]
theorem WM109 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 0 = (0 : ℝ) := by
  have hP : ¬ Pfr 1 1 (5 : ℝ) 0 := Pfr_zero _ _ _
  simp only [Wmod, muE]
  simp [hP]
theorem WM110 : Wmod ((3 : ℝ) ^ (100 : ℕ)) 1 1 (5 : ℝ) 1 = (15/4 : ℝ) := by
  simp only [Wmod, cZ5, muE, le_root100 ((3 : ℝ) ^ (100 : ℕ)) 3 (by positivity) (by norm_num) (by norm_num)]
  simp [Pfr_one, mu1]

end Pins1093
