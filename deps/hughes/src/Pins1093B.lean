import Pins1093A

/-! Conjuncts T137..T368 of `Cof2PlanPins2.PlanDefsPins` (n99). -/

namespace Pins1093

open Cof2Plan Finset

theorem le_root5 (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (h1 : (k : ℝ) ^ 5 ≤ x) (h2 : x < ((k : ℝ) + 1) ^ 5)
    (d : ℕ) : (d : ℝ) ≤ x ^ (1 / 5 : ℝ) ↔ d ≤ k := by
  rw [le_r5 (Nat.cast_nonneg d) hx]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hk : (k : ℝ) + 1 ≤ d := by exact_mod_cast hc
    have := pow_le_pow_left₀ (by positivity) hk 5
    linarith
  · intro h
    have hk : (d : ℝ) ≤ k := by exact_mod_cast h
    have := pow_le_pow_left₀ (Nat.cast_nonneg d) hk 5
    linarith

theorem root5_lt (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (h1 : (k : ℝ) ^ 5 ≤ x) (h2 : x < ((k : ℝ) + 1) ^ 5)
    (d : ℕ) : x ^ (1 / 5 : ℝ) < (d : ℝ) ↔ k < d := by
  rw [← not_le, le_root5 x k hx h1 h2 d, not_le]

theorem T137 : t1 (243 : ℝ) 1 0 = 0 := by simp [t1]
theorem T138 : t1 (243 : ℝ) 1 1 = 0 := by simp [t1]
theorem T139 : t1 (243 : ℝ) 1 3 = (Real.log 3) := by
  rw [t1, Zc_one, d3]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3]
theorem T140 : t1 (243 : ℝ) 1 4 = 0 := by
  rw [t1, Zc_one, d4]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2]
theorem T141 : t1 (243 : ℝ) 1 6 = 0 := by
  rw [t1, Zc_one, d6]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, mu3]
theorem T142 : t1 (243 : ℝ) 1 9 = (Real.log 3) := by
  rw [t1, Zc_one, d9]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, log9]
  ring
theorem T143 : t1 (243 : ℝ) 1 15 = (Real.log 3) := by
  rw [t1, Zc_one, d15]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, log15]
theorem T144 : t1 (243 : ℝ) 1 25 = 2*(Real.log 5) := by
  rw [t1, Zc_one, d25]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, log25]
theorem T145 : t1 (243 : ℝ) 1 27 = (Real.log 3) := by
  rw [t1, Zc_one, d27]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, log27, log9]
  ring
theorem T146 : t1 (1 : ℝ) 1 9 = 2*(Real.log 3) := by
  rw [t1, Zc_one, d9]
  simp only [le_root5 1 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, log9]
theorem T147 : t1 (81 : ℝ) 1 9 = 2*(Real.log 3) := by
  rw [t1, Zc_one, d9]
  simp only [le_root5 81 2 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, log9]

theorem T248 : t2 (243 : ℝ) 1 0 = 0 := by simp [t2]
theorem T249 : t2 (243 : ℝ) 1 1 = 0 := by simp [t2]
theorem T250 : t2 (243 : ℝ) 1 2 = 0 := by
  rw [t2, Zc_one, d2]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, d2, vm2]
theorem T251 : t2 (243 : ℝ) 1 3 = (Real.log 3) := by
  rw [t2, Zc_one, d3]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, d3, vm3]
theorem T252 : t2 (243 : ℝ) 1 6 = 0 := by
  rw [t2, Zc_one, d6]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu2, mu3, d2, d3, d6, vm2, vm3, vm6]
theorem T253 : t2 (243 : ℝ) 1 9 = 0 := by
  rw [t2, Zc_one, d9]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, d3, d9, vm3, vm9]
theorem T254 : t2 (243 : ℝ) 1 15 = (Real.log 3) := by
  rw [t2, Zc_one, d15]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, d3, d5, d15, vm3, vm5, vm15]
theorem T255 : t2 (243 : ℝ) 1 27 = 0 := by
  rw [t2, Zc_one, d27]
  simp only [le_root5 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, d3, d9, d27, vm3, vm9, vm27]
theorem T256 : t2 (1 : ℝ) 1 9 = 0 := by
  rw [t2, Zc_one, d9]
  simp only [le_root5 1 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, d3, d9]
theorem T257 : t2 (81 : ℝ) 1 3 = 0 := by
  rw [t2, Zc_one, d3]
  simp only [le_root5 81 2 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, d3]
theorem T258 : t2 (1025 : ℝ) 1 15 = (Real.log 3) := by
  rw [t2, Zc_one, d15]
  simp only [le_root5 1025 4 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, d3, d5, d15, vm3, vm5]
theorem T259 : t2 (16807 : ℝ) 1 105 = -(Real.log 3)-(Real.log 5)-(Real.log 7) := by
  rw [t2, Zc_one, d105]
  simp only [le_root5 16807 7 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu1, mu3, mu5, mu7, d3, d5, d7, d15, d21, d35, d105,
    vm3, vm5, vm7]
  ring

theorem T360 : t3 (243 : ℝ) 1 0 = 0 := by simp [t3]
theorem T361 : t3 (243 : ℝ) 1 1 = 0 := by
  rw [t3, Zc_one]
  simp only [cU, root5_lt 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num
theorem T362 : t3 (243 : ℝ) 1 9 = 0 := by
  rw [t3, Zc_one, d9]
  simp only [cU, root5_lt 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, mu9]
theorem T363 : t3 (243 : ℝ) 1 15 = 0 := by
  rw [t3, Zc_one, d15]
  simp only [cU, root5_lt 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, d3, vm1, vm3]
theorem T364 : t3 (243 : ℝ) 1 25 = -(Real.log 5) := by
  rw [t3, Zc_one, d25]
  simp only [cU, root5_lt 243 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu5, mu25, d5, vm5]
theorem T365 : t3 (1 : ℝ) 1 9 = -(Real.log 3) := by
  rw [t3, Zc_one, d9]
  simp only [cU, root5_lt 1 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu3, mu9, d3, vm3]
theorem T366 : t3 (1 : ℝ) 1 6 = 0 := by
  rw [t3, Zc_one, d6]
  simp only [cU, root5_lt 1 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu2, mu3, mu6, d2, d3, vm2, vm3]
theorem T367 : t3 (1 : ℝ) 1 15 = -(Real.log 3)-(Real.log 5) := by
  rw [t3, Zc_one, d15]
  simp only [cU, root5_lt 1 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu3, mu5, mu15, d3, d5, vm3, vm5]
  ring
theorem T368 : t3 (81 : ℝ) 1 15 = -(Real.log 3)-(Real.log 5) := by
  rw [t3, Zc_one, d15]
  simp only [cU, root5_lt 81 2 (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Finset.sum_insert, RZe, mu3, mu5, mu15, d3, d5, vm3, vm5]
  ring

end Pins1093
