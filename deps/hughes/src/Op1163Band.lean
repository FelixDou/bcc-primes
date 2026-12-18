import ThmCofPlan

/-!
# `ThmCofPlan.BandNonempty` (node n56)

Bertrand's postulate at `n = ⌊e^w⌋₊ ≥ 2`: a prime `p` with `n < p ≤ 2n`, so
`e^w < n + 1 ≤ p ≤ 2n ≤ 2 e^w ≤ e^w · e^w = e^{2w} ≤ e^{cw}` (using `e^w ≥ 2`, `w > 0`, `c ≥ 2`).
-/

namespace Op1163Band

theorem bandNonempty : ThmCofPlan.BandNonempty := by
  intro c w hc hw
  have hw0 : 0 < w := lt_of_lt_of_le (Real.log_pos (by norm_num)) hw
  have hy2 : (2 : ℝ) ≤ Real.exp w := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp w := Real.exp_le_exp.mpr hw
  have hn1 : ⌊Real.exp w⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊Real.exp w⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊Real.exp w⌋₊ hn1
  refine ⟨p, ?_⟩
  rw [Finset.mem_filter, Finset.mem_range]
  have hpy : Real.exp w < p := by
    have h1 : ((⌊Real.exp w⌋₊ : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast hnp
    have h2 := Nat.lt_floor_add_one (Real.exp w)
    linarith
  have hpcw : (p : ℝ) ≤ Real.exp (c * w) := by
    have h1 : (p : ℝ) ≤ 2 * (⌊Real.exp w⌋₊ : ℝ) := by exact_mod_cast hp2n
    have h2 : (⌊Real.exp w⌋₊ : ℝ) ≤ Real.exp w := Nat.floor_le (by linarith)
    have h3 : 2 * Real.exp w ≤ Real.exp w * Real.exp w := by nlinarith
    have h4 : Real.exp w * Real.exp w ≤ Real.exp (c * w) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    linarith
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpcw), hp, hpy⟩

end Op1163Band
