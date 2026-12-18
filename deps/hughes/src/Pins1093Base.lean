import Cof2Plan

/-! Shared helper lemmas for the kernel proof of `Cof2PlanPins2.PlanDefsPins` (n99).
Fresh namespace `Pins1093`. Only lemmas about the frozen `Cof2Plan` definitions; no new definitions
that the statement depends on. -/

namespace Pins1093

open Cof2Plan Finset

theorem mu_prime {p : ℕ} (hp : p.Prime) : mu p = -1 := by
  simp [mu, ArithmeticFunction.moebius_apply_prime hp]

theorem mu_mul {a b : ℕ} (h : Nat.Coprime a b) : mu (a * b) = mu a * mu b := by
  simp [mu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]

theorem mu0 : mu 0 = 0 := by simp [mu]
theorem mu1 : mu 1 = 1 := by simp [mu]
theorem mu2 : mu 2 = -1 := mu_prime (by norm_num)
theorem mu3 : mu 3 = -1 := mu_prime (by norm_num)
theorem mu5 : mu 5 = -1 := mu_prime (by norm_num)
theorem mu7 : mu 7 = -1 := mu_prime (by norm_num)
theorem mu4 : mu 4 = 0 := by
  have : ArithmeticFunction.moebius (2 ^ 2) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]; norm_num
  simpa [mu] using this
theorem mu9 : mu 9 = 0 := by
  have : ArithmeticFunction.moebius (3 ^ 2) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]; norm_num
  simpa [mu] using this
theorem mu25 : mu 25 = 0 := by
  have : ArithmeticFunction.moebius (5 ^ 2) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]; norm_num
  simpa [mu] using this
theorem mu27 : mu 27 = 0 := by
  have : ArithmeticFunction.moebius (3 ^ 3) = 0 := by
    rw [ArithmeticFunction.moebius_apply_prime_pow (by norm_num) (by norm_num)]; norm_num
  simpa [mu] using this
theorem mu6 : mu 6 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, mu_mul (by norm_num), mu2, mu3]; norm_num
theorem mu15 : mu 15 = 1 := by
  rw [show (15 : ℕ) = 3 * 5 by rfl, mu_mul (by norm_num), mu3, mu5]; norm_num
theorem mu21 : mu 21 = 1 := by
  rw [show (21 : ℕ) = 3 * 7 by rfl, mu_mul (by norm_num), mu3, mu7]; norm_num
theorem mu35 : mu 35 = 1 := by
  rw [show (35 : ℕ) = 5 * 7 by rfl, mu_mul (by norm_num), mu5, mu7]; norm_num
theorem mu30 : mu 30 = -1 := by
  rw [show (30 : ℕ) = 2 * 15 by rfl, mu_mul (by norm_num), mu2, mu15]; norm_num
theorem mu105 : mu 105 = -1 := by
  rw [show (105 : ℕ) = 3 * 35 by rfl, mu_mul (by norm_num), mu3, mu35]; norm_num

/-- prime factors as a decidable filter. -/
theorem pf_filter (n : ℕ) (hn : n ≠ 0) :
    n.primeFactors = (range (n + 1)).filter (fun p => p.Prime ∧ p ∣ n) := by
  ext p
  simp only [Nat.mem_primeFactors, mem_filter, mem_range]
  constructor
  · rintro ⟨hp, hpn, _⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn), hp, hpn⟩
  · rintro ⟨_, hp, hpn⟩
    exact ⟨hp, hpn, hn⟩

theorem pf1 : (1 : ℕ).primeFactors = ∅ := by simp
theorem pf2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors (by norm_num)
theorem pf3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by norm_num)
theorem pf5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by norm_num)
theorem pf7 : (7 : ℕ).primeFactors = {7} := Nat.Prime.primeFactors (by norm_num)
theorem pf35 : (35 : ℕ).primeFactors = {5, 7} := by
  rw [pf_filter 35 (by norm_num)]; decide

/-- `R_Z` below `2` is `1`. -/
theorem RZ_small {Z : ℝ} (hZ : Z < 2) (n : ℕ) : ArcsMS.RZ Z n = 1 := by
  unfold ArcsMS.RZ
  rw [if_pos]
  intro p hp
  have := (Nat.mem_primeFactors.1 hp).1.two_le
  have : (2 : ℝ) ≤ p := by exact_mod_cast this
  linarith

theorem RZ_zero_n (Z : ℝ) : ArcsMS.RZ Z 0 = 1 := by simp [ArcsMS.RZ]
theorem RZ_one_n (Z : ℝ) : ArcsMS.RZ Z 1 = 1 := by simp [ArcsMS.RZ]

/-- A prime factor `p ≤ Z` kills `R_Z`. -/
theorem RZ_kill {Z : ℝ} {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) (hpZ : (p : ℝ) ≤ Z) :
    ArcsMS.RZ Z n = 0 := by
  unfold ArcsMS.RZ
  rw [if_neg]
  intro h
  have := h p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)
  linarith

/-- `R_Z` for `2 < Z < 3`: the indicator of odd `n`, `n ≠ 0`. -/
theorem RZ_odd {Z : ℝ} (h2 : 2 < Z) (h3 : Z < 3) (n : ℕ) (hn : n ≠ 0) :
    ArcsMS.RZ Z n = if 2 ∣ n then 0 else 1 := by
  by_cases h : 2 ∣ n
  · rw [if_pos h]; exact RZ_kill hn Nat.prime_two h (by push_cast; linarith)
  · rw [if_neg h]
    unfold ArcsMS.RZ
    rw [if_pos]
    intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.1 hp
    by_contra hc
    push_neg at hc
    have hp3 : p < 3 := by
      have : (p : ℝ) < 3 := by linarith
      exact_mod_cast this
    have hp2 := hpp.two_le
    have : p = 2 := by omega
    exact h (this ▸ hpn)

theorem e_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
theorem e_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]

theorem RZe (n : ℕ) (hn : n ≠ 0) : ArcsMS.RZ (Real.exp 1) n = if 2 ∣ n then 0 else 1 :=
  RZ_odd e_gt2 e_lt3 n hn

theorem Zc_one (x : ℝ) : Rough.Zc x 1 = Real.exp 1 := by simp [Rough.Zc]

theorem Zc_zero {x : ℝ} (hx : 0 < x) : Rough.Zc x 0 = x := by
  simp [Rough.Zc, Real.exp_log hx]

/-- root comparisons. -/
theorem le_r5 {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : a ≤ x ^ (1 / 5 : ℝ) ↔ a ^ 5 ≤ x := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos ha hx (by norm_num)]
  norm_cast

theorem r5_lt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : x ^ (1 / 5 : ℝ) < a ↔ x < a ^ 5 := by
  rw [one_div, Real.rpow_inv_lt_iff_of_pos hx ha (by norm_num)]
  norm_cast

theorem le_r100 {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : a ≤ x ^ (1 / 100 : ℝ) ↔ a ^ 100 ≤ x := by
  rw [one_div, Real.le_rpow_inv_iff_of_pos ha hx (by norm_num)]
  norm_cast

/-- von Mangoldt values. -/
theorem vm_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.vonMangoldt p = Real.log p :=
  ArithmeticFunction.vonMangoldt_apply_prime hp
theorem vm_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    ArithmeticFunction.vonMangoldt (p ^ k) = Real.log p := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
theorem vm_zero_of {n : ℕ} (h : ¬ IsPrimePow n) : ArithmeticFunction.vonMangoldt n = 0 := by
  rw [ArithmeticFunction.vonMangoldt_apply, if_neg h]

theorem vm0 : ArithmeticFunction.vonMangoldt 0 = 0 := by simp
theorem vm1 : ArithmeticFunction.vonMangoldt 1 = 0 := by simp
theorem vm2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 := by
  have := vm_prime (p := 2) (by norm_num); simpa using this
theorem vm3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 := by
  have := vm_prime (p := 3) (by norm_num); simpa using this
theorem vm5 : ArithmeticFunction.vonMangoldt 5 = Real.log 5 := by
  have := vm_prime (p := 5) (by norm_num); simpa using this
theorem vm7 : ArithmeticFunction.vonMangoldt 7 = Real.log 7 := by
  have := vm_prime (p := 7) (by norm_num); simpa using this
theorem vm4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
  have := vm_pow (p := 2) (k := 2) (by norm_num) (by norm_num); simpa using this
theorem vm9 : ArithmeticFunction.vonMangoldt 9 = Real.log 3 := by
  have := vm_pow (p := 3) (k := 2) (by norm_num) (by norm_num); simpa using this
theorem vm25 : ArithmeticFunction.vonMangoldt 25 = Real.log 5 := by
  have := vm_pow (p := 5) (k := 2) (by norm_num) (by norm_num); simpa using this
theorem vm27 : ArithmeticFunction.vonMangoldt 27 = Real.log 3 := by
  have := vm_pow (p := 3) (k := 3) (by norm_num) (by norm_num); simpa using this
theorem not_ipp {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpn : p ∣ n) (hqn : q ∣ n) :
    ¬ IsPrimePow n := by
  rintro ⟨r, k, hr, _, hrk⟩
  have hr' : r.Prime := Nat.prime_iff.2 hr
  have h1 : p = r := (Nat.prime_dvd_prime_iff_eq hp hr').1 (hp.dvd_of_dvd_pow (hrk ▸ hpn))
  have h2 : q = r := (Nat.prime_dvd_prime_iff_eq hq hr').1 (hq.dvd_of_dvd_pow (hrk ▸ hqn))
  exact hpq (h1.trans h2.symm)
theorem vm6 : ArithmeticFunction.vonMangoldt 6 = 0 :=
  vm_zero_of (not_ipp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem vm12 : ArithmeticFunction.vonMangoldt 12 = 0 :=
  vm_zero_of (not_ipp (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem vm15 : ArithmeticFunction.vonMangoldt 15 = 0 :=
  vm_zero_of (not_ipp (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem vm21 : ArithmeticFunction.vonMangoldt 21 = 0 :=
  vm_zero_of (not_ipp (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem vm35 : ArithmeticFunction.vonMangoldt 35 = 0 :=
  vm_zero_of (not_ipp (p := 5) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem vm105 : ArithmeticFunction.vonMangoldt 105 = 0 :=
  vm_zero_of (not_ipp (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- log values. -/
theorem log4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
theorem log9 : Real.log 9 = 2 * Real.log 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
theorem log25 : Real.log 25 = 2 * Real.log 5 := by
  rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
theorem log27 : Real.log 27 = 3 * Real.log 3 := by
  rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; norm_num
theorem log6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
theorem log15 : Real.log 15 = Real.log 3 + Real.log 5 := by
  rw [show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
theorem log12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
  rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), log4]

end Pins1093
