import Mathlib

/-!
# NonVacB (ArcRed), module 1: the explicit band bound `1/32 ≤ V`.

Proof text adapted, in the fresh namespace `NVB783`, from the audited H613VCheb, H613VInterval,
H613VChain and H613VMain of Headline (themselves from Mertens n24).
For `c ≥ 2` and `w ≥ 16`, the primes `p` with `e^w < p ≤ e^{cw}` have `∑ 1/p ≥ 1/32`.
-/

namespace NVB783

open Real

/-- The exact band of `Engine.BHyp`: primes `p ≤ ⌊e^{cw}⌋` with `e^w < p`. -/
noncomputable def bandSet (c w : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊Real.exp (c*w)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))

lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  push_cast
  ring

/-- The error terms of `theta_ge (4n)` are at most `n log 2` once `n ≥ 3794948`. -/
lemma err_le (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log (4 * n + 1) + 2 * √(4 * n) * Real.log (4 * n) ≤ n * Real.log 2 := by
  have hn1 : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ 5 * n := by positivity
  -- v = (5n)^(1/4)
  set v : ℝ := (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ with hv
  have hv0 : 0 ≤ v := Real.rpow_nonneg hx0 _
  have hv4 : v ^ 4 = 5 * (n : ℝ) := Real.rpow_inv_natCast_pow hx0 (by norm_num)
  have hlogx : Real.log (5 * n) ≤ 4 * v := by
    have h := Real.log_le_rpow_div hx0 (ε := ((4 : ℕ) : ℝ)⁻¹) (by norm_num)
    have h' : (5 * (n : ℝ)) ^ ((4 : ℕ) : ℝ)⁻¹ / ((4 : ℕ) : ℝ)⁻¹ = 4 * v := by
      rw [hv, div_inv_eq_mul]
      push_cast
      ring
    linarith
  -- v ≥ 66 since v^4 = 5n ≥ 18974740 > 66^4
  have hv66 : (66 : ℝ) ≤ v := by
    by_contra h
    push Not at h
    have h4 : v ^ 4 < (66 : ℝ) ^ 4 := pow_lt_pow_left₀ h hv0 (by norm_num)
    rw [hv4] at h4
    norm_num at h4
    linarith
  have hlog1 : Real.log (4 * n + 1) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log (4 * n) ≤ Real.log (5 * n) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog3 : 0 ≤ Real.log (4 * n) := Real.log_nonneg (by linarith)
  have hsq : √(4 * (n : ℝ)) ≤ v ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    norm_num
    linarith
  have hsq0 : 0 ≤ √(4 * (n : ℝ)) := Real.sqrt_nonneg _
  have hprod : 2 * √(4 * (n : ℝ)) * Real.log (4 * n) ≤ 2 * v ^ 2 * (4 * v) := by
    have := mul_le_mul hsq (hlog2.trans hlogx) hlog3 (by positivity)
    nlinarith
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hv3 : 0 ≤ v ^ 3 := by positivity
  have hmain : 9 * v ^ 3 ≤ v ^ 4 * Real.log 2 / 5 := by
    have h1 : (66 : ℝ) * 0.6931471803 ≤ v * Real.log 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hv3
    nlinarith
  have hsmall : 4 * v ≤ v ^ 3 := by nlinarith
  have hn' : (n : ℝ) = v ^ 4 / 5 := by rw [hv4]; ring
  have hnl : (n : ℝ) * Real.log 2 = v ^ 4 * Real.log 2 / 5 := by rw [hn']; ring
  linarith [hlog1, hlogx, hprod, hmain, hsmall, hnl]

/-- Chebyshev difference bound: `n log 2 ≤ θ(4n) - θ(n)` for `n ≥ 3794948`. -/
theorem cheb_diff (n : ℕ) (hn : 3794948 ≤ n) :
    (n : ℝ) * Real.log 2 ≤ Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n := by
  have h1 := Chebyshev.theta_ge (4 * n)
  have h2 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (by positivity)
  have h3 := err_le n hn
  rw [log_four_eq] at h2
  push_cast at h1 ⊢
  nlinarith

/-- `θ(4n) - θ(n)` is the sum of `log p` over the primes in `(n, 4n]`. -/
lemma theta_sub_eq (n : ℕ) :
    Chebyshev.theta ((4 * n : ℕ) : ℝ) - Chebyshev.theta n =
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le n) (by omega : n ≤ 4 * n)]
  ring

/-- Termwise `log p ≤ 4n log(4n) / p` on `(n, 4n]`. -/
lemma sum_log_le (n : ℕ) :
    ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, Real.log p ≤
      (4 * n * Real.log (4 * n)) *
        ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨_, hp4⟩, hprime⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
  have hpn : (p : ℝ) ≤ 4 * n := by exact_mod_cast hp4
  rw [mul_one_div, le_div_iff₀ hp0]
  have hlogp : Real.log p ≤ Real.log (4 * n) := Real.log_le_log hp0 hpn
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  nlinarith

/-- One interval: `(log 2 / 4) / log (4n) ≤ ∑_{p prime, n < p ≤ 4n} 1/p` for `n ≥ 3794948`. -/
theorem interval_recip (n : ℕ) (hn : 3794948 ≤ n) :
    Real.log 2 / 4 / Real.log (4 * n) ≤
      ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p := by
  have h1 := cheb_diff n hn
  rw [theta_sub_eq] at h1
  have h2 := sum_log_le n
  have hn0 : (0 : ℝ) < n := by
    have : (3794948 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hL : 0 < Real.log (4 * n) := Real.log_pos (by linarith [show (3794948 : ℝ) ≤ n by exact_mod_cast hn])
  set S := ∑ p ∈ (Finset.Ioc n (4 * n)).filter Nat.Prime, (1 : ℝ) / p
  rw [div_div, div_le_iff₀ (by positivity)]
  have h3 : (n : ℝ) * Real.log 2 ≤ n * (S * (4 * Real.log (4 * n))) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn0

/-- Sum of `1/p` over the primes in `(a, b]`. Proof-local. -/
noncomputable def S (a b : ℕ) : ℝ := ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / p

lemma S_nonneg (a b : ℕ) : 0 ≤ S a b :=
  Finset.sum_nonneg (fun p _ => by positivity)

lemma S_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b + S b c = S a c := by
  unfold S
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_Ioc_consecutive _ hab hbc

lemma S_mono_right {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : S a b ≤ S a c := by
  rw [← S_add hab hbc]
  linarith [S_nonneg b c]

lemma S_self (a : ℕ) : S a a = 0 := by
  simp [S]

/-- Chaining: if `A ≥ 3794948` and `log (A 4^K) ≤ L`, then the primes in `(A, A 4^K]`
contribute at least `K (log 2 / 4) / L`. -/
theorem chain (A K : ℕ) (hA : 3794948 ≤ A) (L : ℝ) (hL : Real.log ((A : ℝ) * 4 ^ K) ≤ L) :
    (K : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ K) := by
  have hA1 : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
  have key : ∀ j : ℕ, j ≤ K → (j : ℝ) * (Real.log 2 / 4 / L) ≤ S A (A * 4 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [S_self]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hAj : A ≤ A * 4 ^ j := Nat.le_mul_of_pos_right A (by positivity)
      have hstep := interval_recip (A * 4 ^ j) (le_trans hA hAj)
      have heq : A * 4 ^ (j + 1) = 4 * (A * 4 ^ j) := by ring
      rw [heq, ← S_add hAj (by omega : A * 4 ^ j ≤ 4 * (A * 4 ^ j))]
      -- the new interval's log is at most L
      have hcast : ((A * 4 ^ j : ℕ) : ℝ) = (A : ℝ) * 4 ^ j := by push_cast; ring
      have hpos : (1 : ℝ) < 4 * ((A * 4 ^ j : ℕ) : ℝ) := by
        rw [hcast]
        have : (1 : ℝ) ≤ 4 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hle : 4 * ((A * 4 ^ j : ℕ) : ℝ) ≤ (A : ℝ) * 4 ^ K := by
        rw [hcast]
        have : (4 : ℝ) ^ (j + 1) ≤ 4 ^ K := pow_le_pow_right₀ (by norm_num) hj
        rw [pow_succ] at this
        nlinarith
      have hlog : Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤ L :=
        (Real.log_le_log (by linarith) hle).trans hL
      have hlogpos : 0 < Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) := Real.log_pos hpos
      have hdiv : Real.log 2 / 4 / L ≤ Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hlogpos hlog
      have hS : Real.log 2 / 4 / Real.log (4 * ((A * 4 ^ j : ℕ) : ℝ)) ≤
          S (A * 4 ^ j) (4 * (A * 4 ^ j)) := hstep
      push_cast
      linarith
  exact key K le_rfl

/-- The binding band Finset is the set of primes in `(⌊e^w⌋₊, ⌊e^{cw}⌋₊]` (any real `c`, `w`). -/
lemma band_eq (c w : ℝ) :
    (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)) =
      (Finset.Ioc ⌊Real.exp w⌋₊ ⌊Real.exp (c * w)⌋₊).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
    Nat.floor_lt (Real.exp_pos w).le]
  tauto

lemma exp16 : (3794948 : ℝ) ≤ Real.exp 16 := by
  have h := Real.exp_one_gt_d9
  have h16 : Real.exp 16 = Real.exp 1 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h16]
  have : (2.7182818283 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) h.le 16
  have h2 : (3794948 : ℝ) ≤ (2.7182818283 : ℝ) ^ 16 := by norm_num
  linarith

/-- V1 at every `c ≥ 2`, explicit constants: for `w ≥ 16`, `1/32 ≤ Vsum c w`. -/
theorem v1_explicit (c : ℝ) (hc : 2 ≤ c) (w : ℝ) (hw : 16 ≤ w) :
    (1 : ℝ) / 32 ≤ (∑ p ∈ bandSet c w, (1 : ℝ) / p) := by
  rw [bandSet, band_eq c w]
  set A := ⌊Real.exp w⌋₊ with hAdef
  set B := ⌊Real.exp (c * w)⌋₊ with hBdef
  set K := ⌊w / Real.log 4⌋₊ with hKdef
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hexpw : (3794948 : ℝ) ≤ Real.exp w :=
    exp16.trans (Real.exp_le_exp.mpr hw)
  have hA : 3794948 ≤ A := Nat.le_floor (by exact_mod_cast hexpw)
  have hAreal : (A : ℝ) ≤ Real.exp w := Nat.floor_le (Real.exp_pos w).le
  have hA1 : (1 : ℝ) ≤ A := by
    have : (3794948 : ℝ) ≤ A := by exact_mod_cast hA
    linarith
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hKle : (K : ℝ) * Real.log 4 ≤ w := by
    have := Nat.floor_le (div_nonneg hw0 hlog4.le)
    rw [← hKdef] at this
    rwa [le_div_iff₀ hlog4] at this
  have hKgt : w / Real.log 4 < K + 1 := by
    have := Nat.lt_floor_add_one (w / Real.log 4)
    rwa [← hKdef] at this
  have h4K : (4 : ℝ) ^ K ≤ Real.exp w := by
    have : (4 : ℝ) ^ K = Real.exp (K * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr hKle
  have hprod : (A : ℝ) * 4 ^ K ≤ Real.exp (2 * w) := by
    calc (A : ℝ) * 4 ^ K ≤ Real.exp w * Real.exp w :=
          mul_le_mul hAreal h4K (by positivity) (Real.exp_pos w).le
      _ = Real.exp (2 * w) := by rw [← Real.exp_add]; ring_nf
  have hprodc : (A : ℝ) * 4 ^ K ≤ Real.exp (c * w) :=
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hnat : A * 4 ^ K ≤ B := Nat.le_floor (by push_cast; exact hprodc)
  have hlogL : Real.log ((A : ℝ) * 4 ^ K) ≤ 2 * w := by
    calc Real.log ((A : ℝ) * 4 ^ K) ≤ Real.log (Real.exp (2 * w)) :=
          Real.log_le_log (by positivity) hprod
      _ = 2 * w := Real.log_exp _
  have hchain := chain A K hA (2 * w) hlogL
  have hmono : S A (A * 4 ^ K) ≤ S A B :=
    S_mono_right (Nat.le_mul_of_pos_right A (by positivity)) hnat
  -- arithmetic: K (log 2 / 4) / (2w) ≥ 1/32
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl4 : Real.log 4 = 2 * Real.log 2 := log_four_eq
  -- from hKgt: w < (K + 1) * log 4 = 2 (K + 1) log 2
  have hK2 : w < (K + 1) * (2 * Real.log 2) := by
    rw [div_lt_iff₀ hlog4, hl4] at hKgt
    linarith
  have hfinal : (1 : ℝ) / 32 ≤ (K : ℝ) * (Real.log 2 / 4 / (2 * w)) := by
    have hw' : 0 < w := by linarith
    rw [show (K : ℝ) * (Real.log 2 / 4 / (2 * w)) = (K * Real.log 2) / (8 * w) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    -- 8w/32 = w/4 ≤ K log 2, from w < 2 (K+1) log 2 and w ≥ 16 > 4 log 2
    nlinarith
  show (1 : ℝ) / 32 ≤ S A B
  linarith


end NVB783
