import NoShiuPlan

/-!
# NSFull1191: `NoShiuPlan.FullRange` from `NoShiuPlan.WXTau` and `NoShiuPlan.Moments` (local build only)

Step (3). For `x < n ≤ 2x` and `x > |ν|`: `W_X(𝔞n+ν) ≤ τ(𝔞n+ν)` (WXTau), `τ(n)^3 τ(m) ≤ τ(n)^4 + τ(m)^4`, then the
fourth moment over `n ≤ ⌊2x⌋` and, through the affine transport, over `m ≤ 𝔞⌊2x⌋ + |ν|`; both ranges are at most
`(2𝔞+1)x`, and `1 + log M ≤ (2 + log(2𝔞+1)) L`. The exponent is 15, absolute. Uses exactly WXTau, Moments.
-/

namespace NSFull1191

open Finset

theorem cube_mul_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a ^ 3 * b ≤ a ^ 4 + b ^ 4 := by
  rcases le_total a b with h | h
  · calc a ^ 3 * b ≤ b ^ 3 * b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h 3) hb
      _ = b ^ 4 := by ring
      _ ≤ a ^ 4 + b ^ 4 := by linarith [pow_nonneg ha 4]
  · calc a ^ 3 * b ≤ a ^ 3 * a := mul_le_mul_of_nonneg_left h (pow_nonneg ha 3)
      _ = a ^ 4 := by ring
      _ ≤ a ^ 4 + b ^ 4 := by linarith [pow_nonneg hb 4]

/-- `M (1 + log M)^15 ≤ K Λ^15 x L^15` for `M ≤ K x`, `K ≥ 1`, `Λ = 2 + log K`, `L = log x ≥ 1`. -/
theorem range_bound (K x : ℝ) (M : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ Real.log x) (hx : 0 < x)
    (hM : (M : ℝ) ≤ K * x) :
    (M : ℝ) * (1 + Real.log M) ^ 15 ≤ K * (2 + Real.log K) ^ 15 * x * Real.log x ^ 15 := by
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hR : 0 ≤ K * (2 + Real.log K) ^ 15 * x * Real.log x ^ 15 := by positivity
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · subst h0; simpa using hR
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hpos
  have hlogM : Real.log M ≤ Real.log K + Real.log x := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by linarith) hM
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hbase : 1 + Real.log M ≤ (2 + Real.log K) * Real.log x := by nlinarith
  have hpow : (1 + Real.log M) ^ 15 ≤ ((2 + Real.log K) * Real.log x) ^ 15 :=
    pow_le_pow_left₀ (by linarith) hbase 15
  calc (M : ℝ) * (1 + Real.log M) ^ 15 ≤ (K * x) * ((2 + Real.log K) * Real.log x) ^ 15 :=
        mul_le_mul hM hpow (by positivity) (by positivity)
    _ = K * (2 + Real.log K) ^ 15 * x * Real.log x ^ 15 := by ring

theorem fullRange_of (hW : NoShiuPlan.WXTau) (hM : NoShiuPlan.Moments) : NoShiuPlan.FullRange := by
  intro fa ν hfa
  obtain ⟨hM4, hAT⟩ := hM
  have hfaR : (1 : ℝ) ≤ (fa : ℝ) := by exact_mod_cast hfa
  set K : ℝ := 2 * (fa : ℝ) + 1 with hKdef
  have hK : 1 ≤ K := by linarith
  refine ⟨2 * (K * (2 + Real.log K) ^ 15), max (|(ν : ℝ)| + 1) (Real.exp 1), ?_⟩
  intro x hx c θ Cflat X hc hBand
  have hxν : |(ν : ℝ)| + 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx1 : 1 ≤ x := le_trans he1 hxe
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hν0 : 0 ≤ |(ν : ℝ)| := abs_nonneg _
  -- positivity of the arguments
  have hpos : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊, 0 < (fa : ℤ) * (n : ℤ) + ν := by
    intro n hn
    have hn := (Finset.mem_Ioc.1 hn).1
    have hnx : x < (n : ℝ) := by
      have := Nat.lt_floor_add_one x
      have h2 : ((⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h3 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h4 : (n : ℝ) ≤ (fa : ℝ) * (n : ℝ) := by nlinarith
    have : (0 : ℝ) < (fa : ℝ) * (n : ℝ) + (ν : ℝ) := by linarith
    exact_mod_cast this
  -- pointwise
  have hpt : ∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
      ((n.divisors.card : ℕ) : ℝ) ^ 3 * CofPlan.WX X ((fa : ℤ) * (n : ℤ) + ν) ≤
        ((n.divisors.card : ℕ) : ℝ) ^ 4 +
          (((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) ^ 4 := by
    intro n hn
    have hw := hW c θ Cflat x X hc hBand _ (hpos n hn)
    calc ((n.divisors.card : ℕ) : ℝ) ^ 3 * CofPlan.WX X ((fa : ℤ) * (n : ℤ) + ν)
        ≤ ((n.divisors.card : ℕ) : ℝ) ^ 3 *
            (((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ _ := cube_mul_le _ _ (by positivity) (by positivity)
  -- the two moments
  set F2 : ℕ := ⌊2 * x⌋₊ with hF2
  set H : ℕ := fa * F2 + ν.natAbs with hHdef
  have hsub : Ioc ⌊x⌋₊ F2 ⊆ Ioc 0 F2 := Finset.Ioc_subset_Ioc_left (Nat.zero_le _)
  have hA1 : ∑ n ∈ Ioc ⌊x⌋₊ F2, ((n.divisors.card : ℕ) : ℝ) ^ 4 ≤
      (F2 : ℝ) * (1 + Real.log F2) ^ 15 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (hM4 F2)
  have hkey : ∀ (t F' : ℕ) (μ : ℤ), t ≤ F' → ((t : ℤ) + μ).toNat ≤ F' + μ.natAbs := by
    intro t F' μ h; omega
  have hA2 : ∑ n ∈ Ioc ⌊x⌋₊ F2, (((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) ^ 4 ≤
      (H : ℝ) * (1 + Real.log H) ^ 15 := by
    have ht := hAT (Ioc ⌊x⌋₊ F2) fa ν H hfa (fun m => ((m.divisors.card : ℕ) : ℝ) ^ 4) (by simp)
      (fun _ => by positivity) (by
        intro n hn
        have hn2 : n ≤ F2 := (Finset.mem_Ioc.1 hn).2
        have hc : (fa : ℤ) * (n : ℤ) = ((fa * n : ℕ) : ℤ) := by push_cast; ring
        rw [hc]
        exact hkey (fa * n) (fa * F2) ν (Nat.mul_le_mul_left fa hn2))
    have hIcc : Icc 1 H = Ioc 0 H := by ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hIcc] at ht
    exact le_trans ht (hM4 H)
  -- the ranges are at most `K x`
  have hF2le : (F2 : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hF2K : (F2 : ℝ) ≤ K * x := by rw [hKdef]; nlinarith
  have hHK : (H : ℝ) ≤ K * x := by
    have hnat : ((ν.natAbs : ℕ) : ℝ) = |(ν : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have : (H : ℝ) = (fa : ℝ) * (F2 : ℝ) + |(ν : ℝ)| := by
      rw [hHdef]; push_cast; rw [← hnat]
    rw [this, hKdef]
    have : (fa : ℝ) * (F2 : ℝ) ≤ (fa : ℝ) * (2 * x) := mul_le_mul_of_nonneg_left hF2le (by linarith)
    nlinarith
  have hB1 := range_bound K x F2 hK hL hxpos hF2K
  have hB2 := range_bound K x H hK hL hxpos hHK
  have hr : Real.log x ^ (15 : ℝ) = Real.log x ^ (15 : ℕ) := by
    rw [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hr]
  calc ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          ((n.divisors.card : ℕ) : ℝ) ^ 3 * CofPlan.WX X ((fa : ℤ) * (n : ℤ) + ν)
      ≤ ∑ n ∈ Ioc ⌊x⌋₊ F2, (((n.divisors.card : ℕ) : ℝ) ^ 4 +
          (((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) ^ 4) := Finset.sum_le_sum hpt
    _ = ∑ n ∈ Ioc ⌊x⌋₊ F2, ((n.divisors.card : ℕ) : ℝ) ^ 4 +
          ∑ n ∈ Ioc ⌊x⌋₊ F2, (((((fa : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) ^ 4 :=
        Finset.sum_add_distrib
    _ ≤ (F2 : ℝ) * (1 + Real.log F2) ^ 15 + (H : ℝ) * (1 + Real.log H) ^ 15 := add_le_add hA1 hA2
    _ ≤ K * (2 + Real.log K) ^ 15 * x * Real.log x ^ 15 +
          K * (2 + Real.log K) ^ 15 * x * Real.log x ^ 15 := add_le_add hB1 hB2
    _ = 2 * (K * (2 + Real.log K) ^ 15) * x * Real.log x ^ 15 := by ring

end NSFull1191
