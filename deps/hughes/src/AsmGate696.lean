import ZsRoute

/-!
# Proof of `ArcsZSRoute.Assembly` (n47; the paper lines 1092-1093), unit

Take `C' = 10 + 2|C|` and `x0' = max x0 (2^(1/δ))`, so `N ≥ x^δ ≥ 2`.
* `⌈a⌉₊ > ⌊b⌋₊`: the sum is empty.
* `|u| ≤ N^(1/3)`: `Small` gives `‖S - ∫_a^b y^{iu} dy‖ ≤ 3(1+|u|) ≤ 6N/|u|` (as `|u|² ≤ |u|³ ≤ N`), and
 `‖∫_a^b y^{iu} dy‖ = ‖b^{1+iu} - a^{1+iu}‖/‖1+iu‖ ≤ (a+b)/|u| ≤ 4N/|u|`; total `10 N/|u|`. No condition on `c`.
* `|u| > N^(1/3)`: by conjugation the norm of the sum at `u` equals that at `|u|`; the sum over
 `Icc ⌈a⌉₊ ⌊b⌋₊` is `pre ⌊b⌋₊ |u| - pre (⌈a⌉₊ - 1) |u|`, both arguments in `[1, 2N]`; the hypothesis twice.
-/

namespace AsmF696

open Complex ArcsZS ArcsZSPlan ArcsZSRoute

/-- Conjugation: the sum of `n^{-iu}` has the same norm as the sum of `n^{iu}` (every `n : ℕ`, `arg n = 0 ≠ π`). -/
theorem norm_sum_neg (s : Finset ℕ) (u : ℝ) :
    ‖∑ n ∈ s, (n : ℂ) ^ (((-u : ℝ) : ℂ) * I)‖ = ‖∑ n ∈ s, (n : ℂ) ^ ((u : ℂ) * I)‖ := by
  have h : ∑ n ∈ s, (n : ℂ) ^ (((-u : ℝ) : ℂ) * I)
      = (starRingEnd ℂ) (∑ n ∈ s, (n : ℂ) ^ ((u : ℂ) * I)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have h1 : ((-u : ℝ) : ℂ) * I = (starRingEnd ℂ) ((u : ℂ) * I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]
      exact Real.pi_pos.ne
    rw [h1, Complex.cpow_conj _ _ harg, map_natCast]
  rw [h, Complex.norm_conj]

/-- The integers of `[k, m]` as a difference of two prefixes, for `1 ≤ k ≤ m`. -/
theorem sum_Icc_eq_sub (v : ℝ) (k m : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∑ n ∈ Finset.Icc k m, (n : ℂ) ^ ((v : ℂ) * I) =
      ∑ n ∈ Finset.Icc 1 m, (n : ℂ) ^ ((v : ℂ) * I) -
        ∑ n ∈ Finset.Icc 1 (k - 1), (n : ℂ) ^ ((v : ℂ) * I) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have e1 : Finset.Icc (j + 1) m = Finset.Ioc j m := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have e2 : Finset.Icc 1 m = Finset.Ioc 0 m := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have e3 : Finset.Icc 1 (j + 1 - 1) = Finset.Ioc 0 j := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hjm : j ≤ m := by omega
  rw [e1, e2, e3, ← Finset.sum_Ioc_consecutive (fun n : ℕ => (n : ℂ) ^ ((v : ℂ) * I))
    (Nat.zero_le j) hjm]
  ring

/-- `‖∫_a^b y^{iu} dy‖ ≤ (a + b)/|u|` for `a, b > 0`, `u ≠ 0` (primitive `y^{1+iu}/(1+iu)`). -/
theorem norm_integral_le (u a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : u ≠ 0) :
    ‖∫ y in a..b, (y : ℂ) ^ ((u : ℂ) * I)‖ ≤ (a + b) / |u| := by
  have hre : -1 < ((u : ℂ) * I).re := by simp
  rw [integral_cpow (Or.inl hre), norm_div]
  have hnum : ‖(b : ℂ) ^ ((u : ℂ) * I + 1) - (a : ℂ) ^ ((u : ℂ) * I + 1)‖ ≤ b + a := by
    have hre1 : ((u : ℂ) * I + 1).re = 1 := by simp
    calc ‖(b : ℂ) ^ ((u : ℂ) * I + 1) - (a : ℂ) ^ ((u : ℂ) * I + 1)‖
        ≤ ‖(b : ℂ) ^ ((u : ℂ) * I + 1)‖ + ‖(a : ℂ) ^ ((u : ℂ) * I + 1)‖ := norm_sub_le _ _
      _ = b + a := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hb, Complex.norm_cpow_eq_rpow_re_of_pos ha, hre1,
          Real.rpow_one, Real.rpow_one]
  have hden : |u| ≤ ‖(u : ℂ) * I + 1‖ := by
    have h := Complex.abs_im_le_norm ((u : ℂ) * I + 1)
    have him : ((u : ℂ) * I + 1).im = u := by simp
    rw [him] at h
    exact h
  have hu' : 0 < |u| := abs_pos.mpr hu
  have hden0 : 0 < ‖(u : ℂ) * I + 1‖ := lt_of_lt_of_le hu' hden
  calc ‖(b : ℂ) ^ ((u : ℂ) * I + 1) - (a : ℂ) ^ ((u : ℂ) * I + 1)‖ / ‖(u : ℂ) * I + 1‖
      ≤ (b + a) / ‖(u : ℂ) * I + 1‖ := div_le_div_of_nonneg_right hnum hden0.le
    _ ≤ (b + a) / |u| := div_le_div_of_nonneg_left (by linarith) hu' hden
    _ = (a + b) / |u| := by rw [add_comm]

/-- **Assembly** (n47). -/
theorem assembly : ArcsZSRoute.Assembly := by
  intro hSmall δ C0 c C x0 hδ _hC0 _hc hpre
  refine ⟨10 + 2 * |C|, max x0 ((2 : ℝ) ^ (1 / δ)), ?_⟩
  intro x hx N u a b hN hu1 hux ha hb
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ^ (1 / δ) ≤ x := le_trans (le_max_right _ _) hx
  -- `N ≥ 2`
  have hN2 : 2 ≤ N := by
    have h1 : ((2 : ℝ) ^ (1 / δ)) ^ δ ≤ x ^ δ :=
      Real.rpow_le_rpow (by positivity) hx2 hδ.le
    have h2 : ((2 : ℝ) ^ (1 / δ)) ^ δ = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_mul_cancel₀ hδ.ne',
        Real.rpow_one]
    linarith
  have hNpos : 0 < N := by linarith
  have hupos : 0 < |u| := by linarith
  have hRHS0 : 0 ≤ N / |u| + N ^ (1 - c) := by positivity
  have hC'0 : 0 ≤ 10 + 2 * |C| := by positivity
  by_cases hkm : ⌈a⌉₊ ≤ ⌊b⌋₊
  swap
  · rw [Finset.Icc_eq_empty hkm, Finset.sum_empty, norm_zero]
    exact mul_nonneg hC'0 hRHS0
  -- a non-empty interval: `2 ≤ ⌈a⌉₊ ≤ ⌊b⌋₊`, `a ≤ b`
  have ha2 : 2 ≤ a := by linarith
  have hk2 : 2 ≤ ⌈a⌉₊ := by
    have h : (2 : ℝ) ≤ (⌈a⌉₊ : ℝ) := le_trans ha2 (Nat.le_ceil a)
    exact_mod_cast h
  have hb1 : 1 ≤ b := Nat.floor_pos.mp (by omega)
  have hfb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hkmR : (⌈a⌉₊ : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast hkm
  have hab : a ≤ b := by linarith [Nat.le_ceil a]
  by_cases hsmall : |u| ≤ N ^ (1 / 3 : ℝ)
  · -- small `u`: `Small` and the integral
    have hS := hSmall N u a b hNpos ha hab hb
    have hI := norm_integral_le u a b (by linarith) (by linarith) (abs_pos.mp hupos)
    have hu3 : |u| ^ 3 ≤ N := by
      have h1 : |u| ^ 3 ≤ (N ^ (1 / 3 : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hsmall 3
      have h2 : (N ^ (1 / 3 : ℝ)) ^ 3 = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        norm_num
      linarith
    have hu2 : |u| ^ 2 ≤ N := by
      nlinarith [mul_le_mul_of_nonneg_left hu1 (sq_nonneg |u|)]
    set S := ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * I) with hSdef
    set J := ∫ y in a..b, (y : ℂ) ^ ((u : ℂ) * I) with hJdef
    have hSle : ‖S‖ ≤ 3 * (1 + |u|) + (a + b) / |u| := by
      calc ‖S‖ = ‖(S - J) + J‖ := by rw [sub_add_cancel]
        _ ≤ ‖S - J‖ + ‖J‖ := norm_add_le _ _
        _ ≤ 3 * (1 + |u|) + (a + b) / |u| := add_le_add hS hI
    have h1 : 3 * (1 + |u|) ≤ 6 * (N / |u|) := by
      rw [mul_div_assoc', le_div_iff₀ hupos]
      nlinarith
    have h2 : (a + b) / |u| ≤ 4 * (N / |u|) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hupos.le
    have h3 : 0 ≤ N / |u| := by positivity
    have h4 : 0 ≤ N ^ (1 - c) := by positivity
    have h5 : 0 ≤ |C| := abs_nonneg C
    calc ‖S‖ ≤ 10 * (N / |u|) := by linarith
      _ ≤ (10 + 2 * |C|) * (N / |u| + N ^ (1 - c)) := by
        nlinarith [mul_nonneg h5 h3, mul_nonneg h5 h4]
  · -- large `u`: conjugate to `|u|`, then two prefixes
    replace hsmall : N ^ (1 / 3 : ℝ) < |u| := not_le.mp hsmall
    have hS_eq : ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ ((u : ℂ) * I)‖
        = ‖∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, (n : ℂ) ^ (((|u| : ℝ) : ℂ) * I)‖ := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, norm_sum_neg]
    rw [hS_eq, sum_Icc_eq_sub |u| ⌈a⌉₊ ⌊b⌋₊ (by omega) hkm]
    have hy1 : pre (⌊b⌋₊ : ℝ) |u| = ∑ n ∈ Finset.Icc 1 ⌊b⌋₊, (n : ℂ) ^ (((|u| : ℝ) : ℂ) * I) := by
      simp only [pre, Nat.floor_natCast]
    have hy2 : pre ((⌈a⌉₊ - 1 : ℕ) : ℝ) |u| =
        ∑ n ∈ Finset.Icc 1 (⌈a⌉₊ - 1), (n : ℂ) ^ (((|u| : ℝ) : ℂ) * I) := by
      simp only [pre, Nat.floor_natCast]
    rw [← hy1, ← hy2]
    have hy1a : (1 : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊b⌋₊)
    have hy2a : (1 : ℝ) ≤ ((⌈a⌉₊ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌈a⌉₊ - 1)
    have hy2b : ((⌈a⌉₊ - 1 : ℕ) : ℝ) ≤ (⌊b⌋₊ : ℝ) := by
      exact_mod_cast (by omega : ⌈a⌉₊ - 1 ≤ ⌊b⌋₊)
    have hB1 := hpre x hx0 N |u| (⌊b⌋₊ : ℝ) hN hsmall hux hy1a (by linarith)
    have hB2 := hpre x hx0 N |u| ((⌈a⌉₊ - 1 : ℕ) : ℝ) hN hsmall hux hy2a (by linarith)
    have h3 : 0 ≤ N / |u| := by positivity
    have h4 : 0 ≤ N ^ (1 - c) := by positivity
    calc ‖pre (⌊b⌋₊ : ℝ) |u| - pre ((⌈a⌉₊ - 1 : ℕ) : ℝ) |u|‖
        ≤ ‖pre (⌊b⌋₊ : ℝ) |u|‖ + ‖pre ((⌈a⌉₊ - 1 : ℕ) : ℝ) |u|‖ := norm_sub_le _ _
      _ ≤ C * N ^ (1 - c) + C * N ^ (1 - c) := add_le_add hB1 hB2
      _ ≤ (10 + 2 * |C|) * (N / |u| + N ^ (1 - c)) := by
        nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) h4, mul_nonneg (abs_nonneg C) h3]

end AsmF696
