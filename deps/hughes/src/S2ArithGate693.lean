import ZsPlan

/-!
# Proof of `ArcsZSPlan.S2Arith` (the paper line 1121), unit

`K = 12 + 60 Cz`, `x0 = max x1 (exp 1)`, where `x1` comes from `(log x)^B = o(x)`
(`isLittleO_log_rpow_rpow_atTop`): for `x ≥ x1`, `x ≥ 3` and `(log x)^B ≤ x / (4 cX)`, hence
`2 (cX x L^B + 1) + 2 ≤ x²/2 + 4 ≤ x²` (condition (b)).

For (c), with `L = log x ≥ 1` (as `x ≥ e`) and `N' ≥ x^{1/6} ≥ 1`:
* `s ≤ exp((2As+2)L/Cflat) ≤ exp(cz L/6) = (x^{1/6})^{cz} ≤ N'^{cz}`, so `s N'^{1-cz} ≤ N'`;
* `log(2(cX x L^B + 1) + 1) ≤ log(x²) = 2L` by (b);
* so the bracket is `≤ N'(2 + 4Cz + 6Cz L) ≤ N'(2 + 10Cz) L`, `(N'+1) L^{2Cb} ≤ 2N' L^{2Cb}`, and
 `L^{2Cb+1} = L^{2Cb} L`: the left side is `≤ 6(2 + 10Cz) L^{2Cb+1} = K L^{2Cb+1}`.
-/

namespace S2ArithGateF693

open Real Filter Asymptotics

/-- Condition (b), eventually in `x`. -/
theorem evB (B cX : ℝ) (hcX : 0 < cX) :
    ∀ᶠ x in atTop, 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ (2 : ℝ) := by
  have hc : (0 : ℝ) < 1 / (4 * cX) := div_pos one_pos (by linarith)
  have h1 := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1)).bound hc
  filter_upwards [h1, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hx0 : 0 ≤ x := by linarith
  simp only [Real.rpow_one, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg hx0] at hx
  have hLB : Real.log x ^ B ≤ 1 / (4 * cX) * x := le_trans (le_abs_self _) hx
  have hcX0 : cX ≠ 0 := ne_of_gt hcX
  have key : cX * x * Real.log x ^ B ≤ x ^ 2 / 4 := by
    calc cX * x * Real.log x ^ B ≤ cX * x * (1 / (4 * cX) * x) :=
          mul_le_mul_of_nonneg_left hLB (mul_nonneg hcX.le hx0)
      _ = x ^ 2 / 4 := by field_simp
  have h9 : 9 ≤ x ^ 2 := by nlinarith
  rw [Real.rpow_two]
  linarith

/-- The final algebra of (c), with the transcendental pieces as variables:
`T = log(2R+1)`, `Q = L^{2Cb}`, `w = N'^{1-cz}`. -/
theorem alg (Cz N' L T Q s w : ℝ) (hCz : 0 ≤ Cz) (hN : 1 ≤ N') (hL : 1 ≤ L) (hT : T ≤ 2 * L)
    (hQ : 0 ≤ Q) (hsw : s * w ≤ N') :
    3 * ((N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w) * ((N' + 1) * Q)) / N' ^ 2 ≤
      (12 + 60 * Cz) * (Q * L) := by
  have hNpos : 0 < N' := by linarith
  rw [div_le_iff₀ (pow_pos hNpos 2)]
  have hCzN : 0 ≤ Cz * N' := mul_nonneg hCz hNpos.le
  have h1 : Cz * N' * (3 * (1 + T)) ≤ Cz * N' * (3 * (1 + 2 * L)) := by
    apply mul_le_mul_of_nonneg_left _ hCzN
    linarith
  have h2 : Cz * s * w ≤ Cz * N' := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsw hCz
  have h3 : 0 ≤ (L - 1) * N' := mul_nonneg (by linarith) hNpos.le
  have h4 : 0 ≤ (L - 1) * (Cz * N') := mul_nonneg (by linarith) hCzN
  have hbr : N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w ≤ N' * ((2 + 10 * Cz) * L) := by
    nlinarith [h1, h2, h3, h4]
  have hsec : (N' + 1) * Q ≤ 2 * N' * Q := by
    apply mul_le_mul_of_nonneg_right _ hQ
    linarith
  have hsec0 : 0 ≤ (N' + 1) * Q := mul_nonneg (by linarith) hQ
  have hbr0 : 0 ≤ N' * ((2 + 10 * Cz) * L) :=
    mul_nonneg hNpos.le (mul_nonneg (by linarith) (by linarith))
  calc 3 * ((N' + 1 + Cz * N' * (3 * (1 + T)) + Cz * s * w) * ((N' + 1) * Q))
      ≤ 3 * ((N' * ((2 + 10 * Cz) * L)) * (2 * N' * Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hbr hsec hsec0 hbr0
    _ = (12 + 60 * Cz) * (Q * L) * N' ^ 2 := by ring

/-- `ArcsZSPlan.S2Arith`, with `K = 12 + 60 Cz`. -/
theorem s2arith : ArcsZSPlan.S2Arith := by
  intro cz Cz As B Cb Cflat cX hcz hCz hAs hB hCb hcX hCflat hC
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp (evB B cX hcX)
  refine ⟨12 + 60 * Cz, max x1 (Real.exp 1), fun x hx => ?_⟩
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  have hb := hx1 x (le_trans (le_max_left _ _) hx)
  -- (b) with a natural-number square; `hb` (with `x ^ (2:ℝ)`) is cleared below, because `linarith`
  -- parses `x ^ (2:ℝ)` as the polynomial `x^2` and then fails its own `ring` certificate check.
  have hb2 : 2 * (cX * x * Real.log x ^ B + 1) + 2 ≤ x ^ 2 := by
    have h := hb
    rw [Real.rpow_two] at h
    exact h
  have he : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hx1' : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hL0 : 0 ≤ Real.log x := by linarith
  refine ⟨hx1', hb, ?_⟩
  clear hb hx1
  intro N' s hN' hs0 hs
  have hx6 : 1 ≤ x ^ (1 / 6 : ℝ) := Real.one_le_rpow hx1' (by norm_num)
  have hN1 : 1 ≤ N' := le_trans hx6 hN'
  have hNpos : 0 < N' := by linarith
  -- the s-term: s ≤ N'^cz, hence s N'^(1-cz) ≤ N'
  have hCpos : 0 < Cflat := by linarith
  have h6 : 6 * (2 * As + 2) ≤ Cflat * cz := (div_le_iff₀ hcz).mp hC
  have hexp : (2 * As + 2) * Real.log x / Cflat ≤ cz * Real.log x / 6 := by
    rw [div_le_iff₀ hCpos]
    nlinarith [mul_le_mul_of_nonneg_left h6 hL0]
  have hsN : s ≤ N' ^ cz := by
    calc s ≤ Real.exp ((2 * As + 2) * Real.log x / Cflat) := hs
      _ ≤ Real.exp (cz * Real.log x / 6) := Real.exp_le_exp.mpr hexp
      _ = (x ^ (1 / 6 : ℝ)) ^ cz := by
          rw [← Real.rpow_mul hxpos.le, Real.rpow_def_of_pos hxpos]
          congr 1
          ring
      _ ≤ N' ^ cz := Real.rpow_le_rpow (Real.rpow_nonneg hxpos.le _) hN' hcz.le
  have hu : s * N' ^ (1 - cz) ≤ N' := by
    calc s * N' ^ (1 - cz) ≤ N' ^ cz * N' ^ (1 - cz) :=
          mul_le_mul_of_nonneg_right hsN (Real.rpow_nonneg hNpos.le _)
      _ = N' := by
          rw [← Real.rpow_add hNpos, show cz + (1 - cz) = (1 : ℝ) by ring, Real.rpow_one]
  -- the logarithm: log(2R + 1) ≤ 2L, from (b)
  have hLB0 : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hL0 _
  have hprod : 0 ≤ cX * x * Real.log x ^ B := mul_nonneg (mul_nonneg hcX.le hxpos.le) hLB0
  have hpos3 : 0 < 2 * (cX * x * Real.log x ^ B + 1) + 1 := by linarith
  have hT : Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) ≤ 2 * Real.log x := by
    calc Real.log (2 * (cX * x * Real.log x ^ B + 1) + 1) ≤ Real.log (x ^ 2) :=
          Real.log_le_log hpos3 (by linarith)
      _ = 2 * Real.log x := by
          rw [Real.log_pow]
          norm_num
  -- L^(2Cb+1) = L^(2Cb) · L
  have hpow : Real.log x ^ (2 * Cb + 1) = Real.log x ^ (2 * Cb) * Real.log x := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hpow]
  exact alg Cz N' (Real.log x) _ _ s (N' ^ (1 - cz)) hCz hN1 hL hT
    (Real.rpow_nonneg hL0 _) hu

end S2ArithGateF693
