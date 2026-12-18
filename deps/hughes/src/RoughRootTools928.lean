import RoughPlan

open Filter Finset
open scoped Topology

namespace RoughRoot928

lemma cZ_nonneg (Z : ℝ) : 0 ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  apply div_nonneg (Nat.cast_nonneg p)
  have hprime := (Finset.mem_filter.mp hp).2
  have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
  linarith

lemma basic_eventual : ∀ᶠ x : ℝ in atTop,
    0 < x ∧ 1 ≤ Real.log x ∧ 2 ≤ x ^ (1 / 10 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually
      (eventually_ge_atTop (2 : ℝ))] with x hx hlog hpow
  exact ⟨hx, hlog, hpow⟩

lemma log_cutoff {x t : ℝ} (hx : 0 < x) (ht : x ^ (1 / 10 : ℝ) ≤ t) :
    Real.log x / 10 ≤ Real.log t := by
  have := Real.log_le_log (Real.rpow_pos_of_pos hx _) ht
  rw [Real.log_rpow hx] at this
  linarith

lemma vp_monotone {x t c d : ℝ} (hx : 0 < x) (ht : x ^ (1 / 10 : ℝ) ≤ t)
    (hc : 0 ≤ c) (hcd : c ≤ d) :
    Real.exp (-d * Real.sqrt (Real.log t)) ≤
      Real.exp (-c * Real.sqrt (Real.log x / 10)) := by
  apply Real.exp_le_exp.mpr
  have hs := Real.sqrt_le_sqrt (log_cutoff hx ht)
  have ht0 := Real.sqrt_nonneg (Real.log t)
  nlinarith

lemma pnt_monotone {x t b : ℝ} (hx : 0 < x) (hL : 0 < Real.log x)
    (ht : x ^ (1 / 10 : ℝ) ≤ t) (hb : 0 ≤ b) :
    Real.log t ^ (-b) ≤ (Real.log x / 10) ^ (-b) := by
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (log_cutoff hx ht) (by linarith)

lemma tail_le_exp (L κ : ℝ) (hL : 0 ≤ L) :
    Real.exp (-(L ^ κ) / 20) ≤ Real.exp (-(L ^ κ) / 50) := by
  apply Real.exp_le_exp.mpr
  have := Real.rpow_nonneg hL κ
  linarith

lemma tail_le_power_eventual (κ b : ℝ) (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, Real.exp (-(L ^ κ) / 20) ≤ L ^ (-b) := by
  have h := ((isLittleO_log_rpow_atTop hκ).const_mul_left b).def
    (by norm_num : (0 : ℝ) < 1 / 20)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hh hL
  have hL0 : 0 < L := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL0.le κ)] at hh
  conv_rhs => rw [Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  have hbound : b * Real.log L ≤ (1 / 20 : ℝ) * L ^ κ :=
    (le_abs_self _).trans hh
  nlinarith

lemma vp_le_exp_eventual (κ c : ℝ) (hκ : κ < 1 / 2) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (-c * Real.sqrt (L / 10)) ≤ Real.exp (-(L ^ κ) / 50) := by
  have hg := (tendsto_rpow_atTop (by linarith : 0 < (1 / 2 : ℝ) - κ)).eventually
    (eventually_ge_atTop (Real.sqrt 10 / (50 * c)))
  filter_upwards [hg, eventually_gt_atTop (0 : ℝ)] with L hlarge hL
  apply Real.exp_le_exp.mpr
  have hs : Real.sqrt (L / 10) = L ^ (1 / 2 : ℝ) / Real.sqrt 10 := by
    rw [Real.sqrt_div hL.le, Real.sqrt_eq_rpow]
  have hfactor : L ^ (1 / 2 : ℝ) = L ^ ((1 / 2 : ℝ) - κ) * L ^ κ := by
    rw [← Real.rpow_add hL]; congr 1; ring
  have hpow : 0 < L ^ κ := Real.rpow_pos_of_pos hL κ
  have hten : 0 < Real.sqrt (10 : ℝ) := by positivity
  have hbig := mul_le_mul_of_nonneg_right hlarge hpow.le
  rw [← hfactor] at hbig
  rw [hs]
  have hsmall : L ^ κ / 50 ≤ c * (L ^ (1 / 2 : ℝ) / Real.sqrt 10) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hten).mpr
    -- cancel the positive constants in the lower bound for the spare power
    have : Real.sqrt 10 * L ^ κ ≤ (50 * c) * L ^ (1 / 2 : ℝ) :=
      by
        have hquot : (Real.sqrt 10 * L ^ κ) / (50 * c) ≤ L ^ (1 / 2 : ℝ) := by
          convert hbig using 1 <;> ring
        have hh := (div_le_iff₀ (by positivity : 0 < 50 * c)).mp hquot
        nlinarith
    nlinarith
  linarith

end RoughRoot928

namespace RoughRoot928

lemma assembly (hD : RoughPlan.AsmD) (hE : RoughPlan.AsmE)
    (hP : ArcsMS.MuPNT) (κ cA : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (hcA : 0 < cA) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x : ℝ in atTop,
      0 < x ∧ 1 ≤ Real.log x ∧ 2 ≤ x ^ (1 / 10 : ℝ) ∧
      ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x → ∀ ε : ℝ, 0 ≤ ε →
        (∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
          |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
          |∑ n ∈ Icc 1 ⌊t⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε) →
        |Rough.Dsum x κ N| ≤ K * Real.log x * (ε + Real.exp (-(Real.log x ^ κ) / 20)) ∧
        |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
          K * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          K * Real.log x ^ 2 * (ε + Real.exp (-(Real.log x ^ κ) / 20)) := by
  obtain ⟨d, xd, hd⟩ := hD hP κ cA hκ hκ1 hcA
  obtain ⟨e, xe, he⟩ := hE hP κ cA hκ hκ1 hcA
  let K := max 1 (max d e)
  have hKd : d ≤ K := (le_max_left d e).trans (le_max_right 1 (max d e))
  have hKe : e ≤ K := (le_max_right d e).trans (le_max_right 1 (max d e))
  refine ⟨K, le_max_left _ _, ?_⟩
  filter_upwards [basic_eventual, eventually_ge_atTop xd, eventually_ge_atTop xe] with x hb hxd hxe
  refine ⟨hb.1, hb.2.1, hb.2.2, ?_⟩
  intro N hN hNx ε hε hr
  have hL : 0 ≤ Real.log x := le_trans (by norm_num) hb.2.1
  have hQ : 0 ≤ Real.log x / Rough.Zc x κ := div_nonneg hL (Real.exp_pos _).le
  have htail : 0 ≤ ε + Real.exp (-(Real.log x ^ κ) / 20) := by positivity
  constructor
  · exact (hd x hxd N hN hNx ε (fun t ht => (hr t ht).1)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKd hL) htail)
  · exact (he x hxe N hN hNx ε hr).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKe hQ) (cZ_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKe (sq_nonneg _)) htail))

end RoughRoot928

namespace RoughRoot928

lemma power_rate_scale (L b : ℝ) (hL : 0 < L) :
    (L / 10) ^ (-b) = (10 : ℝ) ^ b * L ^ (-b) := by
  rw [Real.div_rpow hL.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10) b]
  rw [div_inv_eq_mul, mul_comm]

lemma power_rate_weight (L A : ℝ) (hL : 1 ≤ L) :
    L * L ^ (-(A + 2)) ≤ L ^ (-A) ∧ L ^ 2 * L ^ (-(A + 2)) = L ^ (-A) := by
  have hL0 : 0 < L := by linarith
  constructor
  · calc
      L * L ^ (-(A + 2)) = L ^ (1 + (-(A + 2))) := by
        rw [Real.rpow_add hL0, Real.rpow_one]
      _ ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  · rw [← Real.rpow_two L, ← Real.rpow_add hL0]
    congr 1
    ring

end RoughRoot928
