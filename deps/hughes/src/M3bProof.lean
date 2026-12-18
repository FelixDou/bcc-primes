import M3Bounds
open Filter Topology
namespace M3Proof

/-- Exact floor/ceiling expressions, estimated by a single real power. -/
theorem sqrt_ratio (L : ℝ) (hL : 4 ≤ L) (K : ℕ) :
    Real.sqrt ((⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ) *
      ((((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K)⁻¹) ≤
        L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) := by
  have hLp : 0 < L := by linarith
  have hp : 0 < L ^ ((0.01 : ℝ) * K) := Real.rpow_pos_of_pos hLp _
  have hd : 0 < (((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K := by positivity
  have hi : ((((⌊L ^ (0.01 : ℝ)⌋₊ : ℕ) : ℝ) + 1) ^ K)⁻¹ ≤
      (L ^ ((0.01 : ℝ) * K))⁻¹ := (inv_le_inv₀ hd hp).2 (floor_power L hLp.le K)
  have hprod := mul_le_mul (ceil_bounds L hL).2 hi (by positivity)
    (Real.rpow_nonneg hLp.le (1 / 2 : ℝ))
  have hpowers : L ^ (1 / 2 : ℝ) * (L ^ ((0.01 : ℝ) * K))⁻¹ =
      L ^ ((1 / 2 : ℝ) - (0.01 : ℝ) * K) := by
    simp only [Real.rpow_sub hLp, div_eq_mul_inv]
  rw [hpowers] at hprod
  calc
    Real.sqrt _ ≤ Real.sqrt (L ^ ((1 / 2 : ℝ) - (0.01 : ℝ) * K)) := Real.sqrt_le_sqrt hprod
    _ = L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLp.le]
      congr 1
      ring

/-- A positive root bound can be raised back to the original nonnegative scalar. -/
theorem recover_norm (L G : ℝ) (hL : 0 < L) (R : ℕ) (hR : 1 ≤ R) (M : ℂ)
    (hM : ‖M‖ ^ ((1 : ℝ) / (2 * R)) ≤ L ^ (-G)) :
    ‖M‖ ≤ L ^ (-(2 * (R : ℝ) * G)) := by
  have hRp : (0 : ℝ) < 2 * (R : ℝ) := by exact_mod_cast (show 0 < 2 * R by omega)
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg M) _ ) hM hRp.le
  rw [← Real.rpow_mul (norm_nonneg M), one_div_mul_cancel hRp.ne', Real.rpow_one,
    ← Real.rpow_mul hL.le] at h
  convert h using 1 <;> congr 1 <;> ring

/-- M3(b), with one common eventual threshold chosen before L,f,J,R,M. -/
theorem part_b : MainM3.M3b := by
  intro G A0 K hG hA0 hK Cmain hCmain
  let e1 : ℝ := G + (1 / 5 : ℝ) - A0
  let e2 : ℝ := G + (1 / 4 : ℝ) - (K : ℝ) / 200
  let q : ℝ := G + (1 / 2 : ℝ) * K + 3 * A0 + 1
  have he1 : e1 < 0 := by dsimp [e1]; linarith
  have he2 : e2 < 0 := by dsimp [e2]; linarith
  have ht1 : Tendsto (fun L : ℝ => L ^ e1) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr he1)
  have ht2 : Tendsto (fun L : ℝ => L ^ e2) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr he2)
  have ht3 := stretched_exp q (1 / 20 : ℝ) (by norm_num)
  have ht : Tendsto (fun L : ℝ => Cmain * (L ^ e1 + L ^ e2 +
      L ^ q * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)))) atTop (𝓝 0) := by
    convert ((ht1.add ht2).add ht3).const_mul Cmain using 1 <;> simp
  have hev := (tendsto_order.1 ht).2 1 (by norm_num)
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 hev
  refine ⟨max L2 4, ?_⟩
  intro L hL f J R hf hJ hR M hM
  subst f J R
  have hL4 : 4 ≤ L := (le_max_right _ _).trans hL
  have hLp : 0 < L := by linarith
  have hnorm := (hL2 L ((le_max_left _ _).trans hL)).le
  have hsqrt := sqrt_ratio L hL4 K
  have hfexp : (Real.exp (L ^ (1 / 10 : ℝ))) ^ (-(1 / 20 : ℝ)) =
      Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [hfexp] at hM
  have hM' : ‖M‖ ^ ((1 : ℝ) / (2 * (⌈L ^ (1 / 2 : ℝ) / 2⌉₊ : ℝ))) ≤
      Cmain * (L ^ ((1 / 5 : ℝ) - A0) + L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) +
        L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) *
          Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by
    exact hM.trans (mul_le_mul_of_nonneg_left (by linarith) hCmain.le)
  have hscaled : L ^ G * (Cmain * (L ^ ((1 / 5 : ℝ) - A0) +
      L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) +
      L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) *
        Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ)))) ≤ 1 := by
    have heq1 : G + ((1 / 5 : ℝ) - A0) = e1 := by dsimp [e1]; ring
    have heq2 : G + ((1 / 4 : ℝ) - (K : ℝ) / 200) = e2 := by dsimp [e2]; ring
    have heq3 : G + ((1 / 2 : ℝ) * K + 3 * A0 + 1) = q := by dsimp [q]; ring
    calc
      _ = Cmain * ((L ^ G * L ^ ((1 / 5 : ℝ) - A0)) +
          (L ^ G * L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200)) +
          (L ^ G * L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1)) *
            Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by ring
      _ = Cmain * (L ^ e1 + L ^ e2 +
          L ^ q * Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp, ← Real.rpow_add hLp,
          heq1, heq2, heq3]
      _ ≤ 1 := hnorm
  have hbound : Cmain * (L ^ ((1 / 5 : ℝ) - A0) +
      L ^ ((1 / 4 : ℝ) - (K : ℝ) / 200) +
      L ^ ((1 / 2 : ℝ) * K + 3 * A0 + 1) *
        Real.exp (-(1 / 20 : ℝ) * L ^ (1 / 10 : ℝ))) ≤ L ^ (-G) := by
    rw [Real.rpow_neg hLp.le]
    have h := mul_le_mul_of_nonneg_left hscaled
      (inv_nonneg.mpr (Real.rpow_pos_of_pos hLp G).le)
    simpa only [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hLp G).ne',
      one_mul, mul_one] using h
  exact recover_norm L G hLp _ (ceil_bounds L hL4).1 M (hM'.trans hbound)
end M3Proof
