import RootA

open Filter Topology Asymptotics

namespace RootAProof

theorem A_holds : EngineRoot.A := by
  intro K0 κ θ A0 E0 Cflat Cmain hK0 hκ hθ hbud hE0 hA0 hKE hC
  have hq0 : 0 < θ + 2 * κ := by linarith
  have ha : 0 < 1 - (θ + 2 * κ) := by linarith
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have ev1 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  have ev2 : ∀ᶠ L : ℝ in atTop, 2 ≤ L ^ (1 - (θ + 2 * κ)) :=
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2
  have ev3 : ∀ᶠ L : ℝ in atTop, 3 * |Cmain| * L ^ (-(1 / 2 : ℝ)) < 1 := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1 / 2 by norm_num)).const_mul (3 * |Cmain|)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have ev4 : ∀ᶠ L : ℝ in atTop,
      ‖Real.log L‖ ≤ (1 / (16000 * E0)) * ‖L ^ (1 - (θ + 2 * κ))‖ :=
    (isLittleO_log_rpow_atTop ha).bound (div_pos one_pos (mul_pos (by norm_num) hE0))
  have ev : ∀ᶠ L : ℝ in atTop, ∀ (J R : ℕ) (f : ℝ), J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
      L ^ Cflat ≤ f →
      1 ≤ R ∧ (R : ℝ) ≤ L ^ (1 : ℝ) ∧ (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ 1 ∧
      L ^ (4 * (1 : ℝ) * K0 + 1) ≤ f ∧
      Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
        L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) ≤ L ^ (-E0) ∧
      Real.exp L ^ (-(1 / 4000 : ℝ)) ≤ L ^ (-(2 * (R : ℝ) * E0)) := by
    filter_upwards [ev1, ev2, ev3, ev4] with L hL1 hL2 hL3 hL4
    intro J R f hJ hR hf
    have hLpos : 0 < L := by linarith
    have hL0 : 0 ≤ L := hLpos.le
    -- bounds on R
    have hRpos : 0 < R := by rw [hR]; exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hLpos _)
    have hRle : (R : ℝ) ≤ L ^ (θ + 2 * κ) + 1 := by
      rw [hR]; exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hL0 _)).le
    have hLq1 : 1 ≤ L ^ (θ + 2 * κ) := Real.one_le_rpow hL1 hq0.le
    have hR2 : (R : ℝ) ≤ 2 * L ^ (θ + 2 * κ) := by linarith
    have hqq : L ^ (θ + 2 * κ) * L ^ (1 - (θ + 2 * κ)) = L := by
      rw [← Real.rpow_add hLpos, show θ + 2 * κ + (1 - (θ + 2 * κ)) = 1 by ring, Real.rpow_one]
    have h2Lq : 2 * L ^ (θ + 2 * κ) ≤ L := by
      calc 2 * L ^ (θ + 2 * κ) ≤ L ^ (1 - (θ + 2 * κ)) * L ^ (θ + 2 * κ) :=
            mul_le_mul_of_nonneg_right hL2 (Real.rpow_nonneg hL0 _)
        _ = L := by rw [mul_comm]; exact hqq
    have hRL : (R : ℝ) ≤ L := le_trans hR2 h2Lq
    -- bounds on J
    have hJ1 : L ^ κ ≤ (J : ℝ) + 1 := by rw [hJ]; exact (Nat.lt_floor_add_one _).le
    have hJpow : L ^ (κ * K0) ≤ ((J : ℝ) + 1) ^ K0 := by
      rw [Real.rpow_mul hL0, Real.rpow_natCast]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hL0 _) hJ1 K0
    have hLK : 0 < L ^ (κ * K0) := Real.rpow_pos_of_pos hLpos _
    have hJpos : 0 < ((J : ℝ) + 1) ^ K0 := by positivity
    -- the product R (J+1)^(-K0)
    have hprod : (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ L ^ (-2 * E0 - 1) := by
      calc (R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹ ≤ L * (L ^ (κ * K0))⁻¹ :=
            mul_le_mul hRL (inv_anti₀ hLK hJpow) (inv_nonneg.mpr hJpos.le) hL0
        _ = L ^ (1 - κ * K0) := by
            rw [Real.rpow_sub hLpos, Real.rpow_one, div_eq_mul_inv]
        _ ≤ L ^ (-2 * E0 - 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hprod1 : L ^ (-2 * E0 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    have hfpos : 0 < f := lt_of_lt_of_le (Real.rpow_pos_of_pos hLpos _) hf
    refine ⟨by omega, by rw [Real.rpow_one]; exact hRL, le_trans hprod hprod1, ?_, ?_, ?_⟩
    · -- L^(4K0+1) ≤ f
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)) hf
    · -- the bracket of eq:main
      have hT1 : L ^ (θ - A0) ≤ L ^ (-E0 - 1 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hT2 : Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) ≤ L ^ (-E0 - 1 / 2) := by
        calc Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) ≤ Real.sqrt (L ^ (-2 * E0 - 1)) :=
              Real.sqrt_le_sqrt hprod
          _ = L ^ (-E0 - 1 / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
              congr 1
              ring
      have hT3 : L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) ≤ L ^ (-E0 - 1 / 2) := by
        calc L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))
            ≤ L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * (L ^ Cflat) ^ (-(1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hLpos _) hf (by norm_num))
                (Real.rpow_nonneg hL0 _)
          _ = L ^ ((1 : ℝ) * K0 + 3 * A0 + 1 + Cflat * (-(1 / 20 : ℝ))) := by
              rw [← Real.rpow_mul hL0, ← Real.rpow_add hLpos]
          _ ≤ L ^ (-E0 - 1 / 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      have hS0 : 0 ≤ L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
          L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)) := by positivity
      have hsplit : L ^ (-E0 - 1 / 2) = L ^ (-E0) * L ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hLpos]
        congr 1
      have hE : 0 ≤ L ^ (-E0) := Real.rpow_nonneg hL0 _
      calc Cmain * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
            L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ)))
          ≤ |Cmain| * (L ^ (θ - A0) + Real.sqrt ((R : ℝ) * (((J : ℝ) + 1) ^ K0)⁻¹) +
            L ^ ((1 : ℝ) * K0 + 3 * A0 + 1) * f ^ (-(1 / 20 : ℝ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hS0
        _ ≤ |Cmain| * (3 * L ^ (-E0 - 1 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = L ^ (-E0) * (3 * |Cmain| * L ^ (-(1 / 2 : ℝ))) := by rw [hsplit]; ring
        _ ≤ L ^ (-E0) * 1 := mul_le_mul_of_nonneg_left hL3.le hE
        _ = L ^ (-E0) := mul_one _
    · -- exp(L)^(-1/4000) ≤ L^(-2 R E0)
      have hlog0 : 0 ≤ Real.log L := Real.log_nonneg hL1
      have hlog : Real.log L ≤ (1 / (16000 * E0)) * L ^ (1 - (θ + 2 * κ)) := by
        have h := hL4
        rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg (Real.rpow_nonneg hL0 _)] at h
        exact h
      rw [← Real.exp_mul, Real.rpow_def_of_pos hLpos, Real.exp_le_exp]
      have hE0' : E0 ≠ 0 := hE0.ne'
      have key : Real.log L * (2 * (R : ℝ) * E0) ≤ L / 4000 := by
        calc Real.log L * (2 * (R : ℝ) * E0) ≤ Real.log L * (2 * (2 * L ^ (θ + 2 * κ)) * E0) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) hE0.le) hlog0
          _ = 4 * E0 * L ^ (θ + 2 * κ) * Real.log L := by ring
          _ ≤ 4 * E0 * L ^ (θ + 2 * κ) * ((1 / (16000 * E0)) * L ^ (1 - (θ + 2 * κ))) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = (L ^ (θ + 2 * κ) * L ^ (1 - (θ + 2 * κ))) / 4000 := by
              field_simp
              ring
          _ = L / 4000 := by rw [hqq]
      linarith [key]
  exact eventually_atTop.mp ev

end RootAProof
