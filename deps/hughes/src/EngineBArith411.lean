import EngineBParts

/-!
Proof of the frozen helper `EngineBParts.Arithmetic` (node n66), stated in
`EngineBParts.lean` (sha256 f5bc97fe...f696a2). Nothing here restates a frozen definition.

Witnesses for conjunct 2 (chosen after K0, κ, Cflat, cY, before L, J, w0, Y):
 L0 = exp (30 K0)
 Cbad = 2 * 2^K0 * exp (log cY / 2) + 200 * 2^K0 (exp (log cY / 2) = sqrt cY for cY > 0)
-/

namespace EngineBArith411

/-- Conjunct 1: `N^2 ≤ exp (2w/5)`, `2/5 - 3/4 = -7/20`, and `w0 ≤ w`. -/
theorem conj1 : ∀ w0 w N : ℝ, 0 ≤ N → w0 ≤ w → N ≤ Real.exp (w / 5) →
    200 * N ^ 2 * Real.exp (-3 * w / 4) ≤ 200 * Real.exp (-(7 / 20 : ℝ) * w0) := by
  intro w0 w N hN hw hNe
  have h1 : N ^ 2 ≤ Real.exp (w / 5) ^ 2 := pow_le_pow_left₀ hN hNe 2
  have h2 : Real.exp (w / 5) ^ 2 * Real.exp (-3 * w / 4) ≤ Real.exp (-(7 / 20 : ℝ) * w0) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h3 : N ^ 2 * Real.exp (-3 * w / 4) ≤ Real.exp (w / 5) ^ 2 * Real.exp (-3 * w / 4) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  calc 200 * N ^ 2 * Real.exp (-3 * w / 4) = 200 * (N ^ 2 * Real.exp (-3 * w / 4)) := by ring
    _ ≤ 200 * Real.exp (-(7 / 20 : ℝ) * w0) :=
      mul_le_mul_of_nonneg_left (h3.trans h2) (by norm_num)

/-- Conjunct 2, with the explicit witnesses above. -/
theorem conj2 : ∀ (K0 : ℕ), 1 ≤ K0 → ∀ κ Cflat cY : ℝ,
    0 < κ → 30 * κ * (K0 : ℝ) + 1 ≤ Cflat → 0 < cY →
    ∃ Cbad L0 : ℝ, 0 ≤ Cbad ∧ Real.exp (30 * (K0 : ℝ)) ≤ L0 ∧
      ∀ L : ℝ, L0 ≤ L → ∀ (J : ℕ) (w0 Y : ℝ),
        Cflat * Real.log L ≤ w0 → (J : ℝ) ≤ L ^ κ →
        1 ≤ Y → Real.exp w0 ≤ cY * Y →
        2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) +
          200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0) ≤
          Cbad * (Real.exp w0) ^ (-(1 / 3 : ℝ)) := by
  intro K0 hK0 κ Cflat cY hκ hC hcY
  refine ⟨2 * 2 ^ K0 * Real.exp (Real.log cY / 2) + 200 * 2 ^ K0, Real.exp (30 * (K0 : ℝ)),
    by positivity, le_refl _, ?_⟩
  intro L hL J w0 Y hw0 hJ hY hYc
  have hK0r : (1 : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hK0
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlogL : 30 * (K0 : ℝ) ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have hlogL0 : 0 ≤ Real.log L := by linarith
  have hCpos : 0 ≤ Cflat := by nlinarith
  have hw0 : 0 ≤ w0 := le_trans (mul_nonneg hCpos hlogL0) hw0
  -- κ K0 log L ≤ w0 / 30, from (30 κ K0 + 1) log L ≤ Cflat log L ≤ w0 and log L ≥ 0
  have hexp : (K0 : ℝ) * (Real.log L * κ) ≤ w0 / 30 := by
    have h1 : (30 * κ * (K0 : ℝ) + 1) * Real.log L ≤ Cflat * Real.log L :=
      mul_le_mul_of_nonneg_right hC hlogL0
    nlinarith
  -- L ^ κ in exponential form, and J + 1 ≤ 2 L ^ κ
  have hLk : L ^ κ = Real.exp (Real.log L * κ) := Real.rpow_def_of_pos hLpos κ
  have hLk1 : 1 ≤ L ^ κ := by
    rw [hLk]; exact Real.one_le_exp (mul_nonneg hlogL0 hκ.le)
  have hJ1 : ((J + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (Real.log L * κ) := by
    rw [← hLk]; push_cast; linarith
  have hJK : ((J + 1 : ℕ) : ℝ) ^ K0 ≤ 2 ^ K0 * Real.exp (w0 / 30) := by
    calc ((J + 1 : ℕ) : ℝ) ^ K0 ≤ (2 * Real.exp (Real.log L * κ)) ^ K0 :=
          pow_le_pow_left₀ (by positivity) hJ1 K0
      _ = 2 ^ K0 * Real.exp ((K0 : ℝ) * (Real.log L * κ)) := by
          rw [mul_pow, Real.exp_nat_mul]
      _ ≤ 2 ^ K0 * Real.exp (w0 / 30) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
  -- Y ^ (-1/2) ≤ sqrt cY * exp (-w0/2), in exponential form
  have hYpos : 0 < Y := by linarith
  have hlogY : w0 - Real.log cY ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos w0) hYc
    rw [Real.log_exp, Real.log_mul hcY.ne' hYpos.ne'] at h
    linarith
  have hYr : Y ^ (-(1 / 2 : ℝ)) ≤ Real.exp ((Real.log cY - w0) / 2) := by
    rw [Real.rpow_def_of_pos hYpos]
    apply Real.exp_le_exp.mpr
    linarith
  -- the right side: (exp w0) ^ (-1/3) = exp (-w0/3)
  have hR : (Real.exp w0) ^ (-(1 / 3 : ℝ)) = Real.exp (w0 * (-(1 / 3 : ℝ))) := by
    rw [← Real.exp_mul]
  rw [hR]
  have hT1 : 2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) ≤
      2 * 2 ^ K0 * Real.exp (Real.log cY / 2) * Real.exp (w0 * (-(1 / 3 : ℝ))) := by
    calc 2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ))
        ≤ 2 * (2 ^ K0 * Real.exp (w0 / 30)) * Real.exp ((Real.log cY - w0) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJK (by norm_num)) hYr
            (Real.rpow_pos_of_pos hYpos _).le (by positivity)
      _ = 2 * 2 ^ K0 * Real.exp (w0 / 30 + (Real.log cY - w0) / 2) := by
          rw [Real.exp_add]; ring
      _ ≤ 2 * 2 ^ K0 * Real.exp (Real.log cY / 2 + w0 * (-(1 / 3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          linarith
      _ = 2 * 2 ^ K0 * Real.exp (Real.log cY / 2) * Real.exp (w0 * (-(1 / 3 : ℝ))) := by
          rw [Real.exp_add]; ring
  have hT2 : 200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0) ≤
      200 * 2 ^ K0 * Real.exp (w0 * (-(1 / 3 : ℝ))) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith
  calc 2 * ((J + 1 : ℕ) : ℝ) ^ K0 * Y ^ (-(1 / 2 : ℝ)) +
        200 * (2 : ℝ) ^ K0 * Real.exp (-(7 / 20 : ℝ) * w0)
      ≤ 2 * 2 ^ K0 * Real.exp (Real.log cY / 2) * Real.exp (w0 * (-(1 / 3 : ℝ))) +
        200 * 2 ^ K0 * Real.exp (w0 * (-(1 / 3 : ℝ))) := add_le_add hT1 hT2
    _ = (2 * 2 ^ K0 * Real.exp (Real.log cY / 2) + 200 * 2 ^ K0) *
        Real.exp (w0 * (-(1 / 3 : ℝ))) := by ring

/-- The frozen helper, exactly as stated. -/
theorem arithmetic : EngineBParts.Arithmetic := ⟨conj1, conj2⟩

end EngineBArith411
