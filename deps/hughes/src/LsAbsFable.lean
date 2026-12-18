import TypeIPlan

/-!
Proof of the frozen statement `TypeIPlan.LsAbsorption` (node n25, TypeI).
Fresh namespace `LsAbsFable`. The frozen plan is imported by name and nothing in it is restated.

Witnesses: C = 3 and x0 = max 2 (exp ((K0 + 10) ^ (1 / (1 - θ)))).
For x ≥ x0, with L = log x and s = L ^ θ, one gets (K0 + 10) * s ≤ L, hence 10 * s ≤ L and
(K0 + 1) * s ≤ L. Then R * √x ≤ exp (19 L / 20) ≤ exp (L - s / 2),
√(x * exp (K0 * s)) = exp ((L + K0 * s) / 2) ≤ exp (L - s / 2), and
exp (L - s / 2) ≤ x * f ^ (-1/2) because f ≤ exp s. So the left side is at most
3 * x * f ^ (-1/2) + x * R⁻¹ ≤ 3 * x * (R⁻¹ + f ^ (-1/2)).
-/

namespace LsAbsFable

/-- The real-variable core, with L standing for log x and s for (log x) ^ θ. -/
theorem core (k L s f R x : ℝ) (hxpos : 0 < x) (hxL : Real.log x = L)
    (h10 : 10 * s ≤ L) (hk : (k + 1) * s ≤ L) (hf1 : 1 ≤ f) (hfcap : f ≤ Real.exp s)
    (hR1 : 1 ≤ R) (hRcap : R ≤ x ^ (9 / 20 : ℝ)) :
    R * Real.sqrt x + Real.sqrt (x * Real.exp (k * s)) +
      x * f ^ (-(1 / 2 : ℝ)) + x * R⁻¹ ≤
        3 * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) := by
  have hfpos : 0 < f := lt_of_lt_of_le one_pos hf1
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hxexp : x = Real.exp L := by rw [← hxL, Real.exp_log hxpos]
  -- the third term dominates exp (L - s / 2)
  have hU : Real.exp (L - s / 2) ≤ x * f ^ (-(1 / 2 : ℝ)) := by
    have h1 : (Real.exp s) ^ (-(1 / 2 : ℝ)) ≤ f ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hfpos hfcap (by norm_num)
    have h2 : (Real.exp s) ^ (-(1 / 2 : ℝ)) = Real.exp (-(s / 2)) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h3 : Real.exp (L - s / 2) = x * Real.exp (-(s / 2)) := by
      rw [hxexp, ← Real.exp_add, sub_eq_add_neg]
    rw [h3, ← h2]
    exact mul_le_mul_of_nonneg_left h1 hxpos.le
  -- the first term
  have hsqrt : Real.sqrt x = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos, hxL]; congr 1; ring
  have hT1 : R * Real.sqrt x ≤ Real.exp (L - s / 2) := by
    have h1 : R * Real.sqrt x ≤ x ^ (9 / 20 : ℝ) * Real.sqrt x :=
      mul_le_mul_of_nonneg_right hRcap (Real.sqrt_nonneg _)
    have h2 : x ^ (9 / 20 : ℝ) * Real.sqrt x = Real.exp (L * (9 / 20) + L / 2) := by
      rw [hsqrt, Real.rpow_def_of_pos hxpos, hxL, Real.exp_add]
    have h3 : Real.exp (L * (9 / 20) + L / 2) ≤ Real.exp (L - s / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  -- the second term
  have hT2 : Real.sqrt (x * Real.exp (k * s)) ≤ Real.exp (L - s / 2) := by
    have h1 : x * Real.exp (k * s) = Real.exp ((L + k * s) / 2) ^ 2 := by
      rw [hxexp, ← Real.exp_add, sq, ← Real.exp_add]; congr 1; ring
    rw [h1, Real.sqrt_sq (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith)
  have hV : 0 ≤ x * R⁻¹ := mul_nonneg hxpos.le (inv_nonneg.mpr hRpos.le)
  have hgoal : 3 * x * (R⁻¹ + f ^ (-(1 / 2 : ℝ))) =
      3 * (x * R⁻¹) + 3 * (x * f ^ (-(1 / 2 : ℝ))) := by ring
  rw [hgoal]
  linarith

/-- `TypeIPlan.LsAbsorption`, with C = 3 and x0 = max 2 (exp ((K0 + 10) ^ (1 / (1 - θ)))). -/
theorem lsAbsorption : TypeIPlan.LsAbsorption := by
  intro K0 θ hK0 hθ0 hθ1
  have hA : (0 : ℝ) < (K0 : ℝ) + 10 := by positivity
  have h1θ : 0 < 1 - θ := by linarith
  refine ⟨3, max 2 (Real.exp (((K0 : ℝ) + 10) ^ (1 / (1 - θ)))), by norm_num,
    le_max_left _ _, ?_⟩
  intro x hx f R hf1 hfcap hR1 hRcap
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp (((K0 : ℝ) + 10) ^ (1 / (1 - θ))) ≤ x :=
    le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hL0pos : 0 < ((K0 : ℝ) + 10) ^ (1 / (1 - θ)) := Real.rpow_pos_of_pos hA _
  have hLge : ((K0 : ℝ) + 10) ^ (1 / (1 - θ)) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hxe
    rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log x := lt_of_lt_of_le hL0pos hLge
  have hs0 : 0 ≤ Real.log x ^ θ := Real.rpow_nonneg hLpos.le _
  have hpow : (K0 : ℝ) + 10 ≤ Real.log x ^ (1 - θ) := by
    have h := Real.rpow_le_rpow hL0pos.le hLge h1θ.le
    rwa [← Real.rpow_mul hA.le, one_div, inv_mul_cancel₀ h1θ.ne', Real.rpow_one] at h
  have hsplit : Real.log x ^ θ * Real.log x ^ (1 - θ) = Real.log x := by
    rw [← Real.rpow_add hLpos]
    have h : θ + (1 - θ) = 1 := by ring
    rw [h, Real.rpow_one]
  have hkey : ((K0 : ℝ) + 10) * Real.log x ^ θ ≤ Real.log x := by
    calc ((K0 : ℝ) + 10) * Real.log x ^ θ
        ≤ Real.log x ^ (1 - θ) * Real.log x ^ θ := mul_le_mul_of_nonneg_right hpow hs0
      _ = Real.log x := by rw [mul_comm]; exact hsplit
  have hK0r : (0 : ℝ) ≤ (K0 : ℝ) := Nat.cast_nonneg K0
  have hKs : 0 ≤ (K0 : ℝ) * Real.log x ^ θ := mul_nonneg hK0r hs0
  have h10 : 10 * Real.log x ^ θ ≤ Real.log x := by nlinarith
  have hk1 : ((K0 : ℝ) + 1) * Real.log x ^ θ ≤ Real.log x := by nlinarith
  exact core (K0 : ℝ) (Real.log x) (Real.log x ^ θ) f R x hxpos rfl h10 hk1 hf1 hfcap
    hR1 hRcap

end LsAbsFable
