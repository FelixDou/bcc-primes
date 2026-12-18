import Cof2T3
import NoShiuPlan

/-!
# NSShort1191: `NoShiuPlan.ShortRange` from `NoShiuPlan.WXTau` and `Cof2T3.T3Tau` (local build only)

New (no earlier file). `W_X(bn+ν) ≤ τ(bn+ν)` for `n > Y ≥ x > |ν|`, then the closed elementary short-interval
bound `Cof2T3.T3Tau` (Cofactor2, T3Tau1099) at `𝔞 = b`, and `Y ≤ c_Y x ≤ x^2`. Uses exactly WXTau, T3Tau.
-/

namespace NSShort1191

open Finset

theorem shortRange_of (hW : NoShiuPlan.WXTau) (hT : Cof2T3.T3Tau) : NoShiuPlan.ShortRange := by
  intro b ν cY hb hcY
  obtain ⟨C, Y0, hC⟩ := hT b ν hb
  refine ⟨max C 0 * Real.sqrt cY * (2 : ℝ) ^ (15 / 2 : ℝ),
    max (max Y0 (|(ν : ℝ)| + 1)) (max cY (Real.exp 1)), ?_⟩
  intro x hx c θ Cflat X hc hBand Y H hxY hYc hH0 hHY
  have hx' := hx
  rw [max_le_iff, max_le_iff, max_le_iff] at hx'
  obtain ⟨⟨hY0x, hνx⟩, hcYx, hex⟩ := hx'
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx1 : 1 ≤ x := le_trans he1 hex
  have hxpos : 0 < x := by linarith
  have hYpos : 0 < Y := by linarith
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hsum := hC Y H (le_trans hY0x hxY) hH0 hHY
  -- termwise: `W_X(bn+ν) ≤ τ(bn+ν)`, as `bn + ν > 0`
  have hterm : ∀ n ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊,
      ((n.divisors.card : ℕ) : ℝ) * CofPlan.WX X ((b : ℤ) * (n : ℤ) + ν) ≤
        ((n.divisors.card : ℕ) : ℝ) *
          (((((b : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) := by
    intro n hn
    have hn1 := (Finset.mem_Ioc.1 hn).1
    have hnY : Y < (n : ℝ) := by
      have := Nat.lt_floor_add_one Y
      have h2 : ((⌊Y⌋₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h3 : -(ν : ℝ) ≤ |(ν : ℝ)| := neg_le_abs _
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h4 : (n : ℝ) ≤ (b : ℝ) * (n : ℝ) := by nlinarith
    have hposR : (0 : ℝ) < (b : ℝ) * (n : ℝ) + (ν : ℝ) := by linarith
    have hpos : 0 < (b : ℤ) * (n : ℤ) + ν := by exact_mod_cast hposR
    exact mul_le_mul_of_nonneg_left (hW c θ Cflat x X hc hBand _ hpos) (Nat.cast_nonneg _)
  -- the scale change `Y ≤ c_Y x`, `log Y ≤ 2 log x`
  have hLY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hLx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hLY : Real.log Y ≤ 2 * Real.log x := by
    have h1 : Real.log Y ≤ Real.log (cY * x) := Real.log_le_log hYpos hYc
    have h2 : Real.log (cY * x) = Real.log cY + Real.log x :=
      Real.log_mul (by positivity) (by positivity)
    have h3 : Real.log cY ≤ Real.log x := Real.log_le_log (by linarith) hcYx
    linarith
  have hpowL : Real.log Y ^ (15 / 2 : ℝ) ≤ (2 : ℝ) ^ (15 / 2 : ℝ) * Real.log x ^ (15 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hLx0]
    exact Real.rpow_le_rpow hLY0 hLY (by norm_num)
  have hsq : Real.sqrt ((H + 1) * Y) ≤ Real.sqrt cY * Real.sqrt ((H + 1) * x) := by
    rw [← Real.sqrt_mul (by linarith)]
    apply Real.sqrt_le_sqrt
    have : (H + 1) * Y ≤ (H + 1) * (cY * x) := mul_le_mul_of_nonneg_left hYc (by linarith)
    linarith
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hsqY : 0 ≤ Real.sqrt ((H + 1) * Y) := Real.sqrt_nonneg _
  have hLYp : 0 ≤ Real.log Y ^ (15 / 2 : ℝ) := Real.rpow_nonneg hLY0 _
  calc _ ≤ ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊, ((n.divisors.card : ℕ) : ℝ) *
          (((((b : ℤ) * (n : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) := Finset.sum_le_sum hterm
    _ ≤ C * Real.sqrt ((H + 1) * Y) * Real.log Y ^ (15 / 2 : ℝ) := hsum
    _ ≤ max C 0 * Real.sqrt ((H + 1) * Y) * Real.log Y ^ (15 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0) hsqY) hLYp
    _ ≤ max C 0 * (Real.sqrt cY * Real.sqrt ((H + 1) * x)) *
          ((2 : ℝ) ^ (15 / 2 : ℝ) * Real.log x ^ (15 / 2 : ℝ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsq hC0) hpowL hLYp
        exact mul_nonneg hC0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

end NSShort1191
