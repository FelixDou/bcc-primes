import MajFoldPlan
import APCertificate839

namespace ArcPointGate839.Sum
open ArcsFold.ArcsMJ Complex

theorem finite_mass (h : S0Split) (q B : ℕ) (hq : 1 ≤ q) :
    (∑ d ∈ (Finset.Icc 1 B).filter (fun d => ∀ p ∈ d.primeFactors, p ∣ q),
      (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2 := by
  obtain ⟨_, _, _, hfinite, hfour, hq2⟩ := h q hq
  exact ((hfinite B).trans hfour).trans hq2

theorem weighted_sum {ι : Type*} [DecidableEq ι]
    (q : ℕ) (D E : Finset ℕ) (S : ℕ → ℕ → Finset ι)
    (c Z : ℕ → ℕ → ι → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (hD : (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hE : (∑ e ∈ E, (Real.sqrt (e : ℝ))⁻¹) ≤ (q : ℝ)^2)
    (hcard : ∀ d ∈ D, ∀ e ∈ E, (S d e).card ≤ q^6)
    (hc : ∀ d ∈ D, ∀ e ∈ E, ∀ i ∈ S d e, ‖c d e i‖ ≤ 1)
    (hZ : ∀ d ∈ D, ∀ e ∈ E, ∀ i ∈ S d e,
      ‖Z d e i‖ ≤ H / Real.sqrt ((d : ℝ) * e)) :
    ‖∑ d ∈ D, ∑ e ∈ E, ∑ i ∈ S d e, c d e i * Z d e i‖ ≤ H * (q : ℝ)^10 := by
  have hw (d : ℕ) : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hz (d e : ℕ) (hd : d ∈ D) (he : e ∈ E) (i : ι) (hi : i ∈ S d e) :
      ‖c d e i * Z d e i‖ ≤ H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ := by
    calc
      _ = ‖c d e i‖ * ‖Z d e i‖ := norm_mul _ _
      _ ≤ 1 * (H / Real.sqrt ((d : ℝ) * e)) :=
        mul_le_mul (hc d hd e he i hi) (hZ d hd e he i hi) (norm_nonneg _) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg d), div_eq_mul_inv, mul_inv_rev]; ring
  have hin (d e : ℕ) (hd : d ∈ D) (he : e ∈ E) :
      ‖∑ i ∈ S d e, c d e i * Z d e i‖ ≤
        (q : ℝ)^6 * H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ := by
    calc
      _ ≤ ∑ i ∈ S d e, ‖c d e i * Z d e i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S d e, H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ :=
        Finset.sum_le_sum (fun i hi => hz d e hd he i hi)
      _ = ((S d e).card : ℝ) * (H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹) := by simp
      _ ≤ ((q : ℝ)^6) * (H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd e he)
          (mul_nonneg (mul_nonneg hH (hw d)) (hw e))
      _ = _ := by ring
  calc
    _ ≤ ∑ d ∈ D, ‖∑ e ∈ E, ∑ i ∈ S d e, c d e i * Z d e i‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ D, ∑ e ∈ E, ‖∑ i ∈ S d e, c d e i * Z d e i‖ :=
      Finset.sum_le_sum (fun d _ => norm_sum_le _ _)
    _ ≤ ∑ d ∈ D, ∑ e ∈ E,
        (q : ℝ)^6 * H * (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (e : ℝ))⁻¹ :=
      Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun e he => hin d e hd he))
    _ = (q : ℝ)^6 * H * (∑ d ∈ D, (Real.sqrt (d : ℝ))⁻¹) *
        (∑ e ∈ E, (Real.sqrt (e : ℝ))⁻¹) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ (q : ℝ)^6 * H * (q : ℝ)^2 * (q : ℝ)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hD (mul_nonneg (by positivity) hH)) hE
        (Finset.sum_nonneg (fun e _ => hw e)) (by positivity)
    _ = H * (q : ℝ)^10 := by ring

theorem exponent_budget (L A0 E : ℝ) (hL : 0 < L) :
    (L ^ (A0 + 1)) ^ (10 : ℕ) * L ^ (-(E + 13 * A0 + 10)) =
      L ^ (-(E + 3 * A0)) := by
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
  congr 1
  convert ArcPointGate839.Certificate.exponent_certificate A0 E using 1 <;> ring

theorem q_budget (L A0 E : ℝ) (q : ℕ) (hL : 0 < L)
    (hq : (q : ℝ) ≤ L ^ (A0 + 1)) :
    (q : ℝ)^10 * L ^ (-(E + 13 * A0 + 10)) ≤ L ^ (-(E + 3 * A0)) := by
  calc
    _ ≤ (L ^ (A0 + 1))^10 * L ^ (-(E + 13 * A0 + 10)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg q) hq 10) (by positivity)
    _ = _ := exponent_budget L A0 E hL

end ArcPointGate839.Sum
