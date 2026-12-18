import Cof2VrB

/-!
# VrF1106Aux: shared lemmas for the proofs of `Cof2Vr.VrW1aPt`, `Cof2Vr.VrW2Pt`, `Cof2Vr.VrW1modPt`

Cofactor2, Fresh namespace `VrF1106`. Helper lemmas only, no statements of record.
* `logpow_le_Z`: eventually `(log x)^B ≤ exp((log x)^{1-κ})`, every real `B`, `κ < 1`;
* `Vr_smul`: `TypeI.Vr` is linear in the weight (scalar multiples);
* `cZ_nonneg`, `cZ_mono`: `Rough.cZ` is nonnegative and monotone;
* `g_one_le`, `T_nonneg`, `b_nonneg`, `one_le_log`: elementary facts.
-/

namespace VrF1106

open Filter Asymptotics Finset Cof2Plan

/-- Eventually `(log x)^B ≤ exp((log x)^{1-κ})`, for every real `B` and every `κ < 1`. -/
theorem logpow_le_Z (B κ : ℝ) (hκ : κ < 1) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → Real.log x ^ B ≤ Real.exp (Real.log x ^ (1 - κ)) := by
  have hs : 0 < 1 - κ := by linarith
  have hB1 : 0 < |B| + 1 := by positivity
  have hc : (0:ℝ) < 1 / (|B| + 1) := by positivity
  have h1 := (isLittleO_log_rpow_atTop hs).bound hc
  have h2 : ∀ᶠ u : ℝ in atTop, u ^ B ≤ Real.exp (u ^ (1 - κ)) := by
    filter_upwards [h1, eventually_ge_atTop (1:ℝ)] with u hu hu1
    have hu0 : 0 < u := by linarith
    have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
    have hpow0 : 0 ≤ u ^ (1 - κ) := Real.rpow_nonneg hu0.le _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg hpow0] at hu
    rw [Real.rpow_def_of_pos hu0]
    apply Real.exp_le_exp.mpr
    have hB : Real.log u * B ≤ Real.log u * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hlog0
    have h3 : Real.log u * |B| ≤ (1 / (|B| + 1) * u ^ (1 - κ)) * |B| :=
      mul_le_mul_of_nonneg_right hu (abs_nonneg B)
    have h5 : 1 / (|B| + 1) * |B| ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one hB1]; linarith
    have h4 : (1 / (|B| + 1) * u ^ (1 - κ)) * |B| ≤ u ^ (1 - κ) := by
      calc (1 / (|B| + 1) * u ^ (1 - κ)) * |B| = (1 / (|B| + 1) * |B|) * u ^ (1 - κ) := by ring
        _ ≤ 1 * u ^ (1 - κ) := mul_le_mul_of_nonneg_right h5 hpow0
        _ = u ^ (1 - κ) := one_mul _
    linarith
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1 (Real.tendsto_log_atTop.eventually h2)
  exact ⟨x0, hx0⟩

/-- `TypeI.Vr` commutes with real scalar multiples of the weight. -/
theorem Vr_smul (Q : ℕ) (c : ℝ) (f : ℕ → ℝ) (r N : ℕ) :
    TypeI.Vr Q (fun y => ((c * f y : ℝ) : ℂ)) r N = (c : ℂ) * TypeI.Vr Q (fun y => ((f y : ℝ) : ℂ)) r N := by
  unfold TypeI.Vr
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  push_cast
  ring

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem cZ_mono {w Z : ℝ} (h : w ≤ Z) : Rough.cZ w ≤ Rough.cZ Z := by
  unfold Rough.cZ
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono h)⟩, hp.2⟩
  · intro p hp
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    apply div_nonneg <;> linarith
  · intro p hp _
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
    rw [le_div_iff₀ (by linarith)]
    linarith

theorem g_one_le (N : ℕ) : 1 ≤ ∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ)) := by
  apply Finset.one_le_prod₀
  intro p _
  have : (0:ℝ) ≤ 3 / (p:ℝ) := by positivity
  linarith

theorem T_nonneg (w : ℝ) (N : ℕ) :
    0 ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ) := by
  apply Finset.sum_nonneg
  intro p _
  positivity

theorem b_nonneg (r : ℕ) : 0 ≤ (r.divisors.card : ℝ) / (r.totient : ℝ) := by positivity

theorem one_le_log {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

theorem le_log_of_exp_le {x a : ℝ} (hx : Real.exp a ≤ x) : a ≤ Real.log x := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

end VrF1106
