import Cof2VrB

/-!
# CZ1109: `Cof2VrB.CZPoly` from `Cof2VrB.InvTotient`

Cofactor2, Fresh namespace `CZ1109`.
* `|Esum x κ N| ≤ ∑_{d ≤ U} log U / φ(d) ≤ (L/5) e (1 + L/5) ≤ e L²` for `x ≥ e`, every `N`;
* `cZ(Z) ≤ |Esum 1| + |Esum 1 - cZ(Z)|`, with `RoughABody` at `cA = 1`, `A = 1`, `N = 1`, and eventually
 `|C1| L / Z ≤ 1/2` (from `L² ≤ Z` eventually and `L ≥ 2|C1| + 1`), so `cZ(Z) ≤ 2 e L² + 2 |C1|`.
-/

namespace CZ1109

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

theorem cZ_nonneg (w : ℝ) : 0 ≤ Rough.cZ w := by
  unfold Rough.cZ
  apply Finset.prod_nonneg
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.1 hp).2.two_le
  apply div_nonneg <;> linarith

theorem le_log_of_exp_le {x a : ℝ} (hx : Real.exp a ≤ x) : a ≤ Real.log x := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have := Real.log_le_log h0 hx
  rwa [Real.log_exp] at this

theorem abs_RZ_le (Z : ℝ) (d : ℕ) : |ArcsMS.RZ Z d| ≤ 1 := by
  unfold ArcsMS.RZ
  split_ifs <;> simp

/-- `|Esum x κ N| ≤ e L²` for `x ≥ e`, every `κ` and every `N`. -/
theorem abs_Esum_le (hI : Cof2VrB.InvTotient) (κ : ℝ) {x : ℝ} (hx : Real.exp 1 ≤ x) (N : ℕ) :
    |Rough.Esum x κ N| ≤ Real.exp 1 * Real.log x ^ 2 := by
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := le_log_of_exp_le hx
  unfold Rough.Esum
  set U : ℝ := x ^ (1 / 5 : ℝ) with hU
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hlogU : Real.log U = (1/5) * Real.log x := by rw [hU, Real.log_rpow hx0]
  have hlogU0 : 0 ≤ Real.log U := Real.log_nonneg hU1
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
      |ArcsMS.RZ (Rough.Zc x κ) d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ)|
        ≤ Real.log U * (1 / (d.totient : ℝ)) := by
    intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd.1.1
    have hdU : (d:ℝ) ≤ U := (Nat.le_floor_iff (by linarith)).1 hd.1.2
    have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg hd1
    have hlogd : Real.log d ≤ Real.log U := Real.log_le_log (by linarith) hdU
    have hmu : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hphi : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
    rw [abs_div, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg hlogd0, mul_one_div]
    apply div_le_div_of_nonneg_right _ hphi.le
    calc |ArcsMS.RZ (Rough.Zc x κ) d| * |((ArithmeticFunction.moebius d : ℤ) : ℝ)| * Real.log d
        ≤ 1 * 1 * Real.log U := by
          apply mul_le_mul (mul_le_mul (abs_RZ_le _ _) hmu (abs_nonneg _) zero_le_one) hlogd hlogd0
            (by norm_num)
      _ = Real.log U := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N), (1 / (d.totient : ℝ)) ≤
      ∑ d ∈ Icc 1 ⌊U⌋₊, (1 : ℝ) / (d.totient : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have h4 := hI U hU1
  rw [hlogU] at h4 ⊢
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc 1 / 5 * Real.log x * ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N), (1 / (d.totient : ℝ))
      ≤ 1 / 5 * Real.log x * (Real.exp 1 * (1 + 1 / 5 * Real.log x)) := by
        apply mul_le_mul_of_nonneg_left (h3.trans h4)
        positivity
    _ ≤ Real.exp 1 * Real.log x ^ 2 := by
        have ha : 0 ≤ Real.exp 1 * Real.log x * (Real.log x - 1) :=
          mul_nonneg (mul_nonneg he.le (by linarith)) (by linarith)
        have hb : 0 ≤ Real.exp 1 * Real.log x := mul_nonneg he.le (by linarith)
        nlinarith

theorem czPoly (hI : Cof2VrB.InvTotient) : Cof2VrB.CZPoly := by
  intro hR κ hκ hκ1
  obtain ⟨C1, x1, hC1⟩ := hR κ 1 1 hκ hκ1 one_pos one_pos
  obtain ⟨x2, hx2⟩ := logpow_le_Z 2 κ hκ1
  set K : ℝ := |C1| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  refine ⟨2 * Real.exp 1 + 2 * K, max (max (Real.exp 1) x1) (max x2 (Real.exp (2 * K + 1))),
    by positivity, ?_⟩
  intro x hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx1 : x1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxx2 : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxK : Real.exp (2 * K + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hxe
  have hL : 1 ≤ Real.log x := le_log_of_exp_le hxe
  have hLK : 2 * K + 1 ≤ Real.log x := le_log_of_exp_le hxK
  have hL2 : Real.log x ^ (2:ℝ) = Real.log x ^ 2 := Real.rpow_two _
  rw [hL2]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hE : ∀ N : ℕ, |Rough.Esum x κ N| ≤ Real.exp 1 * Real.log x ^ 2 :=
    fun N => abs_Esum_le hI κ hxe N
  have hL20 : 1 ≤ Real.log x ^ 2 := by nlinarith
  refine ⟨?_, fun N _ => (hE N).trans (by nlinarith)⟩
  have hN := (hC1 x hxx1 1 le_rfl (by rw [Nat.cast_one, one_mul]; exact hx1)).2
  have hZ : Real.log x ^ (2:ℝ) ≤ Rough.Zc x κ := hx2 x hxx2
  rw [hL2] at hZ
  set Z := Rough.Zc x κ with hZdef
  set c := Rough.cZ Z with hcdef
  have hc0 : 0 ≤ c := cZ_nonneg Z
  have hZpos : 0 < Z := Real.exp_pos _
  have hA : C1 * (Real.log x / Z) * c ≤ K * (Real.log x / Z) * c := by
    have h0 : 0 ≤ Real.log x / Z * c := mul_nonneg (div_nonneg (by linarith) hZpos.le) hc0
    calc C1 * (Real.log x / Z) * c = C1 * (Real.log x / Z * c) := by ring
      _ ≤ K * (Real.log x / Z * c) := mul_le_mul_of_nonneg_right (le_abs_self C1) h0
      _ = K * (Real.log x / Z) * c := by ring
  have hLinv : Real.log x ^ (-1:ℝ) = (Real.log x)⁻¹ := Real.rpow_neg_one _
  have hB : C1 * Real.log x ^ (-1:ℝ) ≤ K := by
    rw [hLinv]
    have h1 : 0 < (Real.log x)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (Real.log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
    calc C1 * (Real.log x)⁻¹ ≤ K * (Real.log x)⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C1) h1.le
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left h2 hK0
      _ = K := mul_one K
  have hKL : 2 * K * Real.log x ≤ Z := by nlinarith
  have hC : K * (Real.log x / Z) * c ≤ c / 2 := by
    rw [show K * (Real.log x / Z) * c = (K * Real.log x * c) / Z by ring, div_le_iff₀ hZpos]
    nlinarith [mul_le_mul_of_nonneg_left hKL hc0]
  have h1 : c ≤ |Rough.Esum x κ 1| + |Rough.Esum x κ 1 - c| := by
    have := abs_sub_abs_le_abs_sub c (Rough.Esum x κ 1)
    rw [abs_of_nonneg hc0, abs_sub_comm] at this
    linarith
  have hE1 := hE 1
  nlinarith

end CZ1109
