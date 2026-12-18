import ArcsFoldPlan
import FoldMixing810

open Complex Real Finset MeasureTheory
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL ArcsFold.ArcsMV

namespace FoldAssembly810

lemma phase_continuous {a : ℝ} (ha : 0 < a) :
    Continuous (fun t : ℝ => (a : ℂ) ^ ((t : ℂ) * I)) := by
  simp_rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0)]
  fun_prop

lemma dpoly_continuous (N : ℕ) (a : ℕ → ℂ) : Continuous (dpoly N a) := by
  unfold dpoly
  apply continuous_finset_sum
  intro n hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  exact continuous_const.mul (phase_continuous hn0)

lemma ps_continuous (P : ℝ) (A : Finset ℕ) (v : ℕ → ℂ)
    (hA : ∀ p ∈ A, p.Prime) : Continuous (Ps P A v) := by
  unfold Ps
  apply continuous_const.mul
  apply continuous_finset_sum
  intro p hp
  exact continuous_const.mul (phase_continuous (by exact_mod_cast (hA p hp).pos))

noncomputable def bandS (X : Data) (ρ : ℕ → ℂ) (i : Fin X.K) (t : ℝ) : ℂ :=
  ((Vb X i : ℝ) : ℂ)⁻¹ * ∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((t : ℂ) * I) / (p : ℂ)

lemma bandS_continuous (X : Data) (ρ : ℕ → ℂ) (i : Fin X.K) : Continuous (bandS X ρ i) := by
  unfold bandS
  apply continuous_const.mul
  apply continuous_finset_sum
  intro p hp
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2
  exact (continuous_const.mul (phase_continuous (by exact_mod_cast hprime.pos))).div_const _

lemma norm_prod_le_factor {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (i0 : ι) : ‖∏ i, a i‖ ≤ ‖a i0‖ := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
  have hrest : ∏ i ∈ Finset.univ.erase i0, ‖a i‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i _ => ha i)
  simpa using mul_le_mul_of_nonneg_left hrest (norm_nonneg (a i0))

lemma piece_integral_bound {X : Data} {ρ : ℕ → ℂ} {i : Fin X.K} {v0 : ℝ}
    (hv0 : 0 < v0) (hv : v0 ≤ Vb X i) {J : Finset ℕ} {pv : ℕ → ℝ}
    {ps : ℕ → Finset ℕ} {w : ℕ → ℕ → ℂ}
    (hsum : ∀ τ : ℝ, (∑ p ∈ P X i, ρ p * (p : ℂ) ^ ((τ : ℂ) * I) / (p : ℂ)) =
      ∑ n ∈ J, Ps (pv n) (ps n) (w n) τ)
    {ν : Measure ℝ} {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (u : ℝ)
    (hi : ∀ n ∈ J, Integrable (fun t => ‖Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t) ν)
    {R : ℝ} (hR : ∀ n ∈ J, (∫ t, ‖Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν) ≤ R) :
    (∫ t, ‖bandS X ρ i (t + u)‖ ^ 2 * W t ∂ν) ≤ v0⁻¹ ^ 2 * (J.card : ℝ) ^ 2 * R := by
  have hV : 0 < Vb X i := hv0.trans_le hv
  have hiden : ∀ t, ‖bandS X ρ i (t + u)‖ ^ 2 * W t =
      (Vb X i)⁻¹ ^ 2 * (‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t) := by
    intro t
    simp only [bandS, hsum, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hV, mul_pow, mul_assoc]
  simp_rw [hiden]
  rw [integral_const_mul]
  have hbound := FoldMixing810.finite_sum_bound J hW hi hR
  have hnonneg : 0 ≤ (∫ t, ‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν) :=
    integral_nonneg (fun t => mul_nonneg (sq_nonneg _) (hW t))
  have hinv : (Vb X i)⁻¹ ≤ v0⁻¹ := (inv_le_inv₀ hV hv0).mpr hv
  have hinvsq := pow_le_pow_left₀ (inv_nonneg.mpr hV.le) hinv 2
  calc
    _ ≤ v0⁻¹ ^ 2 * ∫ t, ‖∑ n ∈ J, Ps (pv n) (ps n) (w n) (t + u)‖ ^ 2 * W t ∂ν :=
      mul_le_mul_of_nonneg_right hinvsq hnonneg
    _ ≤ _ := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hbound (sq_nonneg v0⁻¹)


end FoldAssembly810
