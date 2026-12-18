import MuCauchy927
namespace MuCauchy927
open Finset MeasureTheory
open scoped Topology

lemma pow_exp_bound (k : ℕ) {d s : ℝ} (hd : 0 < d) (hs : 0 ≤ s) :
    s ^ k * Real.exp (-d * s) ≤ (k.factorial : ℝ) / d ^ k := by
  have h := Real.pow_div_factorial_le_exp (d * s) (mul_nonneg hd.le hs) k
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * s)).le
  have he : Real.exp (d * s) * Real.exp (-d * s) = 1 := by
    rw [← Real.exp_add, show d * s + -d * s = 0 by ring, Real.exp_zero]
  rw [he] at h'
  have hf : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  apply (le_div_iff₀ (pow_pos hd k)).2
  calc
    s ^ k * Real.exp (-d * s) * d ^ k =
        ((d * s) ^ k / (k.factorial : ℝ) * Real.exp (-d * s)) * (k.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hf, mul_pow]
      ring
    _ ≤ 1 * (k.factorial : ℝ) := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _)
    _ = _ := one_mul _

noncomputable def VF (d x : ℝ) : ℝ := Real.exp (-d * Real.sqrt (Real.log x))
noncomputable def Vp (d x : ℝ) : ℝ := d / (2 * Real.sqrt (Real.log x)) * VF d x / x

lemma VF_deriv {d u : ℝ} (hu : 2 ≤ u) : HasDerivAt (VF d) (-Vp d u) u := by
  have hu0 : 0 < u := by linarith
  have hL : 0 < Real.log u := Real.log_pos (by linarith)
  have hd := (((Real.hasDerivAt_log hu0.ne').sqrt hL.ne').const_mul (-d)).exp
  convert hd using 1
  · rfl
  · dsimp [VF, Vp]
    ring

lemma Vp_cont (d : ℝ) {t T : ℝ} (ht : 2 ≤ t) : ContinuousOn (Vp d) (Set.Icc t T) := by
  intro u hu
  have hu0 : 0 < u := by linarith [hu.1]
  have hL : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
  have hs : 0 < Real.sqrt (Real.log u) := Real.sqrt_pos.2 hL
  have hlog := Real.continuousAt_log hu0.ne'
  have hsqrt := Real.continuous_sqrt.continuousAt.comp hlog
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun x : ℝ => (d / (2 * Real.sqrt (Real.log x))) *
    Real.exp (-d * Real.sqrt (Real.log x)) / x) u
  have he : ContinuousAt (fun x : ℝ => Real.exp (-d * Real.sqrt (Real.log x))) u :=
    Real.continuous_exp.continuousAt.comp
      ((continuousAt_const : ContinuousAt (fun _ : ℝ => -d) u).mul hsqrt)
  exact (((continuousAt_const : ContinuousAt (fun _ : ℝ => d) u).div
    (continuousAt_const.mul hsqrt)
    (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hs.ne')).mul he).div continuousAt_id hu0.ne'

lemma vp_scalar {d L : ℝ} (hd : 0 < d) (hL : 0 < L) :
    (1 + L) * Real.exp (-(2 * d) * Real.sqrt L) ≤
      (1 + 2 / d ^ 2) * Real.exp (-d * Real.sqrt L) ∧
    (1 + L) * Real.exp (-(2 * d) * Real.sqrt L) ≤
      ((2 / d) * (1 / d + 6 / d ^ 3)) *
        (d / (2 * Real.sqrt L) * Real.exp (-d * Real.sqrt L)) := by
  let s := Real.sqrt L
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = L := Real.sq_sqrt hL.le
  have h0 : Real.exp (-d * s) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd.le) hs)
  have h1 : s * Real.exp (-d * s) ≤ 1 / d := by
    simpa using pow_exp_bound 1 hd hs
  have h2 : s ^ 2 * Real.exp (-d * s) ≤ 2 / d ^ 2 := by
    simpa using pow_exp_bound 2 hd hs
  have h3 : s ^ 3 * Real.exp (-d * s) ≤ 6 / d ^ 3 := by
    simpa [Nat.factorial] using pow_exp_bound 3 hd hs
  have he : Real.exp (-(2 * d) * s) = Real.exp (-d * s) * Real.exp (-d * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change (1 + L) * Real.exp (-(2 * d) * s) ≤
      (1 + 2 / d ^ 2) * Real.exp (-d * s) ∧
    (1 + L) * Real.exp (-(2 * d) * s) ≤
      ((2 / d) * (1 / d + 6 / d ^ 3)) * (d / (2 * s) * Real.exp (-d * s))
  constructor
  · rw [he]
    have h := add_le_add h0 h2
    rw [← hs2]
    convert mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * s)).le using 1 <;> ring
  · have hspos : 0 < s := Real.sqrt_pos.2 hL
    have h := add_le_add h1 h3
    have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-d * s)).le
    have heq : ((2 / d) * (1 / d + 6 / d ^ 3)) *
        (d / (2 * s) * Real.exp (-d * s)) =
        ((1 / d + 6 / d ^ 3) * Real.exp (-d * s)) / s := by
      field_simp <;> ring
    rw [heq]
    apply (le_div_iff₀ hspos).2
    rw [he, ← hs2]
    convert hmul using 1 <;> ring

theorem vp_weights (hV : Rough.MuVP) :
    ∃ d C : ℝ, 0 < d ∧ ∀ t T : ℝ, 2 ≤ t → t ≤ T → ∀ j : Bool,
      |(∑ n ∈ Icc 1 ⌊T⌋₊, w j n * mu n) -
        ∑ n ∈ Icc 1 ⌊t⌋₊, w j n * mu n| ≤ C * VF d t := by
  obtain ⟨c, C, hc, hC⟩ := hV
  let d := c / 2
  let D := max C 0
  let k0 : ℝ := 1 + 2 / d ^ 2
  let k1 : ℝ := (2 / d) * (1 / d + 6 / d ^ 3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 ≤ D := le_max_right _ _
  have hk0 : 0 ≤ k0 := by dsimp [k0]; positivity
  have hk1 : 0 ≤ k1 := by dsimp [k1]; positivity
  have hc_eq : c = 2 * d := by dsimp [d]; ring
  rw [hc_eq] at hC
  refine ⟨d, 2 * (D * (k0 + k1)), hd, ?_⟩
  intro t T ht htT j
  apply rate_weights (D := D) (r := fun u => Real.exp (-(2 * d) * Real.sqrt (Real.log u)))
    (p := Vp d) (hF := fun u hu => VF_deriv hu) (hp := fun t T ht => Vp_cont d ht) ?_ ?_ ?_ ht htT j
  · intro u hu
    have hu0 : 0 ≤ u := by linarith
    exact (hC u hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) hu0) (Real.exp_pos _).le)
  · intro u hu
    have hL : 0 < Real.log u := Real.log_pos (by linarith)
    have hs := (vp_scalar hd hL).1
    have hF0 : 0 ≤ VF d u := (Real.exp_pos _).le
    calc
      D * (1 + Real.log u) * Real.exp (-(2 * d) * Real.sqrt (Real.log u)) ≤
          D * (k0 * VF d u) := by
        simpa only [VF, k0, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * VF d u := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hk1) hD) hF0
  · intro u hu
    have hu0 : 0 < u := by linarith
    have hL : 0 < Real.log u := Real.log_pos (by linarith)
    have hs := (vp_scalar hd hL).2
    have hq0 : 0 ≤ d / (2 * Real.sqrt (Real.log u)) * VF d u := by
      dsimp [VF]
      positivity
    calc
      D * (1 + Real.log u) * Real.exp (-(2 * d) * Real.sqrt (Real.log u)) ≤
          D * (k1 * (d / (2 * Real.sqrt (Real.log u)) * VF d u)) := by
        simpa only [k1, VF, mul_assoc] using mul_le_mul_of_nonneg_left hs hD
      _ ≤ (D * (k0 + k1)) * (d / (2 * Real.sqrt (Real.log u)) * VF d u) := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hk0) hD) hq0
      _ = (D * (k0 + k1)) * Vp d u * u := by
        dsimp [Vp]
        field_simp

end MuCauchy927
