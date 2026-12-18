import Mathlib

namespace SparseArith667
open Filter
open scoped Topology

theorem pow_ratio_limit (t : ℝ) (ht : t < 1) :
    Tendsto (fun L : ℝ => L ^ t / L) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show 0 < 1 - t by linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [show -(1 - t) = t - 1 by ring, Real.rpow_sub_one hL.ne']

theorem eventual_budget (A B t C d : ℝ) (hA : 0 < A) (ht : t < 1) (hC : 0 < C) :
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
      2 ≤ L ∧ 2 ≤ Real.log L ∧
      L + B * Real.log L + d ≤ 2 * L ∧
      Real.log 3 + L ^ t ≤ (2 * A + 2) * L / C ∧
      ((2 * A + 1) * B + 2 * C) * Real.log L +
        ((2 * A + 1) * d + C * Real.log 420) +
        4 * Real.log 2 * L / Real.log L + C * L ^ t ≤ L := by
  have hl : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hc (c : ℝ) : Tendsto (fun L : ℝ => c / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hi : Tendsto (fun L : ℝ => (4 * Real.log 2) / Real.log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hp := pow_ratio_limit t ht
  have hU : Tendsto (fun L : ℝ => B * (Real.log L / L) + d / L) atTop (𝓝 0) := by
    simpa using (hl.const_mul B).add (hc d)
  have hS : Tendsto (fun L : ℝ => Real.log 3 / L + L ^ t / L) atTop (𝓝 0) := by
    simpa using (hc (Real.log 3)).add hp
  have hE : Tendsto (fun L : ℝ =>
      (((2 * A + 1) * B + 2 * C) * (Real.log L / L) +
        ((2 * A + 1) * d + C * Real.log 420) / L) +
        (4 * Real.log 2) / Real.log L + C * (L ^ t / L)) atTop (𝓝 0) := by
    simpa using (((hl.const_mul _).add (hc _)).add hi).add (hp.const_mul C)
  have hspos : 0 < (2 * A + 2) / C := div_pos (by linarith) hC
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    hU.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hS.eventually_lt_const hspos,
    hE.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with L hL hell hu hs he
  have hLp : 0 < L := by linarith
  have hellp : 0 < Real.log L := by linarith
  refine ⟨hL, hell, ?_, ?_, ?_⟩
  · have hu' := (mul_le_mul_of_nonneg_right hu.le hLp.le)
    have hid : (B * (Real.log L / L) + d / L) * L = B * Real.log L + d := by
      field_simp
    rw [hid, one_mul] at hu'
    linarith
  · have hs' := mul_le_mul_of_nonneg_right hs.le hLp.le
    have hid : (Real.log 3 / L + L ^ t / L) * L = Real.log 3 + L ^ t := by
      field_simp
    rw [hid] at hs'
    convert hs' using 1 <;> ring
  · have he' := mul_le_mul_of_nonneg_right he.le hLp.le
    have hid :
        ((((2 * A + 1) * B + 2 * C) * (Real.log L / L) +
          ((2 * A + 1) * d + C * Real.log 420) / L) +
          (4 * Real.log 2) / Real.log L + C * (L ^ t / L)) * L =
        ((2 * A + 1) * B + 2 * C) * Real.log L +
          ((2 * A + 1) * d + C * Real.log 420) +
          4 * Real.log 2 * L / Real.log L + C * L ^ t := by
      field_simp
      <;> ring
    simpa only [hid, one_mul] using he'

end SparseArith667
