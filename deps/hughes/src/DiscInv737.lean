import MsInvLParts

/-!
unit. Proof of the frozen `ArcsMSInvL.DiscInv` (node n64, the paper line 861, n35 sections 6-7)
from the frozen `ArcsMSInvL.LogBranch` (n67) and `ArcsMSInvL.BCcentre` (n69), which are hypotheses
here, in that order. `g` is a log branch of `f` on `ball c R'`, `a = Re g(c) = log |f c|`,
`M = log U - a + 1 > 0`. Borel-Carathéodory for `g - g c` on `ball c R` gives `|g z - g c| ≤ 2M`
for `|z - c| ≤ R/2`, so `Re g z ≥ 3a - 2 log U - 2` and
`|1/f z| = exp(-Re g z) ≤ e^2 U^2 exp(-a)^3 ≤ 8 U^2 Z^3`.
-/

namespace ArcsMSInvLDisc737

open Complex Metric

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [h2]
  nlinarith

theorem discInv_of (hLB : ArcsMSInvL.LogBranch) (hBC : ArcsMSInvL.BCcentre) :
    ArcsMSInvL.DiscInv := by
  intro f c R R' U Z hR hRR' hf hne hU hZ z hz
  have hcR' : c ∈ ball c R' := mem_ball_self (hR.trans hRR')
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  have hfc : f c ≠ 0 := hne c hcR'
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hUpos : 0 < U := hfcpos.trans_le (hU c hcR)
  obtain ⟨g, hg, hexp⟩ := hLB f c R' hf hne
  have hnorm : ∀ w ∈ ball c R', ‖f w‖ = Real.exp (g w).re := by
    intro w hw
    rw [← hexp w hw, Complex.norm_exp]
  have hball : ball c R ⊆ ball c R' := ball_subset_ball hRR'.le
  -- `Re g ≤ log U` on the closed disc of radius `R` (where it is inside `ball c R'`)
  have hreU : ∀ w ∈ ball c R, (g w).re ≤ Real.log U := by
    intro w hw
    have h1 : Real.exp (g w).re ≤ U := by
      rw [← hnorm w (hball hw)]
      exact hU w (ball_subset_closedBall hw)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  set a := (g c).re with ha_def
  have ha : Real.exp a = ‖f c‖ := (hnorm c hcR').symm
  have haU : a ≤ Real.log U := hreU c (mem_ball_self hR)
  set M := Real.log U - a + 1 with hM_def
  have hM : 0 < M := by linarith
  have hdiff : DifferentiableOn ℂ (fun w => g w - g c) (ball c R) :=
    (hg.mono hball).sub_const (g c)
  have hreM : ∀ w ∈ ball c R, ((fun w => g w - g c) w).re ≤ M := by
    intro w hw
    simp only [Complex.sub_re]
    linarith [hreU w hw]
  have hzR : z ∈ ball c R := closedBall_subset_ball (by linarith) hz
  have hBCz := hBC (fun w => g w - g c) c R M hR hM hdiff hreM (by simp) z hzR
  have hdz : ‖z - c‖ ≤ R / 2 := by
    rw [← dist_eq_norm]
    exact hz
  have hfac : 2 * M * ‖z - c‖ / (R - ‖z - c‖) ≤ 2 * M := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (z - c)]
  have hgz : ‖g z - g c‖ ≤ 2 * M := hBCz.trans hfac
  have hre : a - 2 * M ≤ (g z).re := by
    have h1 := Complex.abs_re_le_norm (g z - g c)
    rw [Complex.sub_re] at h1
    have h2 := neg_abs_le ((g z).re - (g c).re)
    linarith
  have hfz : ‖(f z)⁻¹‖ = Real.exp (-(g z).re) := by
    rw [norm_inv, hnorm z (hball hzR), Real.exp_neg]
  have hZ' : Real.exp (-a) ≤ Z := by
    rw [Real.exp_neg, ha, ← norm_inv]
    exact hZ
  have hea : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  rw [hfz]
  calc Real.exp (-(g z).re) ≤ Real.exp (2 * M - a) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 2 * U ^ 2 * Real.exp (-a) ^ 3 := by
        have e1 : 2 * M - a = 2 + (((2 : ℕ) : ℝ) * Real.log U + ((3 : ℕ) : ℝ) * (-a)) := by
          rw [hM_def]; push_cast; ring
        rw [e1, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hUpos]
        ring
    _ ≤ 8 * U ^ 2 * Z ^ 3 := by
        have he2 := exp_two_le_eight
        gcongr

end ArcsMSInvLDisc737
