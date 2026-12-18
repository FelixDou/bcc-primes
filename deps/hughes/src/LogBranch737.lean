import MsInvLParts

/-!
unit. Proof of the frozen `ArcsMSInvL.LogBranch` (node n67, the paper line 861):
a holomorphic logarithm on an open disc where `f` is holomorphic and non-zero.
`f'/f` is holomorphic on the disc, so it has a primitive `h` there (Mathlib's
`DifferentiableOn.isExactOn_ball`), normalised by `h c = log (f c)`; then
`exp (-h) * f` has derivative `0` on the (open, preconnected) disc, so it is constant, equal to `1`.
-/

namespace ArcsMSInvLLog737

open Complex Metric

theorem logBranch : ArcsMSInvL.LogBranch := by
  intro f c R hf hne
  by_cases hR : 0 < R
  swap
  · -- the disc is empty
    have hE : ball c R = ∅ := ball_eq_empty.mpr (not_lt.mp hR)
    refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [hE]; exact differentiableOn_empty
    · intro z hz; rw [hE] at hz; exact absurd hz (Set.notMem_empty z)
  have hopen : IsOpen (ball c R) := isOpen_ball
  have hcmem : c ∈ ball c R := mem_ball_self hR
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c R) :=
    (hf.deriv hopen).div hf hne
  obtain ⟨h, hhc, hh⟩ := hq.isExactOn_ball.with_val_at c (Complex.log (f c))
  have hdh : DifferentiableOn ℂ h (ball c R) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  refine ⟨h, hdh, ?_⟩
  -- φ = exp (-h) * f has zero derivative on the disc
  have hφ : ∀ z ∈ ball c R, HasDerivAt (fun w => Complex.exp (-h w) * f w) 0 z := by
    intro z hz
    have h1 : HasDerivAt (fun w => Complex.exp (-h w))
        (Complex.exp (-h z) * (-(deriv f z / f z))) z := (hh z hz).neg.cexp
    have h2 : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have h3 := h1.mul h2
    convert h3 using 1
    field_simp [hne z hz]
    ring
  have hφd : DifferentiableOn ℂ (fun w => Complex.exp (-h w) * f w) (ball c R) :=
    fun z hz => (hφ z hz).differentiableAt.differentiableWithinAt
  have hφ0 : Set.EqOn (deriv (fun w => Complex.exp (-h w) * f w)) 0 (ball c R) :=
    fun z hz => (hφ z hz).deriv
  intro z hz
  have hconst := hopen.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hφd hφ0 hz hcmem
  have hc1 : Complex.exp (-h c) * f c = 1 := by
    rw [hhc, Complex.exp_neg, Complex.exp_log (hne c hcmem)]
    exact inv_mul_cancel₀ (hne c hcmem)
  rw [hc1, Complex.exp_neg] at hconst
  -- (exp (h z))⁻¹ * f z = 1
  have hez : Complex.exp (h z) ≠ 0 := Complex.exp_ne_zero _
  field_simp at hconst
  exact hconst.symm

end ArcsMSInvLLog737
