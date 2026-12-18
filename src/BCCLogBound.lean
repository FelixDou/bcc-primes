import BCCCircles
import BCCGrowth

/-!
# A uniform logarithmic bound from a zero-free half-plane

Only the *statement* of the nonvanishing theorem is imported at this stage.
The inner and outer bounds for a normalized analytic logarithm are constant
and O(log X) respectively. Three circles gives O(√log X) in the middle.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace BCC.Growth

open Complex Metric

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {t X : ℝ}

lemma away (ht : χ ≠ 1 ∨ 3 ≤ |t|) {s : ℂ} (hs : s ∈ ball (center t) (7/5)) :
    χ ≠ 1 ∨ s ≠ 1 := by
  rcases (geometry ht hs).2.1 with h | h
  · exact .inl h
  · exact .inr fun he => by norm_num [he] at h

lemma inner {s : ℂ} (hs : s ∈ ball (center t) (19/20)) :
    ‖χ.LFunction s‖ ≤ 21 := by
  rw [mem_ball, dist_eq_norm] at hs
  have h := (abs_lt.mp ((abs_re_le_norm _).trans_lt hs)).1
  rw [sub_re,center_re] at h
  apply (right χ (by linarith : 1 < s.re)).trans
  have hu : 1/(s.re-1) ≤ 20 := by rw [div_le_iff₀ (by linarith : 0 < s.re-1)]; linarith
  linarith

lemma outer (hx : 100 ≤ X) (hq : (q:ℝ) ≤ X) (ht : χ ≠ 1 ∨ 3 ≤ |t|)
    (htx : |t| ≤ 2*X) {s : ℂ} (hs : s ∈ ball (center t) (7/5)) :
    ‖χ.LFunction s‖ ≤ X^3 := by
  obtain ⟨hr,hi,hn⟩ := geometry ht hs
  have hx0 : 0 ≤ X := by linarith
  refine (crude χ hr.le hi).trans ?_
  calc
    _ ≤ X * X^2 := by
      apply mul_le_mul hq _ (by positivity) hx0
      nlinarith
    _ = _ := by ring

/-- Local analytic branch, centered at 2+it for the norm bound. -/
theorem log_bound (hGRH : DirichletLNonvanishingRightOfHalf)
    (hx : 100 ≤ X) (hl : 1 ≤ Real.log X) (hq : (q:ℝ) ≤ X)
    (ht : χ ≠ 1 ∨ 3 ≤ |t|) (htx : |t| ≤ 2*X) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (center t) (7/5)) ∧
      (∀ s ∈ ball (center t) (7/5), Complex.exp (g s) = χ.LFunction s) ∧
      ∀ s : ℂ, ‖s-center t‖ ≤ 11/10 →
        ‖g s - g (center t)‖ ≤ 2000 * Real.sqrt (Real.log X) := by
  let c := center t
  have hdiff : DifferentiableOn ℂ χ.LFunction (ball c (7/5)) :=
    fun s hs => (χ.differentiableAt_LFunction s (away ht hs).symm).differentiableWithinAt
  have hne : ∀ s ∈ ball c (7/5), χ.LFunction s ≠ 0 :=
    fun s hs => hGRH q χ s (geometry ht hs).1 (away ht hs)
  obtain ⟨g,hg,he⟩ := ArcsMSInvLLog737.logBranch _ _ _ hdiff hne
  refine ⟨g,hg,he,?_⟩
  let f (s : ℂ) := g s - g c
  have hf : DifferentiableOn ℂ f (ball c (7/5)) := hg.sub_const _
  have hfc : f c = 0 := sub_self _
  have hc : c ∈ ball c (7/5) := mem_ball_self (by norm_num)
  have hinv : ‖(χ.LFunction c)⁻¹‖ ≤ 2 := by
    have h := (FarRight740.main q χ c (by rw [show c = center t by rfl, center_re]; norm_num)).2
    norm_num [c,center_re] at h ⊢
    exact h
  have hre (s : ℂ) (hs : s ∈ ball c (7/5)) :
      Real.exp (f s).re ≤ ‖χ.LFunction s‖ * 2 := by
    rw [← Complex.norm_exp, show f s = g s - g c by rfl, Complex.exp_sub, he _ hs, he _ hc,
      div_eq_mul_inv, norm_mul]
    exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
  have hsub : ball c (19/20) ⊆ ball c (7/5) := ball_subset_ball (by norm_num)
  have hre1 (s : ℂ) (hs : s ∈ ball c (19/20)) : (f s).re ≤ 42 := by
    have h1 := hre s (hsub hs)
    have h2 := inner (χ := χ) (t := t) hs
    linarith [Real.add_one_le_exp (f s).re]
  have hre2 (s : ℂ) (hs : s ∈ ball c (7/5)) : (f s).re ≤ 4 * Real.log X := by
    apply Real.exp_le_exp.mp
    rw [show 4 * Real.log X = Real.log (X^4) by rw [Real.log_pow]; norm_num]
    rw [Real.exp_log (pow_pos (by linarith : 0 < X) _)]
    apply (hre s hs).trans
    calc
      _ ≤ X^3 * X := mul_le_mul (outer hx hq ht htx hs) (by linarith)
        (by norm_num) (by positivity)
      _ = _ := by ring
  have hi (z : ℂ) (hz : ‖z-c‖ ≤ 9/10) : ‖f z‖ ≤ 2000 := by
    have hm : z ∈ ball c (19/20) := by rw [mem_ball, dist_eq_norm]; linarith
    have h := ArcsMSInvLBC737.bcCentre f c (19/20) 42 (by norm_num) (by norm_num)
      (hf.mono hsub) hre1 hfc z hm
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 19/20-‖z-c‖)]
    linarith
  have ho (z : ℂ) (hz : ‖z-c‖ ≤ 27/20) : ‖f z‖ ≤ 2000 * Real.log X := by
    have hm : z ∈ ball c (7/5) := by rw [mem_ball, dist_eq_norm]; linarith
    have h := ArcsMSInvLBC737.bcCentre f c (7/5) (4 * Real.log X) (by norm_num) (by linarith)
      hf hre2 hfc z hm
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 7/5-‖z-c‖)]
    nlinarith [mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ Real.log X)]
  intro s hs
  have hh := Circles.midpoint f c hf (by norm_num : (0:ℝ) ≤ 2000)
    (by linarith : (2000:ℝ) ≤ 2000 * Real.log X) hi ho s hs
  change ‖f s‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Real.log X)]
  exact hh.trans_eq (by ring)

end BCC.Growth

