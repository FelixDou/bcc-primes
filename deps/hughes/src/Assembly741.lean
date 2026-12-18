import MsInvLParts
namespace Assembly741
open ArcsMS ArcsMSCore ArcsMSInvL Complex

theorem assembly : InvLAssembly := by
  intro hZF hUL hFR hDI hP hK hF A hA
  obtain ⟨C1, C, X0, hX08, hP⟩ := hP A hA
  refine ⟨C1, C, X0, ?_⟩
  intro X hX q hq0 χ hq δ hδ σ τ hσ hτlo hτhi
  change δ = dlt q X at hδ
  subst δ
  have hX8 : 8 ≤ X := le_trans hX08 hX
  obtain ⟨hdpos, hdsmall, hbig, hsmall⟩ := hP X hX q NeZero.one_le hq
  let c : ℂ := ((1 + dlt q X / 4 : ℝ) : ℂ) + (τ : ℂ) * I
  let w : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hcre : c.re = 1 + dlt q X / 4 := by simp [c]
  have hcim : c.im = τ := by simp [c]
  have hwre : w.re = σ := by simp [w]
  have hwim : w.im = τ := by simp [w]
  have hrecip : ∀ v : ℝ, 1 + dlt q X / 4 ≤ v →
      1 / (v - 1) ≤ 4 / dlt q X := by
    intro v hv
    have hp : 0 < dlt q X / 4 := by positivity
    calc
      1 / (v - 1) ≤ 1 / (dlt q X / 4) :=
        one_div_le_one_div_of_le hp (by linarith)
      _ = 4 / dlt q X := by ring
  by_cases hright : 1 + dlt q X / 4 ≤ σ
  · have hs : 1 < w.re := by rw [hwre]; linarith
    obtain ⟨hne, hb⟩ := hFR q χ w hs
    refine ⟨hne, le_trans hb ?_⟩
    exact le_trans (by rw [hwre]; linarith [hrecip σ hright]) hsmall
  · have hgeo : ∀ z : ℂ, ‖z - c‖ ≤ 5 * dlt q X / 4 →
        1 - dlt q X ≤ z.re ∧ 10 ≤ |z.im| ∧ |z.im| ≤ 3 * X := by
      intro z hz
      have hr : |z.re - (1 + dlt q X / 4)| ≤ 5 * dlt q X / 4 := by
        simpa only [sub_re, hcre] using (abs_re_le_norm (z - c)).trans hz
      have hi : |z.im - τ| ≤ 5 * dlt q X / 4 := by
        simpa only [sub_im, hcim] using (abs_im_le_norm (z - c)).trans hz
      have ha := abs_le.mp ((abs_abs_sub_abs_le_abs_sub z.im τ).trans hi)
      have hr' := abs_le.mp hr
      exact ⟨by linarith, by linarith, by linarith⟩
    have hgeoOpen : ∀ z ∈ Metric.ball c (5 * dlt q X / 4),
        1 - dlt q X ≤ z.re ∧ 10 ≤ |z.im| ∧ |z.im| ≤ 3 * X := by
      intro z hz
      exact hgeo z (le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz))
    have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ)
        (Metric.ball c (5 * dlt q X / 4)) := by
      intro z hz
      have hzi := (hgeoOpen z hz).2.1
      have hne : z ≠ 1 := by
        intro he
        subst z
        norm_num at hzi
      exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hne)).differentiableWithinAt
    have hnz : ∀ z ∈ Metric.ball c (5 * dlt q X / 4),
        DirichletCharacter.LFunction χ z ≠ 0 := by
      intro z hz
      obtain ⟨hr, hlo, hhi⟩ := hgeoOpen z hz
      exact hZF hK X q χ z hr hlo hhi
    have hupper : ∀ z ∈ Metric.closedBall c (dlt q X),
        ‖DirichletCharacter.LFunction χ z‖ ≤ 400 * Hq q X := by
      intro z hz
      have hn : ‖z - c‖ ≤ dlt q X := by
        simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
      obtain ⟨hr, hlo, hhi⟩ := hgeo z (by linarith)
      exact hUL hF X hX8 q χ z hr hlo hhi
    have hcenter : ‖(DirichletCharacter.LFunction χ c)⁻¹‖ ≤ 1 + 4 / dlt q X := by
      have hcr : 1 < c.re := by rw [hcre]; linarith
      have hb := (hFR q χ c hcr).2
      exact le_trans hb (by rw [hcre]; linarith [hrecip (1 + dlt q X / 4) le_rfl])
    have hmem : w ∈ Metric.closedBall c (dlt q X / 2) := by
      have he : w - c = ((σ - (1 + dlt q X / 4) : ℝ) : ℂ) := by
        dsimp [w, c]
        push_cast
        ring
      rw [Metric.mem_closedBall, dist_eq_norm, he, Complex.norm_real, Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> linarith
    have hbound := hDI (DirichletCharacter.LFunction χ) c (dlt q X)
      (5 * dlt q X / 4) (400 * Hq q X) (1 + 4 / dlt q X)
      hdpos (by linarith) hdiff hnz hupper hcenter w hmem
    have hne : DirichletCharacter.LFunction χ w ≠ 0 := by
      apply hZF hK X q χ w
      · rw [hwre]; linarith
      · rw [hwim]; linarith
      · rw [hwim]; linarith
    exact ⟨hne, hbound.trans hbig⟩

end Assembly741
