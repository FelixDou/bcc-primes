import TailShell802

/-!
unit. The abstract tail of (eq:arcint), the paper line 1066 (n41 section 6; n53 L18-L23).
For continuous `Q1, Q2`, a jointly continuous `F` at the decay bound of order `j = 2r`, a unimodular phase,
and an interval bound of length `P D` for `t ↦ |Q1 t| |Q2 (s - t)|`, uniform in `s`:
the full integrand and its tail (strict OR, `Rc = D L`) are integrable on `ℝ × ℝ`, and the tail is at most
`CF L^(-r) (2 B S(r)) (2 D S(r))`. Half of the decay pays for convergence, half for the saving `L^(-r)`.
-/

namespace ArcIntTail802

open MeasureTheory

theorem iter_eq_prod' (f : ℝ → ℝ → ℂ) (hf : Integrable (fun p : ℝ × ℝ => f p.1 p.2)) :
    (∫ s : ℝ, ∫ t : ℝ, f s t) = ∫ p : ℝ × ℝ, f p.1 p.2 :=
  (integral_prod (fun p : ℝ × ℝ => f p.1 p.2) hf).symm

theorem tail_core (Q1 Q2 : ℝ → ℂ) (hQ1 : Continuous Q1) (hQ2 : Continuous Q2)
    (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (P : ℝ) (hP : 0 < P)
    (ph : ℝ → ℂ) (hph : Continuous ph) (hph1 : ∀ s, ‖ph s‖ = 1)
    (CF D L Rc r B : ℝ) (j : ℕ) (hD : 0 < D) (hL : 0 < L) (hRc : Rc = D * L) (hr : 1 < r)
    (hj : (j : ℝ) = 2 * r)
    (hFb : ∀ v s : ℝ, ‖F v s‖ ≤
      CF * (1 + |v| / D) ^ (-(j : ℝ)) * (1 + |s| / D) ^ (-(j : ℝ)))
    (hI : ∀ s u : ℝ, (∫ t in u..(u + P * D), ‖Q1 t‖ * ‖Q2 (s - t)‖) ≤ B) :
    Integrable (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) ∧
    Integrable (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) ∧
    ‖∫ s : ℝ, ∫ t : ℝ,
      if Rc < |s| ∨ P * Rc < |t| then F (t / P) s * Q1 t * Q2 (s - t) * ph s else 0‖ ≤
      CF * L ^ (-r) * (2 * B * shellS r * (2 * D * shellS r)) := by
  have hCF : 0 ≤ CF := by
    have h := hFb 0 0
    simp only [abs_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h
    exact le_trans (norm_nonneg _) h
  have ha : 0 < P * D := mul_pos hP hD
  have hr0 : 0 ≤ r := by linarith
  have hS := shellS_nonneg r
  have hLr : 0 ≤ L ^ (-r) := Real.rpow_nonneg hL.le _
  have hfc : Continuous (Function.uncurry (fun s t : ℝ => ‖Q1 t‖ * ‖Q2 (s - t)‖)) :=
    (hQ1.comp continuous_snd).norm.mul ((hQ2.comp (continuous_fst.sub continuous_snd)).norm)
  obtain ⟨hGi, hGb⟩ := w2 (fun s t : ℝ => ‖Q1 t‖ * ‖Q2 (s - t)‖) hfc
    (fun s t => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (P * D) D B r ha hD hr hI
  have hW : ∀ u e : ℝ, 0 < e →
      (1 + |u| / e) ^ (-(j : ℝ)) = (1 + |u| / e) ^ (-r) * (1 + |u| / e) ^ (-r) := by
    intro u e he
    rw [← Real.rpow_add (by positivity), hj]
    congr 1
    ring
  have key : ∀ s t : ℝ, ‖F (t / P) s * Q1 t * Q2 (s - t) * ph s‖ ≤
      CF * (‖Q1 t‖ * ‖Q2 (s - t)‖) *
        ((1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r)) *
        ((1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r)) := by
    intro s t
    have h := hFb (t / P) s
    have e1 : |t / P| / D = |t| / (P * D) := by rw [abs_div, abs_of_pos hP, div_div]
    rw [e1, hW _ _ ha, hW _ _ hD] at h
    rw [norm_mul, norm_mul, norm_mul, hph1, mul_one]
    have h0 : 0 ≤ ‖Q1 t‖ * ‖Q2 (s - t)‖ := by positivity
    calc ‖F (t / P) s‖ * ‖Q1 t‖ * ‖Q2 (s - t)‖ = ‖F (t / P) s‖ * (‖Q1 t‖ * ‖Q2 (s - t)‖) := by ring
      _ ≤ CF * ((1 + |t| / (P * D)) ^ (-r) * (1 + |t| / (P * D)) ^ (-r)) *
            ((1 + |s| / D) ^ (-r) * (1 + |s| / D) ^ (-r)) * (‖Q1 t‖ * ‖Q2 (s - t)‖) :=
          mul_le_mul_of_nonneg_right h h0
      _ = _ := by ring
  have huv : ∀ s t : ℝ, 0 ≤ (1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r) ∧
      (1 + |t| / (P * D)) ^ (-r) * (1 + |s| / D) ^ (-r) ≤ 1 := by
    intro s t
    obtain ⟨u0, u1⟩ := wt_le_one t (P * D) r ha hr0
    obtain ⟨v0, v1⟩ := wt_le_one s D r hD hr0
    exact ⟨mul_nonneg u0 v0, by nlinarith⟩
  have hdomG : ∀ p : ℝ × ℝ, ‖F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1‖ ≤
      CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) := by
    intro p
    obtain ⟨h0, h1⟩ := huv p.1 p.2
    have hk := key p.1 p.2
    have hf0 : 0 ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) := by positivity
    calc _ ≤ _ := hk
      _ ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) *
            ((1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) * 1 :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg hf0 h0)
      _ = _ := by ring
  have hHc : Continuous (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) := by
    have h1 : Continuous (fun p : ℝ × ℝ => F (p.2 / P) p.1) :=
      hF.comp ((continuous_snd.div_const P).prodMk continuous_fst)
    exact ((h1.mul (hQ1.comp continuous_snd)).mul
      (hQ2.comp (continuous_fst.sub continuous_snd))).mul (hph.comp continuous_fst)
  have hHi : Integrable (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) :=
    Integrable.mono' (hGi.const_mul CF) hHc.aestronglyMeasurable (ae_of_all _ hdomG)
  have hTm : MeasurableSet {p : ℝ × ℝ | Rc < |p.1| ∨ P * Rc < |p.2|} :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_fst)).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp measurable_snd))
  have hind : (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) = Set.indicator {p : ℝ × ℝ | Rc < |p.1| ∨ P * Rc < |p.2|}
        (fun p : ℝ × ℝ => F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1) := by
    funext p
    simp only [Set.indicator, Set.mem_setOf_eq]
  have hTi : Integrable (fun p : ℝ × ℝ =>
      if Rc < |p.1| ∨ P * Rc < |p.2| then F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1
      else 0) := by
    rw [hind]
    exact hHi.indicator hTm
  have tailpt : ∀ p : ℝ × ℝ, ‖(if Rc < |p.1| ∨ P * Rc < |p.2| then
      F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖ ≤
      CF * L ^ (-r) *
        (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) := by
    intro p
    obtain ⟨u0, u1⟩ := wt_le_one p.2 (P * D) r ha hr0
    obtain ⟨v0, v1⟩ := wt_le_one p.1 D r hD hr0
    by_cases hp : Rc < |p.1| ∨ P * Rc < |p.2|
    · rw [if_pos hp]
      have hUV : (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r) ≤ L ^ (-r) := by
        rcases hp with h | h
        · have hL' : L ≤ 1 + |p.1| / D := by
            rw [hRc] at h
            have h2 : L < |p.1| / D := by
              rw [lt_div_iff₀ hD]
              linarith [mul_comm D L]
            linarith
          have hv : (1 + |p.1| / D) ^ (-r) ≤ L ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos hL hL' (by linarith)
          calc _ ≤ 1 * L ^ (-r) := mul_le_mul u1 hv v0 zero_le_one
            _ = L ^ (-r) := one_mul _
        · have hL' : L ≤ 1 + |p.2| / (P * D) := by
            rw [hRc] at h
            have h2 : L < |p.2| / (P * D) := by
              rw [lt_div_iff₀ ha]
              have e : L * (P * D) = P * (D * L) := by ring
              linarith
            linarith
          have hu : (1 + |p.2| / (P * D)) ^ (-r) ≤ L ^ (-r) :=
            Real.rpow_le_rpow_of_nonpos hL hL' (by linarith)
          calc _ ≤ L ^ (-r) * 1 := mul_le_mul hu v1 v0 hLr
            _ = L ^ (-r) := mul_one _
      have hk := key p.1 p.2
      have hf0 : 0 ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) := by positivity
      have h0 := mul_nonneg u0 v0
      calc _ ≤ _ := hk
        _ ≤ CF * (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖) * L ^ (-r) *
              ((1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUV hf0) h0
        _ = _ := by ring
    · rw [if_neg hp, norm_zero]
      have : 0 ≤ ‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ := by positivity
      positivity
  refine ⟨hHi, hTi, ?_⟩
  rw [iter_eq_prod' (fun s t : ℝ =>
    if Rc < |s| ∨ P * Rc < |t| then F (t / P) s * Q1 t * Q2 (s - t) * ph s else 0) hTi]
  calc ‖∫ p : ℝ × ℝ, (if Rc < |p.1| ∨ P * Rc < |p.2| then
        F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖
      ≤ ∫ p : ℝ × ℝ, ‖(if Rc < |p.1| ∨ P * Rc < |p.2| then
        F (p.2 / P) p.1 * Q1 p.2 * Q2 (p.1 - p.2) * ph p.1 else 0)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ p : ℝ × ℝ, CF * L ^ (-r) *
          (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
        integral_mono hTi.norm (hGi.const_mul (CF * L ^ (-r))) tailpt
    _ = CF * L ^ (-r) * ∫ p : ℝ × ℝ,
          (‖Q1 p.2‖ * ‖Q2 (p.1 - p.2)‖ * (1 + |p.2| / (P * D)) ^ (-r) * (1 + |p.1| / D) ^ (-r)) :=
        integral_const_mul _ _
    _ ≤ CF * L ^ (-r) * (2 * B * shellS r * (2 * D * shellS r)) :=
        mul_le_mul_of_nonneg_left hGb (mul_nonneg hCF hLr)

end ArcIntTail802
