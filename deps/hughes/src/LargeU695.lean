import ZsRoute

/-!
# LargeU (n46) from the eight route statements (the paper lines 1093-1098), for the gate

`largeU_of : SmoothErr → ExactSmoothed → Truncation → Shift → LeftBound → HorizBound → ZetaContour → Params → LargeU`,
hypotheses in the order of `pg lean n46 --uses n33 --uses n37 --uses n39 --uses n40 --uses n41 --uses n42 --uses n43
--uses n44`. The proof is the `ArcsZSRouteRoot.largeU_of` (RouteRoot.lean, sha256 ab00678acaab2063...,
evidence on n46), unchanged except for the module and namespace (fresh).
-/

namespace ZsLargeU695

open ArcsZS ArcsZSPlan ArcsZSRoute Complex

theorem largeU_of (h1 : SmoothErr) (h2 : ExactSmoothed) (h3 : Truncation) (h4 : Shift)
    (h5 : LeftBound) (h6 : HorizBound) (h7 : ZetaContour) (h8 : Params) : LargeU := by
  intro hF hZR δ C0 hδ hC0
  obtain ⟨hη0, hη1, C, x0, hP⟩ := h8 δ C0 hδ hC0
  refine ⟨C, x0, ?_⟩
  intro x hx N u y hN hu1 hu2 hy1 hy2
  obtain ⟨_hN1, hh0, hh1, hT0, hTu, hE⟩ := hP x hx N u y hN hu1 hu2 hy1 hy2
  unfold err at hE
  generalize eta δ C0 = η at *
  generalize hp η N = h at *
  generalize Tp η N = T at *
  have hy0 : (0 : ℝ) < y := by linarith
  have hα1 : (1 : ℝ) < 1 + η / 4 := by linarith
  have hα2 : 1 + η / 4 ≤ (2 : ℝ) := by linarith
  have hσ0 : (0 : ℝ) < 1 - η := by linarith
  have hσα : 1 - η ≤ 1 + η / 4 := by linarith
  have hσ34 : (3 : ℝ) / 4 ≤ 1 - η := by linarith
  have hσ2 : 1 - η ≤ (2 : ℝ) := by linarith
  have hTu' : T < u := by linarith
  have hZ := h7 hF hZR
  have hleft : ∀ t : ℝ, -T ≤ t → t ≤ T →
      ‖riemannZeta (((1 - η : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro t ht1 ht2
    apply hZ η u (1 - η) (t - u) hη0.le (by linarith) le_rfl
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hhor : ∀ x : ℝ, 1 - η ≤ x → x ≤ 1 + η / 4 →
      ‖riemannZeta ((x : ℂ) + ((-T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u ∧
        ‖riemannZeta ((x : ℂ) + ((T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro x hx1 _hx2
    constructor
    · apply hZ η u x (-T - u) hη0.le (by linarith) hx1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · apply hZ η u x (T - u) hη0.le (by linarith) hx1
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have e1 := h1 h y u hh0 hy0
  have e2 := h2 (1 + η / 4) h y u hα1 hα2 hh0 hh1 hy0
  have e3 := h3 (1 + η / 4) h y u T hα1 hα2 hh0 hh1 hy0 hT0
  have e4 := h4 (1 - η) (1 + η / 4) h y u T hσ0 hσα hh0 hy0 hT0 hTu'
  have e5 := h5 (1 - η) h y u T (zbd η u) hσ34 hσ2 hh0 hh1 hy0 hT0.le hleft
  have e6 := h6 (1 - η) (1 + η / 4) h y u T (zbd η u) hσ34 hσα hα2 hh0 hh1 hy1 hhor
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have key : pre y u = (pre y u - smo h y u) +
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T) +
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T) := by
    rw [← e4, ← e2]; ring
  have hCc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ ≤
      1 / (2 * Real.pi) * (16 * Real.pi * zbd η u * y ^ (1 - η) / h +
        32 * (1 + η / 4 - (1 - η)) * zbd η u * y ^ (1 + η / 4) / (h * (1 + T ^ 2))) := by
    rw [norm_mul, hc]
    gcongr
    calc ‖vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T‖
        ≤ ‖vert (1 - η) h y u T‖ + ‖I * horiz (1 - η) (1 + η / 4) h y u T‖ := norm_add_le _ _
      _ = ‖vert (1 - η) h y u T‖ + ‖horiz (1 - η) (1 + η / 4) h y u T‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
      _ ≤ _ := add_le_add e5 e6
  have htri : ‖pre y u‖ ≤ ‖pre y u - smo h y u‖ +
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T‖ +
      ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ := by
    calc ‖pre y u‖ = ‖(pre y u - smo h y u) +
          (((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t : ℝ, F h y u (((1 + η / 4 : ℝ) : ℂ) + (t : ℂ) * I)) -
            ((1 / (2 * Real.pi) : ℝ) : ℂ) * vert (1 + η / 4) h y u T) +
          ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            (vert (1 - η) h y u T + I * horiz (1 - η) (1 + η / 4) h y u T)‖ := congrArg _ key
      _ ≤ _ := norm_add₃_le
  linarith [htri, e1, e3, hCc, hE]

end ZsLargeU695
