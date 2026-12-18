import BCCInverse
import AuditZS

/-!
# Nonprincipal-frequency sums from the same logarithm estimate

The proof of the large-frequency case below modifies LargeU695.lean,
and the final assembly modifies Root695.lean, in Scott D. Hughes,
chowla-shifted-primes-lean v1.0.0. Copyright 2026 Scott D. Hughes,
licensed under Apache 2.0 (see NOTICE). We only require the zeta estimate
eventually in the frequency, in a narrow strip for a fixed positive η.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace BCC.Frequency

open ArcsZS ArcsZSPlan ArcsZSRoute Complex Metric Filter Growth

theorem zeta (h : DirichletLNonvanishingRightOfHalf)
    {u σ τ : ℝ} (hu : 100 ≤ u) (hl : 1 ≤ Real.log u) (hσ : |σ-2| ≤ 11/10)
    (ht : 3 ≤ |τ|) (htx : |τ| ≤ 2*u) :
    ‖riemannZeta ((σ:ℂ) + (τ:ℂ) * I)‖ ≤
      2 * Real.exp (2000 * Real.sqrt (Real.log u)) := by
  let χ : DirichletCharacter ℂ 1 := 1
  let z := (σ:ℂ) + (τ:ℂ) * I
  obtain ⟨g,_,he,hg⟩ := log_bound h hu hl (by norm_num; linarith : ((1:ℕ):ℝ) ≤ u)
    (χ := χ) (.inr ht) htx
  have hz : ‖z - center τ‖ ≤ 11/10 := (pt_center σ τ).le.trans hσ
  have hm : z ∈ ball (center τ) (7/5) := by rw [mem_ball, dist_eq_norm]; linarith
  have hc : ‖χ.LFunction (center τ)‖ ≤ 2 := by
    apply (right χ (show 1 < (center τ).re by rw [center_re]; norm_num)).trans
    rw [center_re]
    norm_num
  have eq : riemannZeta z = χ.LFunction (center τ) * Complex.exp (g z - g (center τ)) := by
    rw [← he (center τ) (mem_ball_self (by norm_num)), Complex.exp_sub, he z hm,
      DirichletCharacter.LFunction_modOne_eq]
    field_simp [Complex.exp_ne_zero]
  change ‖riemannZeta z‖ ≤ _
  rw [eq, norm_mul, Complex.norm_exp]
  exact mul_le_mul hc (Real.exp_le_exp.mpr ((re_le_norm _).trans (hg z hz)))
    (by positivity) (by norm_num)

/-- A fixed positive power of u eventually absorbs the square-root logarithm. -/
theorem contour (h : DirichletLNonvanishingRightOfHalf) {η : ℝ} (hη : 0 < η) (hsmall : η ≤ 1/400) :
    ∀ᶠ u : ℝ in atTop, ∀ σ τ : ℝ, 1 - η ≤ σ → σ ≤ 1 + η / 4 → 3 ≤ |τ| → |τ| ≤ 2*u →
      ‖riemannZeta ((σ:ℂ) + (τ:ℂ) * I)‖ ≤ zbd η u := by
  let b : ℝ := 4.45 * η ^ (3/2:ℝ)
  have hb : 0 < b := by unfold b; positivity
  filter_upwards [eventually_ge_atTop (100:ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (1:ℝ),
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hb).eventually_ge_atTop 2000]
    with u hu hl hbig
  intro σ τ hσ1 hσ2 ht htx
  have hs : |σ-2| ≤ 11/10 := abs_le.mpr (by constructor <;> linarith)
  refine (zeta h hu hl hs ht htx).trans ?_
  have hu' : 0 < u := by linarith
  have hl' : 1 ≤ Real.log (2*u+2) := hl.trans (Real.log_le_log hu' (by linarith))
  have he : Real.exp (2000 * Real.sqrt (Real.log u)) ≤ (2*u) ^ b := by
    have he' : 2000 * Real.sqrt (Real.log u) ≤ Real.log u * b := by
      change 2000 ≤ b * Real.sqrt (Real.log u) at hbig
      have hk := mul_le_mul_of_nonneg_right hbig (Real.sqrt_nonneg (Real.log u))
      rwa [mul_assoc,Real.mul_self_sqrt (by linarith : 0 ≤ Real.log u),mul_comm b] at hk
    rw [Real.rpow_def_of_pos (by positivity)]
    exact Real.exp_le_exp.mpr (he'.trans
      (mul_le_mul_of_nonneg_right (Real.log_le_log hu' (by linarith)) hb.le))
  exact (mul_le_mul (by norm_num : (2:ℝ) ≤ 82) he (by positivity) (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) hl')

theorem large_frequency (hgrh : DirichletLNonvanishingRightOfHalf)
    (δ C0 : ℝ) (hδ : 0 < δ) (hC0 : 0 < C0) :
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N u y : ℝ, x ^ δ ≤ N → N ^ (1 / 3 : ℝ) < u → u ≤ x ^ C0 →
      1 ≤ y → y ≤ 2 * N → ‖pre y u‖ ≤ C * N ^ (1 - eta δ C0 / 8) := by
  obtain ⟨hη0,hη1,C,x0,hP⟩ := AuditZS.n44 δ C0 hδ hC0
  obtain ⟨U,hU⟩ := eventually_atTop.mp (contour hgrh hη0 hη1)
  have hxlim := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_rpow_atTop hδ)).eventually_ge_atTop U
  obtain ⟨x1,h1⟩ := eventually_atTop.mp (hxlim.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨C,max x0 x1,?_⟩
  intro x hx' N u y hN hu1 hu2 hy1 hy2
  obtain ⟨hx,hx1⟩ := max_le_iff.mp hx'
  obtain ⟨hx2,hx3⟩ := h1 x hx1
  have hZ := hU u (hx2.trans ((Real.rpow_le_rpow
    (Real.rpow_nonneg (by linarith : 0 ≤ x) _) hN (by norm_num : (0:ℝ) ≤ 1/3)).trans hu1.le))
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
  have hleft : ∀ t : ℝ, -T ≤ t → t ≤ T →
      ‖riemannZeta (((1 - η : ℝ) : ℂ) + ((t - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro t ht1 ht2
    apply hZ (1 - η) (t - u) le_rfl hσα
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
  have hhor : ∀ x : ℝ, 1 - η ≤ x → x ≤ 1 + η / 4 →
      ‖riemannZeta ((x : ℂ) + ((-T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u ∧
        ‖riemannZeta ((x : ℂ) + ((T - u : ℝ) : ℂ) * I)‖ ≤ zbd η u := by
    intro x hx1 hx2
    constructor
    · apply hZ x (-T - u) hx1 hx2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    · apply hZ x (T - u) hx1 hx2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  have e1 := AuditZS.n33 h y u hh0 hy0
  have e2 := AuditZS.n37 (1 + η / 4) h y u hα1 hα2 hh0 hh1 hy0
  have e3 := AuditZS.n39 (1 + η / 4) h y u T hα1 hα2 hh0 hh1 hy0 hT0
  have e4 := AuditZS.n40 (1 - η) (1 + η / 4) h y u T hσ0 hσα hh0 hy0 hT0 hTu'
  have e5 := AuditZS.n41 (1 - η) h y u T (zbd η u) hσ34 hσ2 hh0 hh1 hy0 hT0.le hleft
  have e6 := AuditZS.n42 (1 - η) (1 + η / 4) h y u T (zbd η u) hσ34 hσα hα2 hh0 hh1 hy1 hhor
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

theorem zbody (h : DirichletLNonvanishingRightOfHalf) : ArcsZS.ZBody := by
  intro δ C0 hδ hC0
  obtain ⟨C,x0,hb⟩ := large_frequency h δ C0 hδ hC0
  have hη : 0 < eta δ C0 := (AuditZS.n44 δ C0 hδ hC0).1
  obtain ⟨C',x0',hz⟩ := AuditZS.n47 AuditZS.n13 δ C0 (eta δ C0 / 8) C x0 hδ hC0 (by positivity) hb
  exact ⟨eta δ C0 / 8,C',x0',by positivity,hz⟩

end BCC.Frequency
