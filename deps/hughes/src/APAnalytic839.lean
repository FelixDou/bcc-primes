import APFit839
import APThreshold839

namespace ArcPointGate839.Analytic
open ArcsFold.ArcsMJ ArcsFold.ArcsAL ArcsFold.Dirty ArcsFold.Engine
  ArcsFold.EngineRoot ArcsFold.EngineEnd Complex MeasureTheory

/-- This verifies the two analytic calls together with the exact twists of KernelSum.
It does not assert the algebraic expansion of G. -/
theorem analytic_inputs (hi : ArcIntBody) (hf : ArcIntFit) (hac : AdmConj)
    (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 C E cY cθ ηm cX v0 : ℝ) (η0 ψ : ℝ → ℝ)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η0)
    (hηs : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hκθ : 2 * θ + 3 * κ < 1)
    (hA0 : 1 ≤ A0) (hC : 0 ≤ C) (hE : 0 < E)
    (hcY : 0 < cY) (hcX : 0 < cX) (hv0 : 0 < v0) :
    ∃ (j : ℕ) (Cflat0 : ℝ), A0 + 2 ≤ Cflat0 ∧
      ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ K CF x0 : ℝ, 0 < K ∧ 0 < CF ∧ Real.exp 1 ≤ x0 ∧
      ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (hX : X.K = K0) (k : Kern)
        (M N lam : ℝ) (q : ℕ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        1 ≤ q → (q : ℝ) ≤ |(ν : ℝ)| * Real.log x ^ A0 →
        |lam| ≤ 2 * Real.log x ^ A0 → |(ν : ℝ) * lam| ≤ 2 * Real.log x ^ A0 →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) → Adm x κ M α →
        (∀ n : ℤ, β n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) →
        (∀ n : ℤ, ‖β n‖ ≤ Real.log x ^ C) →
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤ CF * (1 + |v| / Real.log x ^ (A0 + 1)) ^ (-(j : ℝ)) *
            (1 + |s| / Real.log x ^ (A0 + 1)) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) * (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ (-((M * N) * (w - w')) / (ν : ℝ)) : ℂ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) ∧
          ∀ (d d' : ℕ) (χa χb χm χk χr χs : DirichletCharacter ℂ q),
            1 ≤ d → (∀ p ∈ d.primeFactors, p ∣ q) →
            1 ≤ d' → (∀ p ∈ d'.primeFactors, p ∣ q) →
            ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
              Qp X k.Y η0 ((ν : ℝ) * lam) (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
                M N q d χm χk α β t *
              Qp X k.Y η0 (-(ν : ℝ) * lam) (fun p => ξ p * χa (p : ZMod q))
                M N q d' χr χs (fun m => (starRingEnd ℂ) (α m))
                  (fun n => (starRingEnd ℂ) (β n)) (s - t) *
              ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
              K * CF * Real.log x ^ (-(E + 13 * A0 + 10)) / Real.sqrt ((d : ℝ) * d') := by
  have hκ1 : κ < 1 := by linarith
  have hθ1 : θ < 1 := by linarith
  have hBd : 0 < A0 + 1 := by linarith
  have hA : 0 < E + 13 * A0 + 10 := by linarith
  obtain ⟨j, CI, hI⟩ := hi K0 hK0 c κ θ (A0 + 1) (A0 + 1) C
    (E + 13 * A0 + 10) cY cX v0 η0 hη hηs hc hκ hκ1 hθ hθ1 hBd hBd hC hA hcY hcX hv0
  refine ⟨j, max CI (A0 + 2), le_max_right _ _, ?_⟩
  intro Cflat hCf ν hν
  obtain ⟨KI, xI, hKI⟩ := hI Cflat ((le_max_left _ _).trans hCf)
  obtain ⟨CF, xF, hCF, hF⟩ := ArcPointGate839.Fit.fit_at_psi_rescale hf ψ ν hν hψ hψc (A0 + 1) hBd j
  obtain ⟨xS, hxS, hS⟩ := ArcPointGate839.Threshold.thresholds A0 κ hκ1 ν
  let xp := max xI (max xF xS)
  refine ⟨max KI 1, CF, xp, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hCF,
    hxS.trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro x hx X hX k M N lam q ξ α β hRoot hv hM hN hMN hq hqν hlam hμ hξ hα hβ hβB
  have hxI : xI ≤ x := (le_max_left _ _).trans hx
  have hxF : xF ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxS' : xS ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hscale := ArcPointGate839.Threshold.arc_scales (Real.log x) A0 Cflat ν q lam
    (hS x hxS').1 (hS x hxS').2.1 ((le_max_right _ _).trans hCf) hqν hlam hμ
  obtain ⟨_, hMNpos, F, hFc, hFd, hFi, hFinv⟩ := hF x M N lam hxF hM hN hscale.2.1
  refine ⟨F, hFc, hFd, hFi, hFinv, ?_⟩
  intro d d' χa χb χm χk χr χs hd hdp hd' hdp'
  letI : NeZero q := ⟨by omega⟩
  have hb := ArcPointGate839.Fit.beta_conj N (Real.log x ^ C) β hβ hβB
  have hMp : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    exact hexp.trans_le (hxS.trans hxS')) _) hM
  have hIbound := hKI x hxI X hX k M N ((ν : ℝ) * lam) (-(ν : ℝ) * lam) CF q d d'
    χm χk χr χs (fun p => (starRingEnd ℂ) (ξ p) * χb (p : ZMod q))
    (fun p => ξ p * χa (p : ZMod q)) α β (fun m => (starRingEnd ℂ) (α m))
    (fun n => (starRingEnd ℂ) (β n)) F hRoot.1 hRoot.2.1 hv hq hscale.1
    hd hdp hd' hdp' hM hN hMN hscale.2.2.1 hscale.2.2.2.1
    (ArcPointGate839.Fit.twist_bounds q χa χb ξ hξ).1 (ArcPointGate839.Fit.twist_bounds q χa χb ξ hξ).2
    hα (hac x κ M α hMp hα) hβ hβB hb.1 hb.2 hFc hFd
  exact hIbound.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left KI 1) hCF.le)
      (Real.rpow_nonneg (by linarith [(hS x hxS').1]) _)) (Real.sqrt_nonneg _))

end ArcPointGate839.Analytic
