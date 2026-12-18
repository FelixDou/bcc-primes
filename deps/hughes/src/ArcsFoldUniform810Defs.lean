import ArcsFoldPlan

/- Proposed supplemental statement only. Not frozen or submitted.
 Uniform strengthening of n68 with the fit's L1 conclusions retained.
 The eight top-level audit base files remain byte for byte unchanged. -/
namespace ArcsFold.ArcsMJ
open ArcsFold.Dirty ArcsFold.Engine ArcsFold.EngineEnd ArcsFold.ArcsAL Complex MeasureTheory

def UniformFitBody : Prop :=
  ∀
    (ψ0 : ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ0) (hc : HasCompactSupport ψ0)
    (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ Bq Bd C A cY cX v0 : ℝ) (η0 : ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η0) (hηs : ∀ y : ℝ, (y < 1 ∨ 4 < y) → η0 y = 0)
    (hc2 : 2 ≤ c) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hBq : 0 < Bq)
    (hBd : 0 < Bd) (hC : 0 ≤ C) (hA : 0 < A) (hcY : 0 < cY) (hcX : 0 < cX) (hv0 : 0 < v0),
    ∃ (j : ℕ) (Cflat0 CF : ℝ), 0 < CF ∧ ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∃ K x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N μ1 μ2 lam : ℝ) (q s1 s2 : ℕ)
        (χm1 χk1 χm2 χk2 : DirichletCharacter ℂ q) (ρ1 ρ2 : ℕ → ℂ) (α1 β1 α2 β2 : ℤ → ℂ),
        BHyp K0 hK0 c κ Cflat cY (Real.log x) X hX k →
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ Bq →
        1 ≤ s1 → (∀ p ∈ s1.primeFactors, p ∣ q) → 1 ≤ s2 → (∀ p ∈ s2.primeFactors, p ∣ q) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ cX * x →
        |μ1| ≤ Real.log x ^ Bd → |μ2| ≤ Real.log x ^ Bd →
        (∀ p : ℕ, ‖ρ1 p‖ ≤ 1) → (∀ p : ℕ, ‖ρ2 p‖ ≤ 1) →
        Adm x κ M α1 → Adm x κ M α2 →
        (∀ n : ℤ, β1 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β1 n‖ ≤ Real.log x ^ C) →
        (∀ n : ℤ, β2 n ≠ 0 → N < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N) → (∀ n : ℤ, ‖β2 n‖ ≤ Real.log x ^ C) →
        |lam| ≤ Real.log x ^ Bd →
        ∃ F : ℝ → ℝ → ℂ, Continuous (Function.uncurry F) ∧
          (∀ v s : ℝ, ‖F v s‖ ≤
            CF * (1 + |v| / Real.log x ^ Bd) ^ (-(j : ℝ)) * (1 + |s| / Real.log x ^ Bd) ^ (-(j : ℝ))) ∧
          Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1) ∧
          (∀ w w' : ℝ, 1 ≤ w → w ≤ 16 → 1 ≤ w' → w' ≤ 16 →
            Integrable (fun p : ℝ × ℝ => F (p.2 / (M * N)) p.1 *
              (w : ℂ) ^ ((p.2 : ℂ) * I) *
              (w' : ℂ) ^ (((p.1 - p.2 : ℝ) : ℂ) * I)) ∧
            (ψ0 ((M * N) * (w - w')) : ℝ) *
                Complex.exp (2 * Real.pi * I * ((lam * ((M * N) * (w - w')) : ℝ) : ℂ)) =
              ((M * N : ℝ) : ℂ)⁻¹ * ∫ s : ℝ, ∫ t : ℝ,
                F (t / (M * N)) s * (w : ℂ) ^ ((t : ℂ) * I) *
                  (w' : ℂ) ^ (((s - t : ℝ) : ℂ) * I)) ∧
          ‖∫ s : ℝ, ∫ t : ℝ, F (t / (M * N)) s *
              Qp X k.Y η0 μ1 ρ1 M N q s1 χm1 χk1 α1 β1 t *
              Qp X k.Y η0 μ2 ρ2 M N q s2 χm2 χk2 α2 β2 (s - t) *
              ((k.Y * (M * N) : ℝ) : ℂ) ^ (-((s : ℂ) * I))‖ ≤
            K * CF * Real.log x ^ (-A) / Real.sqrt ((s1 : ℝ) * (s2 : ℝ))

/-- ArcIntBody is the original visible hypothesis consumed by the downstream module. -/
def UniformFit : Prop := ArcIntBody → UniformFitBody

end ArcsFold.ArcsMJ
