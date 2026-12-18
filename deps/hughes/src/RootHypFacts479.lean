import RootDecompDefs479
import RootTargets461

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen HypFacts; source/hypothesis/edge map and proof price: REPORT479.md. -/
def HypFacts : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm : ℝ) (ψ : ℝ → ℝ),
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 0 < Cflat → 0 < cθ →
    ∃ v0 L0 : ℝ, 0 < v0 ∧ ∀ L : ℝ, L0 ≤ L → ∀ (X : Data) (hX : X.K = K0) (k : Kern),
      RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k →
      (∀ i, ∀ q ∈ X.band i, q.Prime ∧ (q : ℝ) ≤ Real.exp (L ^ θ) ∧ ¬ (q : ℤ) ∣ ν) ∧
      (∀ i j, i ≠ j → Disjoint (X.band i) (X.band j)) ∧
      (∀ i, v0 ≤ Vb X i) ∧ 1 ≤ k.Y ∧ k.Y ≤ Real.exp (cθ * L ^ θ) ∧ (X.J : ℝ) ≤ L ^ κ ∧
      ((∃ G : Finset (Site X), IsG (setup X) G ∧
          ∃ Dd : ℕ, IsOmission X G Dd ∧ k.d0 ≤ Dd ∧ (Dd : ℝ) < 2 * k.d0) →
        1 / 2 < k.d0 ∧ k.d0 ≤ Real.exp (L ^ θ) ^ (K0 * X.J))

end RootDecomp479
