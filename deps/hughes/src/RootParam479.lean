import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen Param; source/hypothesis/edge map and proof price: REPORT479.md. -/
def Param : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (κ θ cθ ηm ψm Cpos C0 v0 : ℝ),
    1 ≤ K0 → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < cθ → 0 ≤ ηm → 0 ≤ ψm → 0 ≤ Cpos → 0 ≤ C0 →
    0 < v0 →
    ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L → ∀ (J R : ℕ) (Y d0 A B : ℝ),
      (J : ℝ) ≤ L ^ κ → 1 ≤ R → (R : ℝ) ≤ L ^ (θ + 2 * κ) + 1 →
      1 ≤ Y → Y ≤ Real.exp (cθ * L ^ θ) → 1 / 2 < d0 → d0 ≤ Real.exp (L ^ θ) ^ (K0 * J) →
      Real.exp (L / 6) ≤ A → Real.exp (L / 6) ≤ B →
      massExpl K0 J R v0 (Real.exp (L ^ θ)) (Cpos * R * d0 * Y) ηm ψm *
          slabErr C0 A B (Real.exp (L ^ θ) ^ ((2 * R + 1) * K0 * (J + 1))) (Cpos * R * d0 * Y)
            ⌈Real.exp (L / 3600)⌉₊
            (nbBound ν K0 R (⌈Y⌉₊ * ⌈Real.exp (L ^ θ)⌉₊ ^ (K0 * J + 2 * K0))) ν ≤
        Real.exp (-(L / 4000))

end RootDecomp479
