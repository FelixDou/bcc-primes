import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen ArithPath; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ArithPath : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ) (R : ℕ),
    ν ≠ 0 → 0 < A → 0 < B → 1 ≤ R →
    (∀ i, ∀ q ∈ P X i, ¬ (q : ℤ) ∣ ν) →
    k.cmp = cmpM1 L A0 k.Y →
    PathBoundAt ν k A B T R →
    momentA X k L A0 ν A B R =
      ((C (setup X) ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ closedPaths X ν T R, pathW X k R p * ((Ncount X k ν A B R p : ℕ) : ℂ)

end RootDecomp479
