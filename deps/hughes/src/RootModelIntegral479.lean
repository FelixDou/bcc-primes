import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ModelIntegral; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ModelIntegral : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
    1 ≤ R →
    (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
      IsRootData X ν A B T s t0 r (Xf s t0 r)) →
    MeasureTheory.IntegrableOn (fun q : ℝ × ℝ × ℝ => sumG (Xf q.1 q.2.1 q.2.2) k R) rootBox ∧
      ∫ q in rootBox, sumG (Xf q.1 q.2.1 q.2.2) k R =
        C (setup X) ^ 2 * ∑ p ∈ (closedPaths X ν T R).filter (Coherent X R),
          (pathW X k R p).re * (∏ q ∈ sitesOf X R p, ((val q : ℝ) + 1)⁻¹) *
            (MeasureTheory.volume (Vset X k ν A B R p)).toReal

end RootDecomp479
