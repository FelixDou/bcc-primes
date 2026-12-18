import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen ModelPath; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ModelPath : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T s t0 r : ℝ) (Z : PositionSet ((ν : ℝ) * r))
    (W : CompanionChoice Z) (R : ℕ) (G : Finset (Site X)),
    1 ≤ R → Z.points = Zset ν A B T s t0 r →
    momentG (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
        (AAAof (setup ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩)
          (Good ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)
          (kPsi ⟨X.K, X.J, X.band, X.w, (ν : ℝ) * r, Z, W⟩ k)) R G =
      ((C (setup X) ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ (closedPaths X ν T R).filter (fun p => (p 0).2 = G ∧ Coherent X R p),
          pathW X k R p * (if Vcond X k ν A B R p (s, t0, r) then (1 : ℂ) else 0) *
            ∏ q ∈ sitesOf X R p, (((val q : ℕ) : ℂ) + 1)⁻¹

end RootDecomp479
