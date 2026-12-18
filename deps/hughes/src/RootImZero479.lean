import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen ImZero; source/hypothesis/edge map and proof price: REPORT479.md. -/
def ImZero : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (R : ℕ),
    (momentA X k L A0 ν A B R).im = 0

end RootDecomp479
