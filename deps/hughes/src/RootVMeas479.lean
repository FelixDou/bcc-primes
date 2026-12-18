import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen VMeas; source/hypothesis/edge map and proof price: REPORT479.md. -/
def VMeas : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B : ℝ) (R : ℕ) (p : PathV X R),
    MeasurableSet (Vset X k ν A B R p)

end RootDecomp479
