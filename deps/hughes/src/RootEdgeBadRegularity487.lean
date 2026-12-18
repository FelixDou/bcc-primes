import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadRegularity : Prop :=
  ∀ (X : Data) (k : Kern) (G : Finset (Site X)),
    MeasurableSet {r : ℝ | bad X k G r} ∧
    ∀ (r : ℝ) (n : ℤ), bad X k G (r + n) ↔ bad X k G r

end RootEdge487
