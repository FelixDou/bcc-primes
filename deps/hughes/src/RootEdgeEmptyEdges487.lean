import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def EmptyEdges : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ),
    NoOmissionWindow461 X k →
    ∀ comp rev : Bool, oneMass X k L A0 ν A B comp rev = 0

end RootEdge487
