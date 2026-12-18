import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadSplit : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (comp : Bool),
    edgeMass X k ν A B (arithK X k L A0 ν A B comp false) ≤
      oneMass X k L A0 ν A B comp false + oneMass X k L A0 ν A B comp true

end RootEdge487
