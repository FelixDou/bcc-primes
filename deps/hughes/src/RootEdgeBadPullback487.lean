import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def BadPullback : Prop :=
  ∀ (X : Data) (k : Kern) (G : Finset (Site X)) (ν : ℤ), ν ≠ 0 →
    volume {r : ℝ | r ∈ Set.Ico 0 1 ∧ badRoot X k ν G r} =
      volume {r : ℝ | r ∈ Set.Ico 0 1 ∧ bad X k G r}

end RootEdge487
