import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ZFibres : Prop :=
  ∀ (ν : ℤ) (A B T s t r : ℝ), ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T →
    (s,t,r) ∈ rootBox → ∀ j : ℤ,
      ((Zset ν A B T s t r).filter (fun z => det e1 z = j)).card ≤ 16

end RootEdge487
