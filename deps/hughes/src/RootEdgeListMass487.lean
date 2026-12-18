import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ListMass : Prop :=
  ∀ X : Data,
    (∀ i : Fin X.K, 0 ≤ Vb X i ∧
      ∑ q ∈ (Finset.univ : Finset (Site X)).filter (fun q => q.1 = i),
        (Vb X i * ((val q : ℝ) + 1))⁻¹ ≤ 1) ∧
    C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G ≤ 1 ∧
    ∀ G ∈ lists X,
      edgeC X * ∑ G' ∈ (lists X).filter (JoinedG X G), densG X (G' \ G) ≤ 1

end RootEdge487
