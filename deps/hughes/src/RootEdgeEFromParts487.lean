import RootEdgeDefs487
import RootEdgeBadSplit487
import RootEdgeEmptyEdges487
import RootEdgeModelBound487
import RootEdgeEnvelopes487
import RootEdgeEdgeComparison487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def EFromParts : Prop :=
  BadSplit → EmptyEdges → ModelBound → Envelopes → EdgeComparison → EngineRoot.E

end RootEdge487
