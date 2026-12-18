import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ModelMajorant : Prop :=
  ∀ (F : Fixed), Valid F →
    ∀ (x : ℝ) (X : Data) (hX : X.K = F.K0) (k : Kern) (A B T : ℝ),
    At F x X hX k A B → 1 ≤ Real.log x → 0 < A → 0 < B → 1 ≤ T →
    ∀ (comp rev : Bool) (q : ℝ × ℝ × ℝ), q ∈ rootBox →
      0 ≤ model X k F.ν A B T comp rev q ∧
      model X k F.ν A B T comp rev q ≤
        sumConstant F * Real.log x ^ (3 * F.A0) *
          (C (setup X) ^ 2 * ∑ G ∈ lists X, densG X G *
            (if badRoot X k F.ν G q.2.2 then (1 : ℝ) else 0))

end RootEdge487
