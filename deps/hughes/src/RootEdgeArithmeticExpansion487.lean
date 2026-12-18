import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ArithmeticExpansion : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T : ℝ),
    ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T → BandHyp X →
    (∀ i, ∀ p ∈ P X i, ¬ (p : ℤ) ∣ ν) → k.cmp = cmpM1 L A0 k.Y →
    PathBoundAt ν k A B T 1 → ∀ comp rev : Bool,
      oneMass X k L A0 ν A B comp rev =
        C (setup X) ^ 2 * ∑ p ∈ keys X ν T,
          weight X k comp rev p * (count X k ν A B p : ℝ)

end RootEdge487
