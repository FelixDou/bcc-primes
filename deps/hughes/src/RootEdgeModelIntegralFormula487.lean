import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def ModelIntegralFormula : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T : ℝ) (comp rev : Bool),
    (∀ p : Key X, MeasurableSet (region X k ν A B p)) ∧
    IntegrableOn (model X k ν A B T comp rev) rootBox ∧
    modelIntegral X k ν A B T comp rev =
      C (setup X) ^ 2 * ∑ p ∈ keys X ν T,
        weight X k comp rev p * density X p * (volume (region X k ν A B p)).toReal

end RootEdge487
