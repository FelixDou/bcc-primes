import RootEdgeDefs487

namespace RootEdge487
open Reg Count Dirty Engine EngineRoot RootDecomp479 MeasureTheory

open Classical in
/-- Frozen E piece from n62. Hypotheses, source map, and price: REPORT487.md. -/
def RegionGrid : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T δ : ℝ) (p : Key X) (cuts : Finset ℝ),
    ν ≠ 0 → 2 ≤ A → 2 ≤ B → 1 ≤ T → 0 < δ → δ ≤ 1 / 4 →
    |(ν : ℝ)| * T ≤ A * B / 2 → p ∈ keys X ν T → BadCuts X k ν p.2.1 cuts →
    ∃ cells inside outside : Finset Cell,
      (cells.card : ℝ) ≤ 64 * δ ^ (-(3 : ℤ)) ∧ inside ⊆ outside ∧ outside ⊆ cells ∧
      (∀ Q ∈ cells, Q.valid) ∧
      (∀ Q ∈ cells, ∀ Q' ∈ cells, Q ≠ Q' → Disjoint Q.set Q'.set) ∧
      cellUnion inside ⊆ region X k ν A B p ∧ region X k ν A B p ⊆ cellUnion outside ∧
      (∑ Q ∈ outside, Q.vol) - (∑ Q ∈ inside, Q.vol) ≤
        δ * (10240 * (|(ν : ℝ)| * T + 1) + 30 * (cuts.card : ℝ))

end RootEdge487
