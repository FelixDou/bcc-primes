import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

open Classical in
/-- Frozen SlabEstimate; source/hypothesis/edge map and proof price: REPORT479.md. -/
def SlabEstimate : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (X : Data) (k : Kern) (ν : ℤ) (A B T Pmax : ℝ) (R M : ℕ) (p : PathV X R),
    2 ≤ A → 2 ≤ B → ν ≠ 0 → 1 ≤ k.Y → 1 ≤ M → 1 ≤ Pmax → 1 ≤ R →
    (∀ i, ∀ q ∈ X.band i, q.Prime ∧ (q : ℝ) ≤ Pmax ∧ ¬ (q : ℤ) ∣ ν) →
    (∀ i j, i ≠ j → Disjoint (X.band i) (X.band j)) →
    p ∈ closedPaths X ν T R → Coherent X R p →
    |((Ncount X k ν A B R p : ℕ) : ℝ) - mainN X k ν A B R p| ≤
      A * B * slabErr C0 A B (Pmax ^ ((2 * R + 1) * X.K * (X.J + 1))) T M
        (nbBound ν X.K R (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K))) ν

end RootDecomp479
