import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen GoodConst; source/hypothesis/edge map and proof price: REPORT479.md. -/
def GoodConst : Prop :=
  ∀ (X : Data) (k : Kern) (ν : ℤ) (Pmax : ℝ) (z : Vec) (G : Finset (Site X)),
    ν ≠ 0 → 1 ≤ k.Y → 1 ≤ Pmax → Primitive z → IsG (setup X) G →
    (∀ i, ∀ q ∈ X.band i, (q : ℝ) ≤ Pmax) →
    ∃ Bp : Finset ℝ,
      Bp.card ≤ (2 * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1) * (X.K + 1) *
        (2 * (256 * ν.natAbs * (⌈k.Y⌉₊ * ⌈Pmax⌉₊ ^ (X.K * X.J + 2 * X.K)) + 1)) ∧
      ∀ a b : ℝ, 0 ≤ a → b ≤ 1 →
        (∀ r ∈ Set.Ico a b, 1 / 16 ≤ tau ((ν : ℝ) * r) z ∧ tau ((ν : ℝ) * r) z ≤ 16) →
        (∀ r ∈ Set.Ico a b, r ∉ Bp) →
        ∀ r ∈ Set.Ico a b, ∀ r' ∈ Set.Ico a b,
          ((Test1r X k G (rhoR ν r z) ∧ Test2r X G (rhoR ν r z)) ↔
            (Test1r X k G (rhoR ν r' z) ∧ Test2r X G (rhoR ν r' z)))

end RootDecomp479
