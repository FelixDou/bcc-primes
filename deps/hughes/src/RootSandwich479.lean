import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen Sandwich; source/hypothesis/edge map and proof price: REPORT479.md. -/
def Sandwich : Prop :=
  ∀ (ν : ℤ) (A B Z2 a δ : ℝ) (n : ℕ) (z : Fin n → Vec),
    0 < A → 0 < B → 0 < δ → 0 ≤ Z2 → (∀ j, |((z j).2 : ℝ)| ≤ Z2) →
    (∀ j, ∀ r ∈ Set.Ico a (a + δ),
      1 / 16 ≤ tau ((ν : ℝ) * r) (z j) ∧ tau ((ν : ℝ) * r) (z j) ≤ 16) →
    ∃ sI tI sO tO : ℝ × ℝ,
      1 ≤ sO.1 ∧ sO.2 ≤ 16 ∧ 1 ≤ tO.1 ∧ tO.2 ≤ 2 ∧
      sO.1 ≤ sI.1 ∧ sI.2 ≤ sO.2 ∧ tO.1 ≤ tI.1 ∧ tI.2 ≤ tO.2 ∧
      (∀ r ∈ Set.Ico a (a + δ), ∀ s ∈ Set.Icc sI.1 sI.2, ∀ t0 ∈ Set.Icc tI.1 tI.2,
        ∀ j, InW A B (gEr ν A B s t0 r (z j))) ∧
      (∀ r ∈ Set.Ico a (a + δ), ∀ s t0 : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 →
        (∀ j, InW A B (gEr ν A B s t0 r (z j))) → s ∈ Set.Icc sO.1 sO.2 ∧ t0 ∈ Set.Icc tO.1 tO.2) ∧
      max 0 (sO.2 - sO.1) * max 0 (tO.2 - tO.1) - max 0 (sI.2 - sI.1) * max 0 (tI.2 - tI.1) ≤
        4 * (4096 * |(ν : ℝ)| * Z2 * δ) +
          60 * (512 * |(ν : ℝ)| * Z2 * δ + 16 * |(ν : ℝ)| * Z2 / (A * B)) +
          16 * (4096 * |(ν : ℝ)| * Z2 * δ) * (512 * |(ν : ℝ)| * Z2 * δ + 16 * |(ν : ℝ)| * Z2 / (A * B))

end RootDecomp479
