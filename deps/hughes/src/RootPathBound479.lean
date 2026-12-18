import RootDecompDefs479

namespace RootDecomp479
open Reg Count Dirty Engine EngineRoot Matrix

/-- Frozen PathBound; source/hypothesis/edge map and proof price: REPORT479.md. -/
def PathBound : Prop :=
  ∀ (ν : ℤ) (T0 Cpos : ℝ) (k : Kern) (A B : ℝ) (R : ℕ),
    (∀ x, T0 < |x| → k.ψ1 x = 0) → 32 + 1024 * (|(ν : ℝ)| + 1) * max T0 0 ≤ Cpos →
    1 ≤ k.Y → 0 < A → 1 ≤ R →
    PathBoundAt ν k A B (Cpos * R * k.d0 * k.Y) R

end RootDecomp479
