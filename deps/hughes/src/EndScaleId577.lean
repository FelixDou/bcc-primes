import EndBijShared577

namespace EngineEndPlan
open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/- Paper lines 655, 889-947, 1031; extracted from the n43 draft. -/
open Classical in
def ScaleId : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (j : ℕ),
    ν ≠ 0 → 0 < k.Y → 0 < M → 0 < N →
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    (∀ p : ℕ, ‖σ p‖ = 1) →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
    pairStar X (KK X (kAt k j) L A0 ν (2 ^ j * k.Y * M) N) (fSig X (2 ^ j * k.Y * M) N σ α β) =
      scaleSum X k L A0 ν M N σ α β j

end EngineEndPlan
