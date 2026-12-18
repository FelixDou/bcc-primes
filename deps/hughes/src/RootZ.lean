import RootDefs

namespace EngineRoot
open Reg Count Dirty Engine

def Z : Prop :=
  (∀ (ν : ℤ) (A B T s t0 r : ℝ), ν ≠ 0 → 0 < A → 0 < B → 1 ≤ T → 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 →
    0 ≤ r → r < 1 →
    e1 ∈ Zset ν A B T s t0 r ∧ (∀ z ∈ Zset ν A B T s t0 r, Primitive z) ∧
    (∀ z ∈ Zset ν A B T s t0 r, ∀ z' ∈ Zset ν A B T s t0 r,
      (1 : ℝ) / 16 ≤ tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ∧
        tau ((ν : ℝ) * r) z' / tau ((ν : ℝ) * r) z ≤ 16) ∧
    ∀ X : Data, ∃ Xr : Data, IsRootData X ν A B T s t0 r Xr) ∧
  (∀ (X : Data) (ν : ℤ) (A B T s t0 r : ℝ) (Xr Xr' : Data) (k : Kern) (R : ℕ),
    IsRootData X ν A B T s t0 r Xr → IsRootData X ν A B T s t0 r Xr' → sumG Xr k R = sumG Xr' k R)

end EngineRoot
