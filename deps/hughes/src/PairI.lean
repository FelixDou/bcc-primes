import PairPlanDefs

/-!
# I (the paper line 1013): the interval partition for `P_2/P_1`

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

(a) Locality. A nonzero entry of `𝒦 = KK` between two states forces the window `d0 ≤ D < 2 d0` and
`ψ_1(-(t/Y)/ν) ≠ 0` (the frozen `envNu`), hence `|det(P,Q)| ≤ 2 max(T0,0) |ν| d0 Y`, hence
`|P_2/P_1 - Q_2/Q_1| ≤ 2 max(T0,0) |ν| ℓ` (as `P_1, Q_1 ≥ A`), so the interval indices differ by at most
`2 max(T0,0) |ν| + 1`. Only the support of `ψ_1` enters (the support of `η` is not needed).
(b) `𝒜 = AAnu` vanishes wherever `𝒦` does.
(c) Count. Two positions of the box in one interval have `|det(P,Q)| < 256 d0 Y`, and the solutions `Q`
of `det(P,Q) = j` in the box differ by `m P` with `|m| ≤ 15`; so each interval holds at most
`31 (512 d0 Y + 1)` primitive positions of the box (`≤ 15934 d0 Y` once `d0 Y ≥ 1/2`).
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- I: locality of `KK` and `AAnu` with respect to the intervals, and the number of positions per interval. -/
def I : Prop :=
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B T0 : ℝ) (x y : AState X A B),
    ν ≠ 0 → 0 < A → 0 < k.Y → (∀ u : ℝ, T0 < |u| → k.ψ1 u = 0) →
    KK X k L A0 ν A B x y ≠ 0 →
    ((|ivl k A (posA x) - ivl k A (posA y)| : ℤ) : ℝ) ≤ 2 * max T0 0 * |(ν : ℝ)| + 1) ∧
  (∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B : ℝ) (x y : AState X A B),
    AAnu X k L A0 ν A B x y ≠ 0 → KK X k L A0 ν A B x y ≠ 0) ∧
  (∀ (k : Kern) (A B : ℝ) (j : ℤ), 0 < A → 0 < k.d0 → 0 < k.Y →
    (((boxPts A B).filter (fun P => ivl k A P = j)).card : ℝ) ≤ 31 * (512 * (k.d0 * k.Y) + 1))

end EnginePairPlan
