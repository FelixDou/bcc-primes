import PairPlanDefs

/-!
# RH: two consequences of `RootHyp` used by P (the paper lines 1015, 1023; (U1), (U2), (U5))

Imports the frozen `PairPlanDefs` by name. Statement only; no proof.

(a) Disjoint bands (needed by N): under `RootHyp` (through `BHyp`: band `i` is the primes of
`(e^{w_i}, e^{c w_i}]`, `8 c w_i ≤ w_{i+1}`, `Cflat log L ≤ w_i`), with `c ≥ 2`, `Cflat > 0`, `L > 1`, a prime
fixes its site.
(b) Omission sizes (replaces the hypothesis `log d0 ≪ J L^θ` of (U2)): an omission product `D` of an admissible
list satisfies `1 ≤ D ≤ exp(K (J+1) L^θ)`, since its primes lie in the bands and `c w_i ≤ L^θ`. An omission in
the window `[d0, 2 d0)` thus gives `1/2 < d0` and `log d0 ≤ K (J+1) L^θ`.
-/

namespace EnginePairPlan

open Reg Count Dirty Engine EngineRoot EnginePair Matrix

/-- RH: disjoint bands and the size of omission products, from `RootHyp`. -/
def RH : Prop :=
  ∀ (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 Cflat cY cθ ηm L : ℝ) (ψ : ℝ → ℝ) (X : Data) (hX : X.K = K0)
    (k : Kern),
    RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm L ψ X hX k →
    (2 ≤ c → 0 < Cflat → 1 < L → ∀ q q' : Site X, val q = val q' → q = q') ∧
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd →
      1 ≤ Dd ∧ (Dd : ℝ) ≤ Real.exp ((X.K : ℝ) * ((X.J : ℝ) + 1) * L ^ θ))

end EnginePairPlan
