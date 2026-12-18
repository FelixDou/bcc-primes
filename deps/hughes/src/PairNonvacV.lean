import PairDefs

/-!
# V: the required non-vacuity instance of Pairing, in the regime of P

the paper lines 640 (parameters, `η`, `ψ_1`), 216 (start), 928-930 (states, `𝒦^raw`), 1011-1024 (eq:pairing).

Explicit fixed parameters that satisfy every fixed-parameter hypothesis of `PBody` (PairTargetShapes, verbatim):
`ν = 1, K0 = 21, c = 2, κ = 1/10, θ = 3/10, A0 = 2, E0 = 1/20, Cflat = 600, cY = 1, cθ = 1, ηm = 1, ψm = 1,
T0 = 5`, and a smooth compactly supported `ψ` with `ψ = 1` on `[-4, 4]` (line 640). For every `x*` there are `x ≥ x*`
and `X, k, A, B` with every hypothesis of `PBody` that involves `x` (`RootHyp` at `L = log x`, `J = ⌊L^κ⌋`,
`x^(1/6) ≤ A`, `x^(1/6) ≤ B`, `A ≤ x^2`), an omission of an admissible list in the window `[d0, 2 d0)` (so
`EmptyWindow461` does not apply), a nonempty `AState`, and two arithmetic states with a nonzero entry of `kNuRaw`.
Also stated, from lines 640 and 216: `κ < θ`; `η` smooth; `Y` and `d0` powers of 2; the start `f = e^{w_1}` is at
most `exp(L^κ)`; and `C_* > 0`, so that `normStar` and `pairStar` are not identically zero.

No conclusion of P, G, or any closed statement is assumed. Statement only; no proof.
-/

namespace EnginePair

open Reg Count Dirty Engine EngineRoot

/-- V: a joint instance in the regime of `PBody` (and of `MomentAR`), for arbitrarily large `x`. -/
def NonvacV : Prop :=
  ∃ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    -- the explicit values
    (ν = 1 ∧ K0 = 21 ∧ c = 2 ∧ κ = 1 / 10 ∧ θ = 3 / 10 ∧ A0 = 2 ∧ E0 = 1 / 20 ∧ Cflat = 600 ∧
      cY = 1 ∧ cθ = 1 ∧ ηm = 1 ∧ ψm = 1 ∧ T0 = 5) ∧
    -- every fixed-parameter hypothesis of `PBody`, in its order and form
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    (∀ x, |ψ x| ≤ ψm) ∧ (∀ x, T0 < |x| → ψ x = 0) ∧
    ν ≠ 0 ∧ 2 ≤ c ∧ 0 < κ ∧ 0 < θ ∧ 2 * θ + 3 * κ < 1 ∧ 0 < E0 ∧
    E0 + 1 < A0 ∧ 2 * E0 + 2 ≤ κ * K0 ∧ 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat ∧
    0 < cY ∧ 0 < cθ ∧
    -- line 640: `0 < κ < ϑ`, and `ψ_1 = 1` on `[-4, 4]`
    κ < θ ∧ (∀ x, |x| ≤ 4 → ψ x = 1) ∧
    -- the instances, for arbitrarily large `x`
    ∀ xstar : ℝ, ∃ x : ℝ, xstar ≤ x ∧
      ∃ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ),
        -- every hypothesis of `PBody` that involves `x`
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k ∧
        X.J = ⌊Real.log x ^ κ⌋₊ ∧
        x ^ (1 / 6 : ℝ) ≤ A ∧ x ^ (1 / 6 : ℝ) ≤ B ∧ A ≤ x ^ (2 : ℝ) ∧
        -- an omission of an admissible list lies in `[d0, 2 d0)`
        ¬ NoOmissionWindow461 X k ∧
        -- a nonempty state space, and a nonzero entry of `𝒦^raw` (line 930)
        Nonempty (AState X A B) ∧
        (∃ s t : AState X A B, kNuRaw X k ν A B s t ≠ 0 ∧
          ∃ Dd : ℕ, IsOmission X (grpA s) Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) ∧
        -- lines 640, 216: `η` smooth, `Y` and `d0` dyadic, `f = e^{w_1} ≤ exp(L^κ)`; and `C_* > 0`
        ContDiff ℝ (⊤ : ℕ∞) k.η ∧ (∃ j : ℕ, k.Y = 2 ^ j) ∧ (∃ j : ℕ, k.d0 = 2 ^ j) ∧
        BFirst K0 hK0 X hX ≤ Real.exp (Real.log x ^ κ) ∧ 0 < C (setup X)

end EnginePair
