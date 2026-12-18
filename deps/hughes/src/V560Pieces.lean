import PairDefs

/-!
# Pieces of V (n30, `EnginePair.NonvacV`), seat unit

the paper lines 640 (parameters, `η`, `ψ_1`), 216 (start), 928-930 (states, `𝒦^raw`), 1011-1024.
Fresh namespace `V560`. Imports n16 `PairDefs` by name. Statements only; no proofs.

The root `EnginePair.NonvacV` follows from the three pieces below by instantiating the pinned parameters
`ν = 1, K0 = 21, c = 2, κ = 1/10, θ = 3/10, A0 = 2, E0 = 1/20, Cflat = 600, cY = cθ = ηm = ψm = 1, T0 = 5`.

* `Bump` : a smooth compactly supported `ψ` with `|ψ| ≤ 1`, `ψ = 0` off `[-5,5]`, `ψ = 1` on `[-4,4]`, and a
 smooth `η` with `|η| ≤ 1`, `η = 0` off `[1,4]`, `η ≠ 0` on `(1,4)`.
* `ScaleOK x J e` : the numerical interface. With `L = log x`, `w_i = e_i log 2` (so `e^{w_i} = 2^{e_i}`):
 `J = ⌊L^{1/10}⌋`, `J ≤ L^{1/10}`, `600 log L ≤ w_i`, `16 e_i ≤ e_{i+1}`, `2 w_i ≤ L^{3/10}`,
 `J + 22 ≤ e_0` (room for a Bertrand chain of `J+1` primes and one balancing prime in band 0),
 `2 (∑ e_i) log 2 ≤ L^{3/10}` (for `log Y`), `w_0 ≤ L^{1/10}` (the start, line 216), and
 `2^{100 (J+2) ∑ e_i + 1} ≤ x` (for `A ≤ x^2`).
* `Scale` : good scales exist for arbitrarily large `x`.
* `Construct` : from any `ψ, η` with the stated properties and any good scale `(x, J, e)`, the instance
 `X, k, A, B` with every `x`-dependent conjunct of `NonvacV` at the pinned parameters.
-/

namespace V560

open Reg Count Dirty Engine EngineRoot EnginePair

/-- The two smooth cutoffs (line 640). -/
def Bump : Prop :=
  ∃ ψ η : ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ (∀ u, |ψ u| ≤ 1) ∧ (∀ u, 5 < |u| → ψ u = 0) ∧
    (∀ u, |u| ≤ 4 → ψ u = 1) ∧
    ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ u, |η u| ≤ 1) ∧ (∀ u, (u < 1 ∨ 4 < u) → η u = 0) ∧
    (∀ u, 1 < u → u < 4 → η u ≠ 0)

/-- The numerical interface between `Scale` and `Construct`. -/
def ScaleOK (x : ℝ) (J : ℕ) (e : Fin 21 → ℕ) : Prop :=
  J = ⌊Real.log x ^ (1 / 10 : ℝ)⌋₊ ∧ (J : ℝ) ≤ Real.log x ^ (1 / 10 : ℝ) ∧
  (∀ i, 600 * Real.log (Real.log x) ≤ (e i : ℝ) * Real.log 2) ∧
  (∀ i j : Fin 21, (i : ℕ) + 1 = j → 16 * e i ≤ e j) ∧
  (∀ i, 2 * ((e i : ℝ) * Real.log 2) ≤ Real.log x ^ (3 / 10 : ℝ)) ∧
  J + 22 ≤ e 0 ∧
  2 * (∑ i, (e i : ℝ)) * Real.log 2 ≤ Real.log x ^ (3 / 10 : ℝ) ∧
  (e 0 : ℝ) * Real.log 2 ≤ Real.log x ^ (1 / 10 : ℝ) ∧
  (2 : ℝ) ^ (100 * (J + 2) * (∑ i, e i) + 1) ≤ x

/-- Good scales for arbitrarily large `x`. -/
def Scale : Prop :=
  ∀ xstar : ℝ, ∃ x : ℝ, xstar ≤ x ∧ ∃ (J : ℕ) (e : Fin 21 → ℕ), ScaleOK x J e

/-- The arithmetic instance from cutoffs and a good scale, at the pinned parameters of `NonvacV`. -/
def Construct : Prop :=
  ∀ (ψ η : ℝ → ℝ), (∀ u, |u| ≤ 4 → ψ u = 1) →
    ContDiff ℝ (⊤ : ℕ∞) η → (∀ u, |η u| ≤ 1) → (∀ u, (u < 1 ∨ 4 < u) → η u = 0) →
    (∀ u, 1 < u → u < 4 → η u ≠ 0) →
    ∀ (x : ℝ) (J : ℕ) (e : Fin 21 → ℕ), ScaleOK x J e →
      ∃ (X : Data) (hX : X.K = 21) (k : Kern) (A B : ℝ),
        RootHyp 21 (by norm_num) 2 (1 / 10) (3 / 10) 2 600 1 1 1 (Real.log x) ψ X hX k ∧
        X.J = ⌊Real.log x ^ (1 / 10 : ℝ)⌋₊ ∧
        x ^ (1 / 6 : ℝ) ≤ A ∧ x ^ (1 / 6 : ℝ) ≤ B ∧ A ≤ x ^ (2 : ℝ) ∧
        ¬ NoOmissionWindow461 X k ∧
        Nonempty (AState X A B) ∧
        (∃ s t : AState X A B, kNuRaw X k 1 A B s t ≠ 0 ∧
          ∃ Dd : ℕ, IsOmission X (grpA s) Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) ∧
        ContDiff ℝ (⊤ : ℕ∞) k.η ∧ (∃ j : ℕ, k.Y = 2 ^ j) ∧ (∃ j : ℕ, k.d0 = 2 ^ j) ∧
        BFirst 21 (by norm_num) X hX ≤ Real.exp (Real.log x ^ (1 / 10 : ℝ)) ∧ 0 < C (setup X)

end V560
