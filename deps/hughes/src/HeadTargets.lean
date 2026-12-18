import HeadDefs

/-!
# Target shapes for Headline (the paper lines 881-902, 947, 1029-1037)

`Split` is exact. `H := Inputs → HBody` is the display of line 1037 with explicit error terms.
-/

namespace EngineHead

open Reg Count Dirty Engine EngineRoot EnginePair EngineEnd

/-- Split (line 885-898, the exact part of (eq:split-maj)): `Q^ξ - Q^{ξ,maj}` is the coprime sum of the full
`𝒟(a,b)` plus the terms with `(a,b) > 1`. For coprime `a, b` the condition of line 883 is
`bmk - ars = ν(a-b)`; positivity of the common quotient uses `|ν| < MN` on the supports. -/
def Split : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
    0 < M → 0 < N → (|ν| : ℝ) < M * N →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ)) → (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ)) →
    QXi X k ν M N ξ α β - QMaj X k L A0 ν M N ξ α β =
      copSum X k L A0 ν M N ξ α β + gcdSum X k L A0 ν M N ξ α β

/-- HBody (line 1037): `Q_Y^ξ - Q_Y^{ξ,maj} ≪ XY (S_α S_β)^2 L (L^{-E0} + L^{3A0+3} f^{-1/3} + x^{-1/4000})`.
Beyond the hypotheses of `OBodyIn`: a lower bound `v0` for the `V_i` (U1), `MN ≤ x^2`, `x^{1/6} ≤ M`,
`ξ` in the unit disc on primes, and `β` supported on `Z`-sifted integers, `Z = exp(L^{1-κ})`. The number of
dyadic scales is not a parameter here. -/
def HBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 v0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ → 0 < v0 →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        (∀ i : Fin X.K, v0 ≤ Vb X i) →
        x ^ (1 / 6 : ℝ) ≤ M → x ^ (1 / 6 : ℝ) ≤ N → M * N ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (Real.log x ^ (1 - κ)) → ¬ (p : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        ‖QXi X k ν M N ξ α β - QMaj X k (Real.log x) A0 ν M N ξ α β‖ ≤
          Ch * (k.Y * M * N) * (Sa * Sb) ^ 2 * Real.log x * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0 + 3) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- H: `HBody` from the closed inputs, which the top-level audit discharges with the audited proofs. -/
def H : Prop := Inputs → HBody

end EngineHead
