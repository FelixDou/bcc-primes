import EndDefs

/-! Target shapes for Endpoint. Statements only; no proofs. -/

namespace EngineEnd

open Reg Count Dirty Engine EngineRoot EnginePair

/-- Bij (lines 934-947 and 1031): the bijection between pairs of joined states and the data
`(D-list, a, b, m, k, r, s)`, summed over the dyadic scales. An exact identity. -/
def Bij : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (M N : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
    ν ≠ 0 → 0 < k.Y → 0 < M → 0 < N →
    (∀ q q' : Site X, val q = val q' → q = q') →
    (∀ u : ℝ, k.η u ≠ 0 → 1 ≤ u ∧ u ≤ 4) → (∀ u : ℝ, |u| ≤ 4 → k.ψ1 u = 1) →
    (∀ p : ℕ, ‖σ p‖ = 1) →
    (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
    (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
    (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
    opSum X k L A0 ν M N σ α β n = pairSum X k L A0 ν M N σ α β

/-- W (line 1035): `0 ≤ w ≤ 1` and the union bound for `1 - w(a,b)`, exact form. -/
def W : Prop :=
  ∀ (X : Data) (a b : Tup X),
    0 ≤ wAB X a b ∧ wAB X a b ≤ 1 ∧
    1 - wAB X a b ≤ ∑ i : Fin X.K,
      ((X.J : ℝ) * (1 / ((a i).1 * Vb X i) + 1 / ((b i).1 * Vb X i)) +
        (X.J : ℝ) * ((X.J : ℝ) - 1) / 2 * ∑ p ∈ P X i, (1 / ((p : ℝ) * Vb X i)) ^ 2)

/-- OBody: the operator side of the headline (lines 1024-1035). The coprime sum with the weights `w(a,b)`
is bounded by the number of dyadic scales times the operator bound. -/
def OBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) → (∀ x, |x| ≤ 4 → ψ x = 1) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ch x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ) (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        0 < M → x ^ (1 / 6 : ℝ) ≤ k.Y * M → x ^ (1 / 6 : ℝ) ≤ N → 2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) →
        (∀ p : ℕ, ‖σ p‖ = 1) →
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) → (∀ m : ℤ, ‖α m‖ ≤ Sa) →
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧ ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) →
        (∀ s : ℤ, ‖β s‖ ≤ Sb) →
        (∀ G : Finset (Site X), IsG (setup X) G → ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) →
        ‖pairSum X k (Real.log x) A0 ν M N σ α β‖ ≤
          Ch * (n : ℝ) * (k.Y * M * N) * (Sa * Sb) ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

/-- O: `OBody` from the closed inputs, which the top-level audit discharges with the audited proofs. -/
def O : Prop := Inputs → OBody

end EngineEnd
