import PairDefs

/-! Target shapes for Pairing. -/

namespace EnginePair

open Reg Count Dirty Engine EngineRoot Matrix

/-- N: (eq:fnorm) for every bounded `f`, when a prime fixes its site (the bands are disjoint). -/
def N : Prop :=
  ∃ Cn : ℝ, ∀ (X : Data) (A B S : ℝ) (f : AState X A B → ℂ),
    1 ≤ A → 1 ≤ B → (∀ q q' : Site X, val q = val q' → q = q') → (∀ x, ‖f x‖ ≤ S) →
    normStar X f ≤ Cn * A * B * S ^ 2

/-- G: (eq:goodremoved), exact form: removing the good-state restriction costs at most `S^2` times the two
edge masses of (eq:rootedge). -/
def G : Prop :=
  ∀ (X : Data) (k : Kern) (L A0 : ℝ) (ν : ℤ) (A B S : ℝ) (f : AState X A B → ℂ),
    (∀ x, ‖f x‖ ≤ S) →
    ‖pairStar X (KK X k L A0 ν A B) f - pairStar X (AAnu X k L A0 ν A B) f‖ ≤
      S ^ 2 * (edgeMass X k ν A B (kNuRaw X k ν A B) + edgeMass X k ν A B (kNuComp X k L A0 ν A B))

/-- PBody: (eq:pairing) for every bounded `f`. This is the statement to audit against the paper. -/
def PBody : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Cp x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (AAnu X k (Real.log x) A0 ν A B) f‖ ≤
          Cp * (A * B) * S ^ 2 * Real.log x ^ (-E0)

/-- P: `PBody` from the closed inputs, which the top-level audit discharges with the audited proofs. -/
def P : Prop := Inputs → PBody

end EnginePair
