import RootTargets461

namespace EngineRoot
open Reg Count Dirty Engine

/-- A bounded compactly supported cutoff, chosen only for non-vacuity. -/
noncomputable def nonvacPsi461 (z : ℝ) : ℝ := if |z| ≤ 1 then 1 else 0

/-- A cutoff on [1,4], chosen only for non-vacuity. -/
noncomputable def nonvacEta461 (z : ℝ) : ℝ := if 1 ≤ z ∧ z ≤ 4 then 1 else 0

/-- Joint satisfiability of every R and E premise for the fixed allowed values
ν=K0=1, c=2, κ=1/100, θ=2/5, A0=1, Cflat=2, cY=cθ=ηm=ψm=T0=1.
The same instances have a raw nonzero entry and a bad arithmetic state.
No conclusion of R or E is assumed. Cpos is arbitrary above 1 and x is unbounded. -/
def JointNonvac461 : Prop :=
  (1 : ℤ) ≠ 0 ∧ 1 ≤ (1 : ℕ) ∧ (2 : ℝ) ≤ 2 ∧
  (0 : ℝ) < 1 / 100 ∧ (0 : ℝ) < 2 / 5 ∧ 2 * (2 / 5 : ℝ) + 3 * (1 / 100 : ℝ) < 1 ∧
  (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 2 ∧ 30 * (1 / 100 : ℝ) * (1 : ℕ) + 1 ≤ (2 : ℝ) ∧
  (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
  (∀ z : ℝ, |nonvacPsi461 z| ≤ 1) ∧ (∀ z : ℝ, 1 < |z| → nonvacPsi461 z = 0) ∧
  ∀ Cpos : ℝ, 1 ≤ Cpos → ∀ xstar : ℝ,
    ∃ (x : ℝ) (X : Data) (hX : X.K = 1) (k : Kern) (A B : ℝ) (n : ℕ)
      (Xf : ℝ → ℝ → ℝ → Data),
      xstar ≤ x ∧ Real.exp 1 ≤ x ∧ X.J = ⌊Real.log x ^ (1 / 100 : ℝ)⌋₊ ∧
      n = ⌈Real.log x ^ ((2 / 5 : ℝ) + 2 * (1 / 100 : ℝ))⌉₊ ∧
      RootHyp 1 (Nat.le_refl 1) 2 (1 / 100) (2 / 5) 1 2 1 1 1 (Real.log x)
        nonvacPsi461 X hX k ∧
      k.η = nonvacEta461 ∧
      1 ≤ n ∧ (n : ℝ) ≤ Real.log x ^ ((2 / 5 : ℝ) + 2 * (1 / 100 : ℝ)) + 1 ∧
      x ^ (1 / 6 : ℝ) ≤ A ∧ x ^ (1 / 6 : ℝ) ≤ B ∧
      (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
        IsRootData X 1 A B (Cpos * n * k.d0 * k.Y) s t0 r (Xf s t0 r)) ∧
      (∃ (G : Finset (Site X)) (Dd : ℕ),
        IsG (setup X) G ∧ IsOmission X G Dd ∧ k.d0 ≤ (Dd : ℝ) ∧ (Dd : ℝ) < 2 * k.d0) ∧
      Nonempty (AState X A B) ∧
      (∃ a b : AState X A B, kNuRaw X k 1 A B a b ≠ 0 ∧ ¬ GoodA X k 1 (posA a) (grpA a))

end EngineRoot
