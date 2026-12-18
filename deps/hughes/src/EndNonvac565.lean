import EndDefs

/-!
# Required non-vacuity in the regime of O

Paper: the paper lines 640 (parameters/cutoffs), 928-947 (states/endpoints),
1029-1035 (dyadic sum). Definitions and statement only; no target proof.
The construction uses no upper bound on N, as in the binding OBody.
-/

namespace EngineEnd
open Reg Count Dirty Engine EngineRoot EnginePair

/-- The fixed smooth cutoff: center 0, inner radius 4, outer radius 5. -/
noncomputable def nonvacPsi565 : ℝ → ℝ :=
  (⟨4, 5, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ))

/-- Every hypothesis of OBody is jointly attained for unbounded positive x,
with two nonzero endpoint values and a nonzero raw entry at one included scale.
The explicit endpoint values 1 are stronger than the required nonvanishing.
No conclusion of O, Bij, KBound, RH, or Inputs is assumed. -/
def NonvacO565 : Prop :=
  ∃ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    (ν = 1 ∧ K0 = 21 ∧ c = 2 ∧ κ = 1 / 10 ∧ θ = 3 / 10 ∧
      A0 = 2 ∧ E0 = 1 / 20 ∧ Cflat = 600 ∧ cY = 1 ∧ cθ = 1 ∧
      ηm = 1 ∧ ψm = 1 ∧ T0 = 5 ∧ ψ = nonvacPsi565) ∧
    ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
    (∀ x, |ψ x| ≤ ψm) ∧ (∀ x, T0 < |x| → ψ x = 0) ∧
    (∀ x, |x| ≤ 4 → ψ x = 1) ∧
    ν ≠ 0 ∧ 2 ≤ c ∧ 0 < κ ∧ 0 < θ ∧ 2 * θ + 3 * κ < 1 ∧ 0 < E0 ∧
    E0 + 1 < A0 ∧ 2 * E0 + 2 ≤ κ * K0 ∧
    20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat ∧ 0 < cY ∧ 0 < cθ ∧
    ∀ xstar : ℝ, ∃ x : ℝ, xstar ≤ x ∧ 2 ≤ x ∧
      ∃ (X : Data) (hX : X.K = K0) (k : Kern) (M N Sa Sb : ℝ)
        (σ : ℕ → ℂ) (α β : ℤ → ℂ) (n : ℕ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k ∧
        X.J = ⌊Real.log x ^ κ⌋₊ ∧
        0 < M ∧ x ^ (1 / 6 : ℝ) ≤ k.Y * M ∧ x ^ (1 / 6 : ℝ) ≤ N ∧
        2 ^ n * k.Y * M ≤ x ^ (2 : ℝ) ∧
        (∀ p : ℕ, ‖σ p‖ = 1) ∧
        (∀ m : ℤ, α m ≠ 0 → M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) ∧
        (∀ m : ℤ, ‖α m‖ ≤ Sa) ∧
        (∀ s : ℤ, β s ≠ 0 → N ≤ (s : ℝ) ∧ (s : ℝ) ≤ 2 * N ∧
          ∀ q : Site X, ¬ ((val q : ℕ) : ℤ) ∣ s) ∧
        (∀ s : ℤ, ‖β s‖ ≤ Sb) ∧
        (∀ G : Finset (Site X), IsG (setup X) G →
          ∀ Dd : ℕ, IsOmission X G Dd → Dd < 2 ^ n) ∧
        Sa = 1 ∧ Sb = 1 ∧ (∀ p : ℕ, σ p = 1) ∧
        ContDiff ℝ (⊤ : ℕ∞) k.η ∧ (∃ y : ℕ, k.Y = 2 ^ y) ∧
        0 < C (setup X) ∧
        ∃ j : ℕ, j < n ∧
          ∃ s t : AState X (2 ^ j * k.Y * M) N,
            fSig X (2 ^ j * k.Y * M) N σ α β s = 1 ∧
            fSig X (2 ^ j * k.Y * M) N σ α β t = 1 ∧
            kNuRaw X (kAt k j) ν (2 ^ j * k.Y * M) N s t ≠ 0

end EngineEnd
