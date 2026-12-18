import AuditPairInputs
import AuditPair
import PairProbeK

/-!
Outside audit of Pairing, part 2: the operator bound for `𝒦` on bounded functions.
`PairProbe.kbound` takes Inputs, P, G, E as hypotheses; here they are the audited proofs.
-/

open Reg Count Dirty Engine EngineRoot EnginePair

namespace AuditOperator

/-- (eq:pairing) for every bounded `f`, with no hypothesis left. -/
theorem pbody : EnginePair.PBody := AuditPair.n19 AuditPairInputs.inputs

/-- The operator bound, written out: `|⟨f, 𝒦 f⟩_*| ≤ Ck A B S² (L^(-E0) + L^(3A0) f^(-1/3) + x^(-1/4000))`. -/
def KBound : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Ck x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B S : ℝ) (f : AState X A B → ℂ),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B → A ≤ x ^ (2 : ℝ) →
        (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (KK X k (Real.log x) A0 ν A B) f‖ ≤
          Ck * (A * B) * S ^ 2 * (Real.log x ^ (-E0) +
            (Real.log x ^ (3 * A0) * BFirst K0 hK0 X hX ^ (-(1 / 3 : ℝ)) + x ^ (-(1 / 4000 : ℝ))))

theorem kbound : KBound :=
  PairProbe.kbound AuditPairInputs.inputs AuditPair.n19 AuditPair.n17 AuditRoot.n16

/-- V is consumed: at the parameters of `AuditPair.n30`, the hypotheses of `pbody` hold for arbitrarily large
`x` on a nonempty state space with a nonzero entry of `𝒦^raw`, and `pbody` applies there. -/
theorem vuse : ∃ (ν : ℤ) (A0 E0 Cp : ℝ), ∀ xstar : ℝ, ∃ x : ℝ, xstar ≤ x ∧
    ∃ (X : Data) (k : Kern) (A B : ℝ), Nonempty (AState X A B) ∧
      (∃ s t : AState X A B, kNuRaw X k ν A B s t ≠ 0) ∧
      ∀ (S : ℝ) (f : AState X A B → ℂ), (∀ y, ‖f y‖ ≤ S) →
        ‖pairStar X (AAnu X k (Real.log x) A0 ν A B) f‖ ≤ Cp * (A * B) * S ^ 2 * Real.log x ^ (-E0) := by
  obtain ⟨ν, K0, hK0, c, κ, θ, A0, E0, Cflat, cY, cθ, ηm, ψm, T0, ψ, -, hs, hcs, hψm, hT0, hν, hc, hκ, hθ,
    hθκ, hE0, hA0, hKE, hCf, hcY, hcθ, -, -, hinst⟩ := AuditPair.n30
  obtain ⟨Cp, x0, hp⟩ := pbody ν K0 hK0 c κ θ A0 E0 Cflat cY cθ ηm ψm T0 ψ hs hcs hψm hT0 hν hc hκ hθ hθκ
    hE0 hA0 hKE hCf hcY hcθ
  refine ⟨ν, A0, E0, Cp, fun xstar => ?_⟩
  obtain ⟨x, hx, X, hX, k, A, B, hH, hJ, hA, hB, hAu, -, hne, ⟨s, t, hst, -⟩, -⟩ := hinst (max xstar x0)
  exact ⟨x, le_trans (le_max_left _ _) hx, X, k, A, B, hne, ⟨s, t, hst⟩,
    fun S f hf => hp x (le_trans (le_max_right _ _) hx) X hX k A B S f hH hJ hA hB hAu hf⟩

end AuditOperator
