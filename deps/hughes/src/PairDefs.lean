import RootTargets461
import RootEdges461
import RootZ
import RootA
import EngineH

/-!
# Frozen shared definitions for Pairing (the paper lines 928-940, 1011-1027)

Imports, by name and byte for byte, the frozen files of the closed stages: `RootDefs`, `RootTargets461`
(`RootHyp`, `R`, `E`), `RootEdges461` (`EmptyWindow461`), `RootZ`, `RootA`, `EngineH`. Only definitions; no proofs.

The targets are stated for every function `f` on the arithmetic states with `|f| ≤ S`. The paper's `f_σ`
(eq:endpoint) is one such function with `S = L^C`; it is not needed here and is not defined.
-/

namespace EnginePair

open Reg Count Dirty Engine EngineRoot Matrix

/-- `‖f‖_*^2 = C_*^2 ∑_{(P,G)} |f(P,G)|^2` (line 930). -/
noncomputable def normStar (X : Data) {A B : ℝ} (f : AState X A B → ℂ) : ℝ :=
  C (setup X) ^ 2 * ∑ x : AState X A B, ‖f x‖ ^ 2

/-- `⟨f, M f⟩_* = C_*^2 ∑_x f(x) conj((M f)(x))` (line 930). -/
noncomputable def pairStar (X : Data) {A B : ℝ} (M : Matrix (AState X A B) (AState X A B) ℂ)
    (f : AState X A B → ℂ) : ℂ :=
  ((C (setup X) ^ 2 : ℝ) : ℂ) * ∑ x : AState X A B, f x * (starRingEnd ℂ) (∑ y : AState X A B, M x y * f y)

/-- The closed (eq:momentar): the exact type of the top-level audit's `AuditMomentAR.momentar`
(module `AuditOperator` / `AuditMomentAR`). -/
def MomentAR : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0) (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∀ x, |ψ x| ≤ ψm) → (∀ x, T0 < |x| → ψ x = 0) →
    ν ≠ 0 → 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < E0 →
    E0 + 1 < A0 → 2 * E0 + 2 ≤ κ * K0 → 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat →
    0 < cY → 0 < cθ →
    ∃ Cpos0 : ℝ, ∀ Cpos : ℝ, Cpos0 ≤ Cpos → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (X : Data) (hX : X.K = K0) (k : Kern) (A B : ℝ) (R : ℕ) (Xf : ℝ → ℝ → ℝ → Data),
        RootHyp K0 hK0 c κ θ A0 Cflat cY cθ ηm (Real.log x) ψ X hX k →
        X.J = ⌊Real.log x ^ κ⌋₊ → R = ⌈Real.log x ^ (θ + 2 * κ)⌉₊ →
        x ^ (1 / 6 : ℝ) ≤ A → x ^ (1 / 6 : ℝ) ≤ B →
        (∀ s t0 r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t0 → t0 ≤ 2 → 0 ≤ r → r < 1 →
          IsRootData X ν A B (Cpos * R * k.d0 * k.Y) s t0 r (Xf s t0 r)) →
        ‖momentA X k (Real.log x) A0 ν A B R‖ ≤
          A * B * ((MeasureTheory.volume rootBox).toReal / (Real.pi ^ 2 / 6) + 1) *
            Real.log x ^ (-(2 * (R : ℝ) * E0))

/-- The closed statements of earlier stages that the targets may use. The top-level audit discharges them with the
audited proofs. -/
def Inputs : Prop := Engine.H ∧ EngineRoot.Z ∧ EngineRoot.EmptyWindow461 ∧ MomentAR

end EnginePair
