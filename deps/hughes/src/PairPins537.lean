import PairDefs

namespace EnginePair
open Reg Count Dirty Engine EngineRoot Matrix
open scoped ContDiff

/-- Exact conclusion type copied from the top-level audit's probe theorem PairProbe.momentar,
sha256 c532cfc098755274d9e2d09c269ede1c967f9df00ca4543e98883496cb08814f,
lines 198-214 of the probe, after its three closed-result hypotheses.
No proof, axiom or closed-result assumption is imported. -/
def OwnerMomentType537 : Prop :=
  ∀ (ν : ℤ) (K0 : ℕ) (hK0 : 1 ≤ K0)
    (c κ θ A0 E0 Cflat cY cθ ηm ψm T0 : ℝ) (ψ : ℝ → ℝ)
    (hs : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hcs : HasCompactSupport ψ)
    (hψm : ∀ x, |ψ x| ≤ ψm) (hT0 : ∀ x, T0 < |x| → ψ x = 0)
    (hν : ν ≠ 0) (hc : 2 ≤ c) (hκ : 0 < κ) (hθ : 0 < θ) (hθκ : 2 * θ + 3 * κ < 1) (hE0 : 0 < E0)
    (hA0 : E0 + 1 < A0) (hKE : 2 * E0 + 2 ≤ κ * K0) (hCf : 20 * (K0 + 3 * A0 + E0 + 2) ≤ Cflat)
    (hcY : 0 < cY) (hcθ : 0 < cθ),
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

noncomputable def pinOneF537 (X : Data) : AState X (1/8) 1 → ℂ := fun _ => 1 + 2 * Complex.I
noncomputable def pinOneM537 (X : Data) : Matrix (AState X (1/8) 1) (AState X (1/8) 1) ℂ :=
  fun _ _ => 2 + 3 * Complex.I

noncomputable def pinTwoF537 (X : Data) : AState X (1/8) 3 → ℂ :=
  fun x => if (posA x).2 = 3 then 1 + Complex.I else 2 - Complex.I
noncomputable def pinTwoM537 (X : Data) : Matrix (AState X (1/8) 3) (AState X (1/8) 3) ℂ :=
  fun x y => if (posA x).2 = 3 then
    (if (posA y).2 = 3 then 1 + Complex.I else 2)
  else (if (posA y).2 = 3 then 3 * Complex.I else -1 + 2 * Complex.I)

open Classical in
/-- Conclusions only, with actual nonempty arithmetic state types and normalization 2.
Paper lines 928-930 and 934-940; MomentAR is eq:momentar, lines 1008-1009.
The two finite calculations were independently performed using Fraction and PARI/GP. -/
def Pins537 : Prop :=
  (∃ X : Data,
    X.K = 1 ∧ X.J = 0 ∧ (∀ i, X.band i = {2}) ∧ (∀ i, X.w i = 0) ∧ X.ρ = 0 ∧
    X.Zz.points = {e1} ∧ (∀ z, X.W.w z = (0,1)) ∧
    C (setup X) ^ 2 = 2 ∧
    Fintype.card (AState X (1/8) 1) = 1 ∧
    Fintype.card (AState X (1/8) 3) = 2 ∧
    (∃ x : AState X (1/8) 1, posA x = (2,1)) ∧
    (∃ x y : AState X (1/8) 3, posA x = (2,3) ∧ posA y = (2,5) ∧ x ≠ y) ∧
    normStar X (pinOneF537 X) = 10 ∧
    pairStar X (pinOneM537 X) (pinOneF537 X) = 20 - 30 * Complex.I ∧
    normStar X (pinTwoF537 X) = 14 ∧
    pairStar X (pinTwoM537 X) (pinTwoF537 X) = -20 - 18 * Complex.I) ∧
  (∀ (X : Data) (A B : ℝ) (f : AState X A B → ℂ),
    pairStar X 1 f = (normStar X f : ℂ)) ∧
  MomentAR = OwnerMomentType537

end EnginePair
