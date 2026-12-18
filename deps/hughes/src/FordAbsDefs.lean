import ZsDefs

/-!
# Ford's bound in both half-planes (ZetaSum; the paper lines 1096-1097)

The stage goal: "Ford's theorem is stated for t ≥ 3 in the upper half-plane; use the conjugate symmetry of zeta
for the lower." `FordAbs` is that step. `FordUniform` is the form used on the contour of the Perron route
(Re s ≥ 1 - δ₁): the exponent `4.45 (1-σ)^{3/2}` is replaced by `4.45 δ₁^{3/2}` and `(log |τ|)^{2/3}` by `log |τ|`.
Both take the named input `FordZeta` as a hypothesis.
-/

namespace ArcsZSF

open Complex

/-- From `FordZeta`: for `3 ≤ |τ|` and `1/2 ≤ σ ≤ 1`, `‖ζ(σ + iτ)‖ ≤ 76.2 |τ|^{4.45 (1-σ)^{3/2}} (log |τ|)^{2/3}`. -/
def FordAbs : Prop :=
  ArcsZS.FordZeta → ∀ σ τ : ℝ, 3 ≤ |τ| → 1 / 2 ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      76.2 * |τ| ^ (4.45 * (1 - σ) ^ (3 / 2 : ℝ)) * Real.log |τ| ^ (2 / 3 : ℝ)

/-- From `FordZeta`: for `0 ≤ δ₁ ≤ 1/2`, `1 - δ₁ ≤ σ ≤ 1` and `3 ≤ |τ|`,
`‖ζ(σ + iτ)‖ ≤ 76.2 |τ|^{4.45 δ₁^{3/2}} log |τ|`. -/
def FordUniform : Prop :=
  ArcsZS.FordZeta → ∀ δ₁ σ τ : ℝ, 0 ≤ δ₁ → δ₁ ≤ 1 / 2 → 3 ≤ |τ| → 1 - δ₁ ≤ σ → σ ≤ 1 →
    ‖riemannZeta ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ 76.2 * |τ| ^ (4.45 * δ₁ ^ (3 / 2 : ℝ)) * Real.log |τ|

end ArcsZSF
