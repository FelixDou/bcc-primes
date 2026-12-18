import PairPlanDefs

/-!
# Par (the paper lines 1015, 1023): `(max_j #_j)^(1/(2R)) ≤ e` at `R = ⌈L^(θ+2κ)⌉`, explicit threshold

Imports the frozen `PairPlanDefs` by name (for the namespace only). Statement only; no proof.

With `λ = θ + 2κ` and `δ = (θ+κ)/2`, and `L ≥ parL0 = max(2, 20^(1/λ), (4K0)^(1/κ), (2cθ)^(1/(2κ)),
(4 K0 5^δ/δ)^(1/δ))`: `log(31·514) ≤ L^λ/2`, `2 K0 L^(κ+θ) ≤ L^λ/2`, `cθ L^θ ≤ L^λ/2` and
`2 K0 L^κ log(5L) ≤ L^λ/2` (from `log y < y^δ/δ`), so with `log d0 ≤ K0 (J+1) L^θ` (an omission in the window,
node RH), `log Y ≤ cθ L^θ` (RootHyp), `log A ≤ 2L` (`A ≤ x^2`), `J ≤ L^κ` and `log_2(16A) ≤ 5L`, the block size
`31 (512 d0 Y + 1) (log_2 (16 A))^(K0 (J+1))` (nodes I and H) is at most `e^(2R)`. Also `R ≥ 2`.
-/

namespace EnginePairPlan

/-- The explicit threshold for `L = log x`. -/
noncomputable def parL0 (K0 : ℕ) (κ θ cθ : ℝ) : ℝ :=
  max (max 2 ((20 : ℝ) ^ (1 / (θ + 2 * κ))))
    (max (max ((4 * (K0 : ℝ)) ^ (1 / κ)) ((2 * cθ) ^ (1 / (2 * κ))))
      ((4 * (K0 : ℝ) * (5 : ℝ) ^ ((θ + κ) / 2) / ((θ + κ) / 2)) ^ (1 / ((θ + κ) / 2))))

/-- Par: the block size is at most `exp(2R)` beyond the explicit threshold, and `R ≥ 2`. -/
def Par : Prop :=
  ∀ (K0 : ℕ) (κ θ cθ L d0 Y A : ℝ) (J R : ℕ),
    1 ≤ K0 → 0 < κ → 0 < θ → 0 < cθ → parL0 K0 κ θ cθ ≤ L →
    J = ⌊L ^ κ⌋₊ → R = ⌈L ^ (θ + 2 * κ)⌉₊ →
    1 / 2 < d0 → Real.log d0 ≤ (K0 : ℝ) * ((J : ℝ) + 1) * L ^ θ →
    1 ≤ Y → Real.log Y ≤ cθ * L ^ θ →
    1 ≤ A → Real.log A ≤ 2 * L →
    2 ≤ R ∧
      31 * (512 * (d0 * Y) + 1) * Real.logb 2 (16 * A) ^ (K0 * (J + 1)) ≤ Real.exp (2 * (R : ℝ))

end EnginePairPlan
