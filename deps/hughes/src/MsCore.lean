import MsPlan

/-!
# Mellin: shared definitions of the analytic-core chain (the paper lines 857-867)

Definitions only, plus one pin `Prop` (`CorePins`). No proofs. Imports the frozen `MsPlan` (n24-n28), hence
`MsTargets` (n7 `Mstt`, n9 `Mellin`, n10 `MuKF`) and `MsDefs` (n6). Nothing from those files is redefined.
These are the objects of route n43, unchanged, plus `Hq`.

* `wt h x`: the cutoff `w_h(x)` (`1` on `(0,1]`, linear down to `0` on `[1, 1+h]`, `0` after, `0` for `x ≤ 0`).
* `ker h s = ((1+h)^{s+1} - 1)/(h s (s+1))`: the Mellin transform of `w_h`.
* `mc χ t n = μ(n) χ(n) n^{-it}`; `pre χ t y = ∑_{1 ≤ n ≤ y} mc χ t n` (the paper's `M_t(y)`);
 `smo χ t h y = ∑_{1 ≤ n ≤ (1+h)y} mc χ t n w_h(n/y)`.
* `invL χ t s = L(s + it, χ)⁻¹` (Mstt); `invZ = ζ⁻¹` updated to `0` at `s = 1` (MuKF).
* `FG G h y s = G(s) y^s W_h(s)`; `vertG` (vertical side), `horizG` (bottom minus top horizontal sides).
* `dlt q X`: `δ` of line 859, exactly the expression in frozen `ArcsMSPlan.InvL`.
* `hp`, `Tp`, `T1p`, `alp`, `sig1`: the parameters `h = L^{-A}`, `T = L^{2A+C1+1}`, `T_1 = L^{2A+C1+2}`,
 `α = 1 + 1/log y`, `σ₁ = 1 - δ/4`, with `L = log X`.
* `err`: the total error of the smoothed Perron step.
* `InvLAt A C1 C X0`: the bound package that frozen `InvL` gives for one `A`.
* `Hq q X = log(q+2) + log(3X)`: the envelope parameter `H` of the InvL proof (n35).
-/

namespace ArcsMSCore

open ArcsMS Complex Finset

/-- The cutoff `w_h`. -/
noncomputable def wt (h x : ℝ) : ℝ :=
  if 0 < x then (max (1 + h - x) 0 - max (1 - x) 0) / h else 0

/-- `W_h(s) = ((1+h)^{s+1} - 1)/(h s (s+1))`. -/
noncomputable def ker (h : ℝ) (s : ℂ) : ℂ :=
  (((1 + h : ℝ) : ℂ) ^ (s + 1) - 1) / ((h : ℂ) * s * (s + 1))

/-- `μ(n) χ(n) n^{-it}`. -/
noncomputable def mc {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n * (n : ℂ) ^ (-((t : ℂ) * I))

/-- The paper's `M_t(y) = ∑_{1 ≤ n ≤ y} μ(n) χ(n) n^{-it}`. -/
noncomputable def pre {q : ℕ} (χ : DirichletCharacter ℂ q) (t y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊y⌋₊, mc χ t n

/-- The smoothed sum `∑_{1 ≤ n ≤ (1+h) y} μ(n) χ(n) n^{-it} w_h(n/y)`. -/
noncomputable def smo {q : ℕ} (χ : DirichletCharacter ℂ q) (t h y : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊(1 + h) * y⌋₊, mc χ t n * ((wt h ((n : ℝ) / y) : ℝ) : ℂ)

/-- Mstt's reciprocal: `s ↦ L(s + it, χ)⁻¹`. -/
noncomputable def invL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) : ℂ :=
  (DirichletCharacter.LFunction χ (s + (t : ℂ) * I))⁻¹

/-- MuKF's reciprocal: `ζ⁻¹` with the value `0` at `s = 1` (the holomorphic one). -/
noncomputable def invZ (s : ℂ) : ℂ :=
  Function.update (fun s : ℂ => (riemannZeta s)⁻¹) 1 0 s

/-- The integrand `G(s) y^s W_h(s)`. -/
noncomputable def FG (G : ℂ → ℂ) (h y : ℝ) (s : ℂ) : ℂ := G s * (y : ℂ) ^ s * ker h s

/-- The vertical side `∫_{-T}^{T} FG(σ + iv) dv`. -/
noncomputable def vertG (G : ℂ → ℂ) (σ h y T : ℝ) : ℂ :=
  ∫ v in -T..T, FG G h y ((σ : ℂ) + (v : ℂ) * I)

/-- The horizontal sides (bottom minus top), in the form of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with corners `σ₁ - iT`, `α + iT`. -/
noncomputable def horizG (G : ℂ → ℂ) (σ₁ α h y T : ℝ) : ℂ :=
  (∫ x in σ₁..α, FG G h y ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
    ∫ x in σ₁..α, FG G h y ((x : ℂ) + (T : ℂ) * I)

/-- `δ` of line 859, exactly the expression in frozen `ArcsMSPlan.InvL`. -/
noncomputable def dlt (q : ℕ) (X : ℝ) : ℝ :=
  1 / (10.5 * Real.log ((q : ℝ) + 2) + 61.5 * Real.log (3 * X) ^ (2 / 3 : ℝ) *
    Real.log (Real.log (3 * X)) ^ (1 / 3 : ℝ))

/-- `h = L^{-A}`. -/
noncomputable def hp (A X : ℝ) : ℝ := Real.log X ^ (-A)
/-- `T = L^{2A + C1 + 1}` (raised from the paper's `L^{A + C1 + 1}`; see the budget in n38/n43). -/
noncomputable def Tp (A C1 X : ℝ) : ℝ := Real.log X ^ (2 * A + C1 + 1)
/-- `T_1 = L^{2A + C1 + 2}`. -/
noncomputable def T1p (A C1 X : ℝ) : ℝ := Real.log X ^ (2 * A + C1 + 2)
/-- `α = 1 + 1/log y`. -/
noncomputable def alp (y : ℝ) : ℝ := 1 + 1 / Real.log y
/-- `σ₁ = 1 - δ/4`. -/
noncomputable def sig1 (q : ℕ) (X : ℝ) : ℝ := 1 - dlt q X / 4

/-- The total error: smoothing, truncation, left side, horizontal sides. -/
noncomputable def err (h T α σ₁ B y : ℝ) : ℝ :=
  (h * y + 1) + 32 * (1 + 1 / (α - 1)) * y ^ α / (h * T) +
    1 / (2 * Real.pi) * (16 * Real.pi * B * y ^ σ₁ / h +
      32 * (α - σ₁) * B * y ^ α / (h * (1 + T ^ 2)))

/-- The bound package delivered by frozen `InvL` (n26) for one `A`, with explicit constants. -/
def InvLAt (A C1 C X0 : ℝ) : Prop :=
  ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log X ^ A →
    ∀ σ τ : ℝ, 1 - dlt q X / 4 ≤ σ → 11 ≤ |τ| → |τ| ≤ 2 * X →
      DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I) ≠ 0 ∧
      ‖(DirichletCharacter.LFunction χ ((σ : ℂ) + (τ : ℂ) * I))⁻¹‖ ≤ C * Real.log X ^ C1

/-- `H = log(q+2) + log(3X)`, the envelope parameter of the InvL proof (n35). -/
noncomputable def Hq (q : ℕ) (X : ℝ) : ℝ := Real.log ((q : ℝ) + 2) + Real.log (3 * X)

/-- Pins for the definitions above: values of `wt` on each piece, of `ker` at `h = 1, s = 1`, of `Tp` at
`X = e`, of `invZ` at `1`, the empty and the one-term `pre`, and `Hq` at `q = 1, X = 1`. -/
def CorePins : Prop :=
  wt 1 (1 / 2) = 1 ∧ wt 1 (3 / 2) = 1 / 2 ∧ wt 1 3 = 0 ∧ wt 1 0 = 0 ∧ wt 2 (-1) = 0 ∧
  ker 1 1 = 3 / 2 ∧ Tp 1 0 (Real.exp 1) = 1 ∧ hp 2 (Real.exp 1) = 1 ∧ invZ 1 = 0 ∧
  (∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ), pre χ t (1 / 2) = 0) ∧
  (∀ (χ : DirichletCharacter ℂ 1) (t : ℝ), pre χ t 1 = 1) ∧
  Hq 1 1 = 2 * Real.log 3

end ArcsMSCore
