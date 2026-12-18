import Cof2Plan

/-!
# Cof2T3: the split of `Cof2Plan.T3Engine` into gate-sized statements (Cofactor2)

Imports the frozen `Cof2Plan` (and through it `Cof2Defs` and the chain). Fresh namespace `Cof2T3`. Only
definitions and closed `Prop`s; no proofs. `U = x^{1/5}`, `Z = Rough.Zc x κ`, `L = log x`.

`Sn t3 = ∑_{(d,k) : ⌊x⌋ < dk ≤ ⌊2x⌋} coef(d,k) 𝔉(𝔞dk + ν)` with `coef(d,k) = μ(d)R_Z(d)1_{d>U} c_U(k)R_Z(k)`.
A one-dimensional geometric grid in `d` of ratio `ρ = 1 + 1/J`: the cell of `d ≥ 1` is `(ρ^{i-1}, ρ^i]`,
`i = ⌈log d / log ρ⌉`. The pair is `Inner` when `x/ρ^{i-1} < k ≤ 2x/ρ^i`; then `x < dk ≤ 2x` holds on the whole
rectangle `(ρ^{i-1}, ρ^i] × (x/ρ^{i-1}, 2x/ρ^i]`, which is one bilinear form of Theorem thm:engine
(`m = 𝔞d ∈ (M, 2M]`, `M = 𝔞ρ^{i-1}`, `N = x/ρ^{i-1}`, `MN = 𝔞x`). A pair that is not `Inner` has
`dk ∈ (x, ρx] ∪ (2x/ρ, 2x]` (the short ranges).

* `T3Split` : exact, `Sn t3 = Cells + Strip` (every `x, J`).
* `T3Rect` : `EngineBody →` every rectangle sum with `RectOK` is `≤ C x L^{-D}` (coefficient adapter + engine).
* `T3Count` : regrouping `Cells` by cells; at most `c1 L^{Bsep+1}` cells meet the support, with `J = ⌈L^{Bsep}⌉`.
* `T3Tau` : the elementary short-interval bound that replaces `Cof.ShiuTau3`:
 `∑_{Y < t ≤ Y+H} τ(t) τ(𝔞t + ν) ≤ C ((H+1) Y)^{1/2} (log Y)^{15/2}` (Cauchy-Schwarz and `∑ τ^4 ≪ Y (log Y)^{15}`).
 If it failed, the Shiu-free route of `Cof2Plan.T3Engine` would fail at the short ranges.
* `T3Strip` : `‖Strip‖ ≤ C x L^{-A}` once `Bsep ≥ Bsep0(A)` (from `T3Tau`, `‖𝔉(N)‖ ≤ τ(N)`, `|coef| ≤ log 2x`).
-/

namespace Cof2T3

open Dirty EngineEnd Finset Cof2Plan

/-- `coef(d,k) = μ(d) R_Z(d) 1_{d > U} · c_U(k) R_Z(k)`: the summand of `t3 (dk)` at the divisor `d`. -/
noncomputable def coef (x κ : ℝ) (d k : ℕ) : ℝ :=
  (if x ^ (1 / 5 : ℝ) < (d : ℝ) then mu d * ArcsMS.RZ (Rough.Zc x κ) d else 0) *
    (cU (x ^ (1 / 5 : ℝ)) k * ArcsMS.RZ (Rough.Zc x κ) k)

/-- The term of the pair `(d, k)`: `coef(d,k) 𝔉(𝔞dk + ν)`. -/
noncomputable def term (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (d k : ℕ) : ℂ :=
  ((coef x κ d k : ℝ) : ℂ) * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * ((d * k : ℕ) : ℤ) + ν).toNat)

/-- The pairs `(d, k)` with `⌊x⌋ < dk ≤ ⌊2x⌋`. -/
noncomputable def Pairs (x : ℝ) : Finset (ℕ × ℕ) :=
  (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).biUnion Nat.divisorsAntidiagonal

/-- The ratio of the grid, `ρ = 1 + 1/J`. -/
noncomputable def rho (J : ℕ) : ℝ := 1 + 1 / (J : ℝ)

/-- The cell index of `d`: `⌈log d / log ρ⌉`, so that `ρ^{i-1} < d ≤ ρ^i` for `d ≥ 1`, `J ≥ 1`. -/
noncomputable def cellIdx (J d : ℕ) : ℕ := ⌈Real.log (d : ℝ) / Real.log (rho J)⌉₊

/-- The lower end `ρ^{i-1}` of the cell of `d`. -/
noncomputable def cLo (J d : ℕ) : ℝ := rho J ^ ((cellIdx J d : ℝ) - 1)

/-- The upper end `ρ^i` of the cell of `d`. -/
noncomputable def cHi (J d : ℕ) : ℝ := rho J ^ (cellIdx J d : ℝ)

/-- The pair lies in the rectangle of its cell: `x / ρ^{i-1} < k ≤ 2x / ρ^i`. -/
def Inner (x : ℝ) (J d k : ℕ) : Prop := x / cLo J d < (k : ℝ) ∧ (k : ℝ) ≤ 2 * x / cHi J d

open Classical in
/-- The pairs inside the rectangles of their cells. -/
noncomputable def Cells (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (J : ℕ) : ℂ :=
  ∑ p ∈ (Pairs x).filter (fun p : ℕ × ℕ => Inner x J p.1 p.2), term X ξ γ fa ν x κ p.1 p.2

open Classical in
/-- The short ranges: the pairs of `Pairs x` that are not `Inner`. -/
noncomputable def Strip (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (J : ℕ) : ℂ :=
  ∑ p ∈ (Pairs x).filter (fun p : ℕ × ℕ => ¬ Inner x J p.1 p.2), term X ξ γ fa ν x κ p.1 p.2

/-- The rectangle sum `∑_{D1 < d ≤ D2} ∑_{x/D1 < k ≤ 2x/D2} coef(d,k) 𝔉(𝔞dk + ν)`. -/
noncomputable def RectSum (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (D1 D2 : ℝ) : ℂ :=
  ∑ d ∈ (Icc 1 ⌊D2⌋₊).filter (fun d : ℕ => D1 < (d : ℝ)),
    ∑ k ∈ (Icc 1 ⌊2 * x / D2⌋₊).filter (fun k : ℕ => x / D1 < (k : ℝ)), term X ξ γ fa ν x κ d k

/-- The rectangles that meet the support of `coef` (`d > U`, `k > U`): `U/2 ≤ D1 < D2 ≤ 2 D1`, `D1 ≤ 2x^{4/5}`. -/
def RectOK (x D1 D2 : ℝ) : Prop :=
  x ^ (1 / 5 : ℝ) / 2 ≤ D1 ∧ D1 < D2 ∧ D2 ≤ 2 * D1 ∧ D1 ≤ 2 * x ^ (4 / 5 : ℝ)

/-- The number of parts, `J = ⌈L^{Bsep}⌉`. -/
noncomputable def Jof (x Bsep : ℝ) : ℕ := ⌈Real.log x ^ Bsep⌉₊

/-- Exact: `Sn t3 = Cells + Strip`, for every `x`, `κ`, `J`. -/
def T3Split : Prop :=
  ∀ (X : Data) (ξ γ : ℕ → ℂ) (fa : ℕ) (ν : ℤ) (x κ : ℝ) (J : ℕ),
    Sn X ξ γ fa ν x (t3 x κ) = Cells X ξ γ fa ν x κ J + Strip X ξ γ fa ν x κ J

/-- Theorem thm:engine on one rectangle: `α_m = 1_{s(m) = 𝔞} μ(r(m)) 1_{r(m) > U}` on `(𝔞D1, 𝔞D2]`,
`β_k = c_U(k) R_Z(k)` on `(x/D1, 2x/D2]` (`‖β‖ ≤ L^2`), `M = 𝔞D1`, `N = x/D1`, `cX = 𝔞`. `K0` after `D`, `𝔞`. -/
def T3Rect : Prop :=
  EngineAsm.EngineBody →
  ∀ (c κ θ D : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < D → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
          ∀ D1 D2 : ℝ, RectOK x D1 D2 →
            ‖RectSum X ξ γ fa ν x κ D1 D2‖ ≤ C * x * Real.log x ^ (-D)

/-- Regrouping `Cells` by cells: if every `RectOK` rectangle sum is `≤ B0`, then `‖Cells‖ ≤ c1 L^{Bsep+1} B0`
for `J = ⌈L^{Bsep}⌉` (at most `c1 L^{Bsep+1}` cells meet the support; the others contribute `0`). -/
def T3Count : Prop :=
  ∀ (κ Bsep : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → 0 ≤ Bsep → 1 ≤ fa → ν ≠ 0 →
    ∃ c1 x0 : ℝ, 0 ≤ c1 ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (ξ γ : ℕ → ℂ) (B0 : ℝ), 0 ≤ B0 →
      (∀ D1 D2 : ℝ, RectOK x D1 D2 → ‖RectSum X ξ γ fa ν x κ D1 D2‖ ≤ B0) →
      ‖Cells X ξ γ fa ν x κ (Jof x Bsep)‖ ≤ c1 * Real.log x ^ (Bsep + 1) * B0

/-- The elementary short-interval bound replacing `Cof.ShiuTau3` (`τ = Nat.divisors.card`, `τ(0) = 0`). -/
def T3Tau : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ∃ C Y0 : ℝ, ∀ Y H : ℝ, Y0 ≤ Y → 0 ≤ H → H ≤ Y →
    ∑ t ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊,
        ((t.divisors.card : ℕ) : ℝ) * (((((fa : ℤ) * (t : ℤ) + ν).toNat).divisors.card : ℕ) : ℝ) ≤
      C * Real.sqrt ((H + 1) * Y) * Real.log Y ^ (15 / 2 : ℝ)

/-- The short ranges: `‖Strip‖ ≤ C x L^{-A}` for `J = ⌈L^{Bsep}⌉`, `Bsep ≥ Bsep0`, `Bsep0` depending on `A` only. -/
def T3Strip : Prop :=
  ∀ A : ℝ, 0 < A → ∃ Bsep0 : ℝ, 0 ≤ Bsep0 ∧
    ∀ (c κ θ Bsep : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa → 1 ≤ K0 →
      Bsep0 ≤ Bsep → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ), BandHyp c θ Cflat x X →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
            ‖Strip X ξ γ fa ν x κ (Jof x Bsep)‖ ≤ C * x * Real.log x ^ (-A)

/-- Values that pin the grid: `ρ 1 = 2`, `cellIdx 1 8 = 3` (`8 = 2^3`), `cellIdx 1 5 = 3`, `cellIdx 1 1 = 0`,
`cLo 1 5 = 4`, `cHi 1 5 = 8`; `RectOK` at `x = 32^5`: `(1, 2)` is not, `(16, 32)` is. -/
def GridPins : Prop :=
  rho 1 = 2 ∧ cellIdx 1 8 = 3 ∧ cellIdx 1 5 = 3 ∧ cellIdx 1 1 = 0 ∧ cLo 1 5 = 4 ∧ cHi 1 5 = 8 ∧
    ¬ RectOK ((32 : ℝ) ^ (5 : ℕ)) 1 2 ∧ RectOK ((32 : ℝ) ^ (5 : ℕ)) 16 32

end Cof2T3
