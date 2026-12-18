import NoShiuDefs
import CofTIISum

/-!
# NoShiuPlan: the frozen intermediates of NoShiu and the decomposition of `NoShiu.Main`

Imports by name the frozen `NoShiuDefs` (namespace `NoShiu`, through it `CofDefs` and the chain) and the frozen
`CofTIISum` (namespace `CofTII`, through it `CofTIIDefs` and `CofPlan`). Fresh namespace `NoShiuPlan`.
Statements only: closed `Prop`s, NO new definitions. `CofPlan.WX`, `CofPlan.BandHyp`, `CofPlan.Sfa`,
`CofPlan.HypSum`, `CofPlan.cellA`, `CofPlan.cellB`, `CofPlan.c3` and `EngineAsm.EngSum` are the frozen ones.
`L = log x`, `τ(n) = n.divisors.card`, `T = 𝔞x`, `J = ⌈L^B⌉`.

The route (the top-level audit's steps (1)-(5)), with `Cof.ShiuTau3` and `CofPlan.BandShiu` removed everywhere:
* `WXTau` (step 1): `W_X(N) ≤ τ(N)` for `N ≥ 1` under `BandHyp` with `c ≥ 2` (the bands are disjoint, so distinct
 tuples have distinct products, each a divisor of `N`). False at `N = 0`, where `W_X(0)` counts every tuple.
* `Moments` (step 2, in the form used): `∑_{n ≤ M} τ(n)^4 ≤ M (1 + log M)^15` and the injective affine transport
 `∑_{n ∈ S} F(𝔞n+ν) ≤ ∑_{1 ≤ m ≤ H} F(m)`; both are theorems of Cofactor2 (T3Moments1099).
* `FullRange` (step 3): `∑_{x < n ≤ 2x} τ(n)^3 W_X(𝔞n+ν) ≤ C x L^15`, the exponent `15` absolute, the constant
 depending on `𝔞, ν` only (chosen BEFORE `c, θ, C_♭` and the bands, so uniform in `K0` too).
 (`τ(n)^3 τ(m) ≤ τ(n)^4 + τ(m)^4` and `Moments`.)
* `BandTailNS`: `CofTII.BandTail` without `BandShiu` and `ShiuTau3`, the exponent `7` replaced by `15`.
* `ShortRange` (step 4): for `x ≤ Y ≤ c_Y x` and `0 ≤ H ≤ Y`,
 `∑_{Y < n ≤ Y+H} τ(n) W_X(bn+ν) ≤ C ((H+1) x)^{1/2} L^{15/2}`, uniform as in `FullRange`. The weight is `τ(n)`,
 not `τ(n)^3`: the separation only needs the fibre count `#{(m,k) : mk = n} ≤ τ(n)`, and with `τ(n)` the bound is
 `WXTau` plus the closed `Cof2T3.T3Tau` (Cauchy-Schwarz and the fourth moment). The weight `τ(n)^3` would need
 `∑ τ(n)^6 τ(bn+ν)^2`, i.e. an eighth moment (`τ^8 ≤ τ_256`, exponent 255), absolute but not in any pack.
 No lower bound on `H` (BandShiu needed `x^{3/4} ≤ H`).
* `CutOffNS`: `CofPlan.CutOff` without `ShiuTau3`, the error `x L^{C+8-B}` replaced by `x L^{C+8-B/2}`
 (the two end ranges have length `≤ 2T/J ≤ 2𝔞x L^{-B}`, and `15/2 ≤ 8`).
* `TypeIITermNS`: `CofPlan.TypeIITerm` without `ShiuTau3`, in the same quantifier order (`𝔞` before `K0`).
* `Root`: `CofPlan.Reduce → CofPlan.Split → CofPlan.TypeITerm → TypeIITermNS → NoShiu.Main`, so that `Reduce`,
 `Split` and `TypeITerm` are closed by Cofactor's proofs unchanged.
-/

namespace NoShiuPlan

open Dirty EngineEnd ArcsAL Finset

/-- Step (1): `W_X(N) ≤ τ(N)` for every integer `N ≥ 1`, under the band hypotheses with `c ≥ 2`. -/
def WXTau : Prop :=
  ∀ (c θ Cflat x : ℝ) (X : Data), 2 ≤ c → CofPlan.BandHyp c θ Cflat x X →
    ∀ N : ℤ, 0 < N → CofPlan.WX X N ≤ ((N.toNat.divisors.card : ℕ) : ℝ)

/-- Step (2) in the form used: the fourth moment of `τ` and the affine transport (T3Moments1099,
`fourth_moment` and `affine_transport`, word for word). -/
def Moments : Prop :=
  (∀ M : ℕ, (∑ n ∈ Ioc 0 M, ((n.divisors.card : ℕ) : ℝ) ^ 4) ≤ (M : ℝ) * (1 + Real.log M) ^ 15) ∧
  (∀ (S : Finset ℕ) (fa : ℕ) (ν : ℤ) (H : ℕ), 1 ≤ fa → ∀ F : ℕ → ℝ, F 0 = 0 → (∀ n, 0 ≤ F n) →
    (∀ n ∈ S, ((fa : ℤ) * (n : ℤ) + ν).toNat ≤ H) →
    (∑ n ∈ S, F (((fa : ℤ) * (n : ℤ) + ν).toNat)) ≤ ∑ m ∈ Icc 1 H, F m)

/-- Step (3), the full range: `∑_{x < n ≤ 2x} τ(n)^3 W_X(𝔞n+ν) ≤ C x L^15`, uniformly in the bands. -/
def FullRange : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (c θ Cflat : ℝ) (X : Data), 2 ≤ c → CofPlan.BandHyp c θ Cflat x X →
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
          ((n.divisors.card : ℕ) : ℝ) ^ 3 * CofPlan.WX X ((fa : ℤ) * (n : ℤ) + ν) ≤
        C * x * Real.log x ^ (15 : ℝ)

/-- `CofTII.BandTail` without `CofPlan.BandShiu` and `Cof.ShiuTau3`, with `7` replaced by `15`: a coefficient
difference of at most `τ(n)^3 / L^Cp` moves `Sfa` by at most `C x L^(15 - Cp)`, uniformly in the bands. -/
def BandTailNS : Prop :=
  ∀ (c θ Cp : ℝ) (K0 fa : ℕ), 2 ≤ c → 0 < θ → θ < 1 → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ f g : ℕ → ℂ),
          CofPlan.BandHyp c θ Cflat x X →
          (∀ p, ‖ξ p‖ ≤ 1) → (∀ t, ‖γ t‖ ≤ 1) →
          (∀ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
            ‖f n - g n‖ ≤ ((n.divisors.card : ℕ) : ℝ) ^ 3 / Real.log x ^ Cp) →
          ‖CofPlan.Sfa X ξ γ fa ν x f - CofPlan.Sfa X ξ γ fa ν x g‖ ≤
            C * x * Real.log x ^ (15 - Cp)

/-- Step (4), the short ranges: `∑_{Y < n ≤ Y+H} τ(n) W_X(bn+ν) ≤ C ((H+1) x)^{1/2} L^{15/2}` for
`x ≤ Y ≤ c_Y x`, `0 ≤ H ≤ Y`, uniformly in the bands. -/
def ShortRange : Prop :=
  ∀ (b : ℕ) (ν : ℤ) (cY : ℝ), 1 ≤ b → 1 ≤ cY → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ (c θ Cflat : ℝ) (X : Data), 2 ≤ c → CofPlan.BandHyp c θ Cflat x X →
      ∀ Y H : ℝ, x ≤ Y → Y ≤ cY * x → 0 ≤ H → H ≤ Y →
        ∑ n ∈ Ioc ⌊Y⌋₊ ⌊Y + H⌋₊, ((n.divisors.card : ℕ) : ℝ) * CofPlan.WX X ((b : ℤ) * (n : ℤ) + ν) ≤
          C * Real.sqrt ((H + 1) * x) * Real.log x ^ (15 / 2 : ℝ)

/-- `CofPlan.CutOff` without `Cof.ShiuTau3`: the separation of `x < mk/𝔞 ≤ 2x` by `J = ⌈L^B⌉` inner rectangles,
with the error `x L^(C + 8 - B/2)`. -/
def CutOffNS : Prop :=
  ∀ (c θ B C : ℝ) (K0 fa : ℕ), 2 ≤ c → 0 < θ → θ < 1 → 0 < B → 0 ≤ C → 1 ≤ fa →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Cc x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (M N : ℝ) (γ : ℤ → ℂ) (ξ : ℕ → ℂ) (α β : ℤ → ℂ),
          CofPlan.BandHyp c θ Cflat x X → 1 ≤ M → 1 ≤ N →
          (∀ h : ℤ, ‖γ h‖ ≤ 1) → (∀ p : ℕ, ‖ξ p‖ ≤ 1) →
          (∀ m : ℤ, α m ≠ 0 → M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
          (∀ k : ℤ, β k ≠ 0 → N < (k : ℝ) ∧ (k : ℝ) ≤ 2 * N) →
          (∀ m : ℤ, ‖α m‖ ≤ 1) → (∀ k : ℤ, ‖β k‖ ≤ Real.log x ^ C) →
          ‖CofPlan.HypSum X ν M N ((fa : ℝ) * x) γ ξ α β -
              ∑ j ∈ range ⌈Real.log x ^ B⌉₊,
                EngineAsm.EngSum X ν M N γ ξ (CofPlan.cellA M ⌈Real.log x ^ B⌉₊ j α)
                  (CofPlan.cellB M ((fa : ℝ) * x) ⌈Real.log x ^ B⌉₊ j β)‖ ≤
            Cc * x * Real.log x ^ (C + 8 - B / 2)

/-- `CofPlan.TypeIITerm` without `Cof.ShiuTau3`, in the quantifier order of `Cof.CofBody` (`fa` before `K0`). -/
def TypeIITermNS : Prop :=
  EngineAsm.EngineBody →
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ g0 : ℕ → ℂ), CofPlan.BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → (∀ n : ℕ, ‖g0 n‖ ≤ 1) →
          ‖CofPlan.Sfa X ξ γ fa ν x (CofPlan.c3 x κ g0)‖ ≤ C * x * Real.log x ^ (-A)

/-- The decomposition of the target: `Reduce`, `Split`, `TypeITerm` of Cofactor and the new
`TypeIITermNS` give `NoShiu.Main`. -/
def Root : Prop :=
  CofPlan.Reduce → CofPlan.Split → CofPlan.TypeITerm → TypeIITermNS → NoShiu.Main

end NoShiuPlan
