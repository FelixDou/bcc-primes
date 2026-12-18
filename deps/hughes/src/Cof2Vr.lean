import Cof2Plan

/-!
# Cof2Vr: the split of `Cof2Plan.VrMain` (n52) into gate-sized pieces (Cofactor2)

Imports the frozen `Cof2Plan` (sha256 6715328d...) by name. Fresh namespace `Cof2Vr`. Only closed `Prop`s; NO new
definitions (the three weights below are written out inline in each statement) and no proofs.
Proof text: n76 (REPORT_n76.md, Lemmas 1-6 and the Assembly), checked in n95.

`L = log x`, `Q = ⌊x^{9/20}⌋`, `R0 = L^{B1}`, `Z = exp(L^{1-κ})`, `N = 𝔞n + ν`, and, written out inline:
* `b(r) = τ(r)/φ(r)` = `(r.divisors.card : ℝ) / (r.totient : ℝ)` (it majorizes the conductor coefficient
 `a_r = ∏_{p ∣ r} 1/(p-2)` of n76 on odd squarefree `r`, since `1/(p-2) ≤ 2/(p-1)` for `p ≥ 3`);
* `g(N) = ∏_{p ∣ N} (1 + 3/p)` = `∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))`;
* `T_w(N) = ∑_{p ∣ N, p > w} 1/p` = `∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)`.

`MT lam W R0` depends on `W` only through `V_r(N) = TypeI.Vr Q W r N`. The pieces:
* `VrSum` (VIn only): a pointwise bound
 `‖V_r(N; W) - V_r(N; W')‖ ≤ K (L^{-A-2B1-1} + b(r) g(N) (L^{-A-B1-2} + T_w(N)))` on `1 ≤ r ≤ R0`,
 `1 ≤ N ≤ (2𝔞+1)x` gives `‖MT lam W R0 - MT lam W' R0‖ ≤ C K x L^{-A}` for `lam = 1` and `lam = log`
 (n76 Lemmas 2a-2c, 3, the triangle inequality over `r, ψ, n`, and the exponent count).
* `VrW1aPt` (RoughABody only): `‖V_r(N; W1a)‖ ≤ K L^{-A-2B1-1}` (Lemma 6a, `Dsum`, Lemma 1).
* `VrW2Pt` (RoughABody only): `‖V_r(N; W2)‖ ≤ K L^{-A-2B1-1}` (Lemmas 6a, 6b).
* `VrW1modPt` (RoughABody only): the pointwise bound above for `W = W1`, `W' = Wmod w`, `L^{2B1} ≤ w ≤ Z`
 (Lemmas 4, 5a-5c, 6a and the four-term decomposition of the Assembly).
`VrMain` follows from the four with `c0 = 3` (local proof `Cof2VrRoot.vrMain`).
-/

namespace Cof2Vr

open Dirty EngineEnd Finset Cof2Plan

/-- The summation piece (VIn; no rough-number input): a pointwise bound on the difference of the two `V_r`
gives the bound on the difference of the two main terms, for `lam = 1` and `lam = log`. -/
def VrSum : Prop :=
  EngineAsm.VIn →
  ∀ (c θ A : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < A → 1 ≤ fa → A + 3 ≤ B1 →
    ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ C x0 : ℝ, 0 ≤ C ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → Real.log x ^ (2 * B1) ≤ w →
          ∀ (lam W W' : ℕ → ℝ) (K : ℝ), (lam = (fun _ => 1) ∨ lam = (fun n : ℕ => Real.log (n : ℝ))) → 0 ≤ K →
          (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
            ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W y : ℝ) : ℂ)) r N -
                TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W' y : ℝ) : ℂ)) r N‖ ≤
              K * (Real.log x ^ (-A - 2 * B1 - 1) +
                ((r.divisors.card : ℝ) / (r.totient : ℝ)) * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
                  (Real.log x ^ (-A - B1 - 2) +
                    ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))) →
          ‖MT X ξ γ fa ν x lam W (Real.log x ^ B1) - MT X ξ γ fa ν x lam W' (Real.log x ^ B1)‖ ≤
            C * K * x * Real.log x ^ (-A)

/-- `V_r` of the `log n` part of `T1` is small: `‖V_r(N; W1a)‖ ≤ K L^{-A-2B1-1}` (`V_r = Dsum · S_{Z,E}`). -/
def VrW1aPt : Prop :=
  Rough.RoughABody →
  ∀ (κ A : ℝ) (fa : ℕ) (B1 : ℝ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa → A + 3 ≤ B1 → ∀ ν : ℤ, ν ≠ 0 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1a x κ fa ν y : ℝ) : ℂ)) r N‖ ≤
          K * Real.log x ^ (-A - 2 * B1 - 1)

/-- `V_r` of `T2` is small: `‖V_r(N; W2)‖ ≤ K L^{-A-2B1-1}` (`V_r = J_N · S_{Z,E}`, `J_N = Dsum · H_N + Δ_N`). -/
def VrW2Pt : Prop :=
  Rough.RoughABody →
  ∀ (κ A : ℝ) (fa : ℕ) (B1 : ℝ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa → A + 3 ≤ B1 → ∀ ν : ℤ, ν ≠ 0 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W2 x κ fa ν y : ℝ) : ℂ)) r N‖ ≤
          K * Real.log x ^ (-A - 2 * B1 - 1)

/-- `V_r` of the `-log d` part of `T1` against the model's, pointwise, for `L^{2B1} ≤ w ≤ Z`:
`‖V_r(N; W1) - V_r(N; Wmod w)‖ ≤ K (L^{-A-2B1-1} + b(r) g(N) (L^{-A-B1-2} + T_w(N)))`. -/
def VrW1modPt : Prop :=
  Rough.RoughABody →
  ∀ (κ A : ℝ) (fa : ℕ) (B1 : ℝ), 0 < κ → κ < 1 → 0 < A → 1 ≤ fa → A + 3 ≤ B1 → ∀ ν : ℤ, ν ≠ 0 →
    ∃ K x0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, x0 ≤ x →
      ∀ w : ℝ, Real.log x ^ (2 * B1) ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ Real.log x ^ B1 → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (fa : ℝ) + 1) * x →
        ‖TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((W1 x κ fa ν y : ℝ) : ℂ)) r N -
            TypeI.Vr ⌊x ^ (9 / 20 : ℝ)⌋₊ (fun y => ((Wmod x fa ν w y : ℝ) : ℂ)) r N‖ ≤
          K * (Real.log x ^ (-A - 2 * B1 - 1) +
            ((r.divisors.card : ℝ) / (r.totient : ℝ)) * (∏ p ∈ N.primeFactors, (1 + 3 / (p : ℝ))) *
              (Real.log x ^ (-A - B1 - 2) +
                ∑ p ∈ N.primeFactors.filter (fun p : ℕ => w < (p : ℝ)), 1 / (p : ℝ)))

end Cof2Vr
