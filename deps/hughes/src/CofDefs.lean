import EngAsmDefs
import TypeIDefs
import RoughDefs

/-!
# Frozen definitions for Cofactor (the paper, the first half of (eq:cofactorg): lines 239-243, 571-596)

Imports by name the frozen `EngAsmDefs` (Theorem thm:engine, `EngineAsm.EngineBody`, and `EngineAsm.VIn`),
`TypeIDefs` (the bilinear form `TypeI.Fb`, `TypeI.ApBody`, `TypeI.TypeIBody`) and `RoughDefs`
(`Rough.RoughABody`). Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`.

* `MobType x κ g g0` : `g` is of Möbius type (line 239): `g, g0 : ℕ → 𝔻` and `g(n) = g0(s(n)) μ(r(n))` whenever
 the `Z`-rough part `r(n)` is squarefree, `s(n)` being the `Z`-smooth part (`ArcsAL.sPart`, `ArcsAL.rPart`).
* `ShiuTau3` : a NAMED INPUT. Shiu's theorem [Shiu, Theorem 1] in the form of [Matomäki–Shao–Tao–Teräväinen,
 Forum Math. Pi 11 (2023), Lemma 2.17], for the one function `f = τ^3` (`f(p^ℓ) = (ℓ+1)^3 ≤ 8^ℓ`,
 `f(n) ≪_c n^c`), with `ε = 1/2`: for `X ≥ H ≥ X^{1/2}`, `1 ≤ q ≤ H^{1/2}` and `a` coprime to `q`,
 `∑_{X < n ≤ X+H, n ≡ a (q)} τ(n)^3 ≪ H/(φ(q) log X) · exp(∑_{p ≤ 2X, p ∤ q} 8/p)`.
* `CofBody` : the first bound of (eq:cofactorg), for every `A > 0` and every fixed `𝔞 ≥ 1`: there are `K_0` and
 `C_♭0`, not depending on `ν`, such that for all bands as in Theorem thm:engine (any start with
 `C_♭ log L ≤ w_i`, `C_♭ ≥ C_♭0`), every `ξ` multiplicative on `A_T` (given on primes; `ξ(a) = sig ξ a`), every
 `γ` and every `g` of Möbius type, `∑_{x < n ≤ 2x} g(n) 𝔉(𝔞n + ν) ≪ x L^{-A}`, the constant and the threshold
 depending on `𝔞, ν` and the fixed parameters only. ORDER: `𝔞` is fixed BEFORE `K_0` and `C_♭0`. Line 239 says
 that `K_0`, `C_♭` do not depend on `𝔞`; that is not claimed here, because the frozen statement of Theorem
 thm:engine fixes the constant of `MN' ≍ x` (its `cX`) before `K_0`, and here `mk = 𝔞n` has `MN' ≍ 𝔞x`. The
 deductions of sec:amp use a fixed `𝔞` (`𝔞 = a_2'`, or `𝔞 = 1` in Theorem thm:cofactor).
* `Main` : the target, `CofBody` from Theorem thm:engine, the Type I lemma, (eq:ap), the weak form of lem:rough,
 (U1) and Shiu's bound. The top-level audit discharges all but `ShiuTau3` with audited proofs.
-/

namespace Cof

open Dirty EngineEnd ArcsAL Finset

/-- `g` of Möbius type with smooth-part function `g0` (line 239), both with values in the unit disc. -/
def MobType (x κ : ℝ) (g g0 : ℕ → ℂ) : Prop :=
  (∀ n, ‖g n‖ ≤ 1) ∧ (∀ n, ‖g0 n‖ ≤ 1) ∧
    ∀ n : ℕ, 1 ≤ n → Squarefree (rPart (Real.exp (Real.log x ^ (1 - κ))) n) →
      g n = g0 (sPart (Real.exp (Real.log x ^ (1 - κ))) n) *
        ((ArithmeticFunction.moebius (rPart (Real.exp (Real.log x ^ (1 - κ))) n) : ℤ) : ℂ)

/-- Shiu's bound for `τ^3` ([Shiu, Theorem 1] as in [MSTT I, Lemma 2.17], `A = 8`, `ε = 1/2`). -/
def ShiuTau3 : Prop :=
  ∃ C X0 : ℝ, ∀ X H : ℝ, X0 ≤ X → X ^ (1 / 2 : ℝ) ≤ H → H ≤ X →
    ∀ (q : ℕ) (a : ℤ), 1 ≤ q → (q : ℝ) ≤ H ^ (1 / 2 : ℝ) → IsCoprime a (q : ℤ) →
      ∑ n ∈ (Ioc ⌊X⌋₊ ⌊X + H⌋₊).filter (fun n : ℕ => (n : ℤ) ≡ a [ZMOD (q : ℤ)]),
          ((n.divisors.card : ℝ)) ^ 3 ≤
        C * (H / ((q.totient : ℝ) * Real.log X)) *
          Real.exp (∑ p ∈ (Icc 1 ⌊2 * X⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ q), (8 : ℝ) / p)

/-- The first bound of (eq:cofactorg) (lines 240-243). -/
def CofBody : Prop :=
  ∀ (c κ θ A : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 < A → 1 ≤ fa →
    ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
      ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (X : Data) (_ : X.K = K0) (ξ γ g g0 : ℕ → ℂ),
            (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
              (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
            (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
            (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
            (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
            (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → MobType x κ g g0 →
            ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
                g n * TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
              C * x * Real.log x ^ (-A)

/-- The target. -/
def Main : Prop :=
  EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn → ShiuTau3 →
    CofBody

end Cof
