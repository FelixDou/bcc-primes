import CofDefs

/-!
# Frozen definitions for Cofactor2 (the paper, the second half of (eq:cofactorg): lines 239-243, 598-636)

Imports by name the frozen `CofDefs`, and through it `EngAsmDefs` (Theorem thm:engine), `TypeIDefs` (`TypeI.Fb`,
`TypeI.TypeIBody`, `TypeI.ApBody`), `RoughDefs` (`Rough.cZ`, `Rough.RoughABody`) and `MsDefs` (`ArcsMS.RZ`).
Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`.

* `Lw w n` : the model `Λ_w(n) = ∏_{q ≤ w} q/(q-1) · 1_{q ∤ n}` (line 61), written `Rough.cZ w * ArcsMS.RZ w n`:
 `cZ w = ∏_{q ≤ w} q/(q-1)` and `RZ w n = 1` when every prime factor of `n` exceeds `w`, else `0`.
* `Cof2Body` : the second bound of (eq:cofactorg). For every `A > 0` there is `B`, depending on `A` ONLY (line 636:
 "at `A = 1` all exponents here are absolute"), such that for all `c, κ, θ` as in Theorem thm:engine and every
 fixed `𝔞 ≥ 1` there are `K_0` and `C_♭0` such that for all bands as there, all `ξ, γ` with values in the unit
 disc and all `w` with `L^B ≤ w ≤ Z`,
 `∑_{x < n ≤ 2x} (Λ(n) − Λ_w(n)) 𝔉(𝔞n + ν) ≪ x L^{-A}`, the constant and the threshold depending on `𝔞, ν` and
 the fixed parameters only. As in `Cof.CofBody`, `𝔞` is fixed before `K_0` and `C_♭0`.
* `Main` : the target, from Theorem thm:engine, the Type I lemma, (eq:ap), the weak form of lem:rough, (U1) and
 Shiu's bound (the same hypotheses as `Cof.Main`).
-/

namespace Cof2

open Dirty EngineEnd Finset

/-- The model `Λ_w` (line 61). -/
noncomputable def Lw (w : ℝ) (n : ℕ) : ℝ := Rough.cZ w * ArcsMS.RZ w n

/-- The second bound of (eq:cofactorg) (lines 240-243). -/
def Cof2Body : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ) (fa : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∃ Cflat0 : ℝ, ∀ Cflat : ℝ, Cflat0 ≤ Cflat →
        ∀ ν : ℤ, ν ≠ 0 →
          ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
            ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (w : ℝ),
              (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
                (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) →
              (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) →
              (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) →
              (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) →
              (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) →
              Real.log x ^ B ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) →
              ‖∑ n ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
                  (((ArithmeticFunction.vonMangoldt n - Lw w n : ℝ)) : ℂ) *
                    TypeI.Fb X (sig ξ) γ (((fa : ℤ) * (n : ℤ) + ν).toNat)‖ ≤
                C * x * Real.log x ^ (-A)

/-- The target. -/
def Main : Prop :=
  EngineAsm.EngineBody → TypeI.TypeIBody → TypeI.ApBody → Rough.RoughABody → EngineAsm.VIn → Cof.ShiuTau3 →
    Cof2Body

end Cof2
