import Cof2Plan

/-!
# Cof2T12: the split of `Cof2Plan.T12TypeI` into gate-sized statements (Cofactor2)

Imports the frozen `Cof2Plan` (and through it `Cof2Defs` and the chain). Fresh namespace `Cof2T12`. Only
definitions and closed `Prop`s; no proofs. `L = log x`, `Q = ⌊x^{9/20}⌋`, `R0 = L^{B1}`, `cA = 2𝔞 + 1`.

With `N = 𝔞n + ν` and `y` coprime to `2𝔞|ν|`: `y ∣ n ⟺ N ≡ ν (mod y)`, so `TI 1 W` is `∑_y W_y ∑_{N ≡ ν (y)}`
over `N ∈ [𝔞(⌊x⌋+1) + ν, 𝔞⌊2x⌋ + ν]` of `𝔉(N) g(N)`, `g(N) = 1_{N ≡ ν (𝔞)} 1_{((N-ν)/𝔞, 2𝔞ν) = 1}` periodic mod
`m = 2𝔞²|ν|`; splitting `N = ah` by the classes of `a`, `h` mod `m` gives at most `m²` data of Lemma lem:typeI
with the SAME `ν` and `W`, and `MT 1 W R0` splits the same way into `TMain`s.

* `TIAdm`, `TIUnif` : the hypotheses of `TypeI.TypeIBody` at `k = 3` on one datum, and the uniform bound over them.
* `WOK` : a real weight supported on `y` coprime to `2𝔞|ν|` with `|W_y| ≤ τ_3(y) L^3`.
* `T12Wrap` : `TypeIBody → VIn →` ONE `C2` (chosen first) with `TIUnif ... (Ct x L^{C2} R0^{-1/3})` on the bands.
* `T12Classes` : `WOK W → TIUnif B0 → ‖TI 1 W − MT 1 W R0‖ ≤ Ncl B0` (class transport, exact up to the count).
* `T12Log` : the same for `lam = log`: `log n = log a + log h − log 𝔞 − log(N/(𝔞n))`, three unit forms after division
 by `2L` and an error `≪ R0² x^{o(1)}`; conclusion `≤ (Nlog Ct + Ce) x L^{C2+1} R0^{-1/3}`.
* `T12Weights` : `W1a`, `W1`, `W2` and `Wmod w` (`L ≤ w ≤ Z`) are `WOK` for large `x` (`Wmod` uses the Mertens bound).
-/

namespace Cof2T12

open Dirty EngineEnd Finset Cof2Plan

/-- The hypotheses of `TypeI.TypeIBody` at `k = 3` on one datum `(ξ', γ', W', lo, hi)` with the given `ν`,
`cA = 2𝔞 + 1`. -/
def TIAdm (x : ℝ) (fa : ℕ) (ν : ℤ) (ξ' γ' W' : ℕ → ℂ) (lo hi : ℕ) : Prop :=
  (∀ n : ℕ, ‖ξ' n‖ ≤ 1) ∧ (∀ n : ℕ, ‖γ' n‖ ≤ 1) ∧ 1 ≤ lo ∧ (hi : ℝ) ≤ (2 * (fa : ℝ) + 1) * x ∧
    (∀ y : ℕ, W' y ≠ 0 → Nat.Coprime y ν.natAbs) ∧
    (∀ y : ℕ, ‖W' y‖ ≤ (TypeI.tau 3 y : ℝ) * Real.log x ^ (3 : ℝ))

/-- The uniform Type I bound over all admissible data: `‖TLeft − TMain‖ ≤ B0`, `Q = ⌊x^{9/20}⌋`. -/
def TIUnif (X : Data) (x : ℝ) (fa : ℕ) (ν : ℤ) (R0 B0 : ℝ) : Prop :=
  ∀ (ξ' γ' W' : ℕ → ℂ) (lo hi : ℕ), TIAdm x fa ν ξ' γ' W' lo hi →
    ‖TypeI.TLeft X ⌊x ^ (9 / 20 : ℝ)⌋₊ W' ν ξ' γ' lo hi -
        TypeI.TMain X ⌊x ^ (9 / 20 : ℝ)⌋₊ W' ν ξ' γ' lo hi R0‖ ≤ B0

/-- A real weight fit for the class transport: `W_y ≠ 0 → (y, 2𝔞|ν|) = 1`, and `|W_y| ≤ τ_3(y) L^3`. -/
def WOK (x : ℝ) (fa : ℕ) (ν : ℤ) (W : ℕ → ℝ) : Prop :=
  (∀ y : ℕ, W y ≠ 0 → Nat.Coprime y (M0 fa ν)) ∧
    (∀ y : ℕ, |W y| ≤ (TypeI.tau 3 y : ℝ) * Real.log x ^ (3 : ℝ))

/-- The generic `k = 3` wrapper of Lemma lem:typeI on the bands of `Cof2Body` (`f = L^{C_♭}`, `R0 = L^{B1} ≤ f^{1/10}`):
ONE exponent `C2`, chosen before every stage parameter. -/
def T12Wrap : Prop :=
  TypeI.TypeIBody → EngineAsm.VIn →
  ∃ C2 : ℝ, ∀ (c κ θ : ℝ) (fa K0 : ℕ) (B1 : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 1 ≤ fa →
    1 ≤ K0 → 0 ≤ B1 → ∀ Cflat : ℝ, 0 < Cflat → 10 * B1 ≤ Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Ct x0 : ℝ, 0 ≤ Ct ∧ ∀ x : ℝ, x0 ≤ x → ∀ (X : Data) (_ : X.K = K0), BandHyp c θ Cflat x X →
        TIUnif X x fa ν (Real.log x ^ B1)
          (Ct * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ)))

/-- The class transport for `lam = 1`: at most `Ncl` (`≤ (2𝔞²|ν|)²`) data of Lemma lem:typeI. -/
def T12Classes : Prop :=
  ∀ (fa : ℕ) (ν : ℤ), 1 ≤ fa → ν ≠ 0 → ∃ Ncl x0 : ℝ, 0 ≤ Ncl ∧ ∀ x : ℝ, x0 ≤ x →
    ∀ (X : Data) (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (R0 B0 : ℝ),
      (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → WOK x fa ν W → TIUnif X x fa ν R0 B0 →
        ‖TI X ξ γ fa ν x (fun _ => 1) W - MT X ξ γ fa ν x (fun _ => 1) W R0‖ ≤ Ncl * B0

/-- The log forms for `lam = log`, with the error terms of both `TI` and `MT` absorbed in `Ce`. -/
def T12Log : Prop :=
  ∀ (c κ θ C2 B1 : ℝ) (fa K0 : ℕ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 → 0 ≤ B1 → 1 ≤ fa →
    1 ≤ K0 → ∀ Cflat : ℝ, 0 < Cflat → ∀ ν : ℤ, ν ≠ 0 →
      ∃ Nlog Ce x0 : ℝ, 0 ≤ Nlog ∧ 0 ≤ Ce ∧ ∀ x : ℝ, x0 ≤ x →
        ∀ (X : Data) (_ : X.K = K0) (ξ γ : ℕ → ℂ) (W : ℕ → ℝ) (Ct : ℝ), BandHyp c θ Cflat x X →
          (∀ p : ℕ, ‖ξ p‖ ≤ 1) → (∀ h : ℕ, ‖γ h‖ ≤ 1) → WOK x fa ν W → 0 ≤ Ct →
          TIUnif X x fa ν (Real.log x ^ B1)
            (Ct * x * Real.log x ^ C2 * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))) →
          ‖TI X ξ γ fa ν x (fun n => Real.log (n : ℝ)) W -
              MT X ξ γ fa ν x (fun n => Real.log (n : ℝ)) W (Real.log x ^ B1)‖ ≤
            (Nlog * Ct + Ce) * x * Real.log x ^ (C2 + 1) * (Real.log x ^ B1) ^ (-(1 / 3 : ℝ))

/-- The four weights are `WOK` for large `x` (`Wmod w` for `L ≤ w ≤ Z`). -/
def T12Weights : Prop :=
  ∀ (κ : ℝ) (fa : ℕ) (ν : ℤ), 0 < κ → 1 ≤ fa → ν ≠ 0 → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    WOK x fa ν (W1a x κ fa ν) ∧ WOK x fa ν (W1 x κ fa ν) ∧ WOK x fa ν (W2 x κ fa ν) ∧
      ∀ w : ℝ, Real.log x ≤ w → w ≤ Real.exp (Real.log x ^ (1 - κ)) → WOK x fa ν (Wmod x fa ν w)

end Cof2T12
