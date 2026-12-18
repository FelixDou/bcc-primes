import MsDefs

/-!
# Frozen definitions for Rough (the paper, Lemma lem:rough, lines 551-569)

Imports the frozen `MsDefs` (Mellin) by name, for `ArcsMS.RZ` (`R_Z(d) = 1_{P^-(d) > Z}`) and the named
input `ArcsMS.MuPNT` (`∑_{n ≤ x} μ(n) ≪_A x (log x)^{-A}`), which Mellin proved from its two analytic
inputs (`MuKF`). Only definitions; no proofs. `L = log x`, `Z = exp(L^{1-κ})`, `U = x^{1/5}` (line 214).

* `Dsum`, `Esum` : `D(N) = ∑_{d ≤ U, P^-(d) > Z, (d,N) = 1} μ(d)/φ(d)` and
 `E(N) = -∑_{d ≤ U, P^-(d) > Z, (d,N) = 1} μ(d) log d / φ(d)` (line 553).
* `cZ Z = ∏_{p ≤ Z} p/(p-1)`.
* `MuVP` : the prime number theorem for `μ` with the classical error term, `M(x) ≪ x exp(-c √log x)` for `x ≥ 2`
 ([Montgomery–Vaughan, (6.17)]). A named input; the paper's "By the prime number theorem" (line 565).
* `RoughBody` : Lemma lem:rough as printed (lines 556-558): uniformly in `1 ≤ N ≤ cA·x` (the paper has `4𝔞x`),
 `D(N) ≪ L exp(-L^κ/50)` and `E(N) = ∏_{p ≤ Z} p/(p-1) (1 + O(L/Z)) + O(L² exp(-L^κ/50))`, for `0 < κ < 1/2`.
* `RoughABody` : the weaker form that the paper's two uses of the lemma (lines 590-593 and 618-635) need, where
 `R_0` is a power of `L`: for every `A`, `D(N) ≪_A L^{-A}` and
 `E(N) = ∏_{p ≤ Z} p/(p-1) (1 + O(L/Z)) + O_A(L^{-A})`, for `0 < κ < 1`.
* `Main := MuVP → RoughBody` and `MainA := ArcsMS.MuPNT → RoughABody` : the targets.
-/

namespace Rough

open Finset

/-- `Z = exp((log x)^{1-κ})`. -/
noncomputable def Zc (x κ : ℝ) : ℝ := Real.exp (Real.log x ^ (1 - κ))

/-- `D(N)` (line 553), with `U = x^{1/5}`. -/
noncomputable def Dsum (x κ : ℝ) (N : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
    ArcsMS.RZ (Zc x κ) d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ)

/-- `E(N)` (line 553). -/
noncomputable def Esum (x κ : ℝ) (N : ℕ) : ℝ :=
  -∑ d ∈ (Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
    ArcsMS.RZ (Zc x κ) d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ)

/-- `∏_{p ≤ Z} p/(p-1)`. -/
noncomputable def cZ (Z : ℝ) : ℝ := ∏ p ∈ (Icc 1 ⌊Z⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)

/-- [Montgomery–Vaughan, (6.17)]: `M(x) ≪ x exp(-c √log x)` for `x ≥ 2`. -/
def MuVP : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤
      C * x * Real.exp (-c * Real.sqrt (Real.log x))

/-- Lemma lem:rough as printed (lines 556-558). -/
def RoughBody : Prop :=
  ∀ κ cA : ℝ, 0 < κ → κ < 1 / 2 → 0 < cA → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
    |Dsum x κ N| ≤ C * Real.log x * Real.exp (-(Real.log x ^ κ) / 50) ∧
    |Esum x κ N - cZ (Zc x κ)| ≤
      C * (Real.log x / Zc x κ) * cZ (Zc x κ) + C * Real.log x ^ (2 : ℝ) * Real.exp (-(Real.log x ^ κ) / 50)

/-- The form with a saving of any power of `L`, which is what lines 590-593 and 618-635 use. -/
def RoughABody : Prop :=
  ∀ κ cA A : ℝ, 0 < κ → κ < 1 → 0 < cA → 0 < A → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x →
      |Dsum x κ N| ≤ C * Real.log x ^ (-A) ∧
      |Esum x κ N - cZ (Zc x κ)| ≤ C * (Real.log x / Zc x κ) * cZ (Zc x κ) + C * Real.log x ^ (-A)

/-- Lemma lem:rough from the classical prime number theorem for `μ`. -/
def Main : Prop := MuVP → RoughBody

/-- The weak form from the input the chain already has. -/
def MainA : Prop := ArcsMS.MuPNT → RoughABody

end Rough
