import Mathlib

/-!
# Frozen definitions for SqTwist (the paper: the function `b` of lines 134 and 384; the analytic
facts about `b` used in the proofs of Lemma lem:model, lines 404 and 408, and of Corollary cor:squares, line 412)

Imports Mathlib only. Only definitions; no proofs. `b` is the indicator of the sums of two squares of integers.

* `IsTwoSq n`, `b n` : `n = u² + v²` with natural `u, v` (the same as integer `u, v`: pin `IntPin`); `b n ∈ {0, 1}`,
 real-valued. `b 0 = 1`; the value at `0` is never used in a sum of the paper (line 64).
* `SWIK` : a NAMED INPUT, the text of the frozen `ArcsMS.SWIK` of the earlier stages, copied:
 [Iwaniec–Kowalski, Analytic number theory, Corollary 5.29, (5.80)]: for every `A > 0` there is `C` with
 `|∑_{n ≤ x} χ(n) μ(n)| ≤ C √q x (log x)^{-A}` for every primitive character `χ` modulo `q > 2` and every `x ≥ 2`.
* `PsiBody` : the same for the von Mangoldt function, in the weaker form `≤ C q x (log x)^{-A}`.
* `Admissible χ` : the conductor of `χ` is neither `1` nor `4`, that is, neither `χ` nor `χ χ_4` is principal
 (`χ_4` the nonprincipal character modulo 4).
* `BTwistBody` : for every `A > 0` there is `C` such that for every modulus `q ≥ 1`, every admissible character `χ`
 modulo `q` and every `Y ≥ 2`: `|∑_{N ≤ Y} b(N) χ(N)| ≤ C q Y (log Y)^{-A}`. (The paper, line 404, has the Dirichlet
 series `L(s,ψχ)^{1/2} L(s,ψχχ_4)^{1/2}` times a factor holomorphic in `Re s ≥ 3/4`, both characters nonprincipal,
 and gets `≪ x exp(−c' √L)` for conductors `≪ L^{B_1}` by Siegel's theorem; a power of `log` is what its proof uses.)
* `bBand c w` : the sum of `b(p)/p` over the primes `p` of the band `(e^w, e^{cw}]` (line 212, with `b`).
* `BandBody` : `|bBand c w − (1/2) log c| ≤ C / w` for `c ≥ 1`, `w ≥ log 2` (line 408: "the prime number theorem
 for the progression 1 modulo 4 … `∑_{q ∈ P_i} b(q)/q = (1/2) log c + O(1/w_i)`").
* `Density F δ E0 x` : (eq:density), line 126; the text of the frozen `Weighted.Density`, copied.
* `DensityBody` : `b` satisfies (eq:density) with `δ = 1/2` and an absolute `E0`, for every `x` (line 412).
* `BSumBody` : `∑_{q ≤ x} b(q)/q ≤ (1/2) log log x + C` for `x ≥ 3` (line 408).
* Pins: `IntPin`, `MultPin` (the text of `Trunc.MultNN b`), `LePin`, `PrimePin`, `PowPin`, `ValPin`, `AdmPin`.
* Targets: `MainPsi := SWIK → PsiBody`, `MainTwist := SWIK → BTwistBody`, `BandBody`, `DensityBody`, `BSumBody`.
-/

namespace Sq

open Finset

/-- `n` is a sum of two squares. -/
def IsTwoSq (n : ℕ) : Prop := ∃ u v : ℕ, n = u ^ 2 + v ^ 2

open Classical in
/-- The indicator of the sums of two squares. -/
noncomputable def b (n : ℕ) : ℝ := if IsTwoSq n then 1 else 0

/-- NAMED INPUT: [Iwaniec–Kowalski, Corollary 5.29, (5.80)]; the text of `ArcsMS.SWIK`. -/
def SWIK : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q → χ.IsPrimitive →
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤
        C * Real.sqrt q * x * Real.log x ^ (-A)

/-- Prime sums twisted by a primitive character. -/
def PsiBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 2 < q → χ.IsPrimitive →
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
        C * (q : ℝ) * x * Real.log x ^ (-A)

/-- Neither `χ` nor `χ χ_4` is principal. -/
def Admissible {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop := χ.conductor ≠ 1 ∧ χ.conductor ≠ 4

/-- Sums of `b` twisted by an admissible character. -/
def BTwistBody : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → Admissible χ →
    ∀ Y : ℝ, 2 ≤ Y →
      ‖∑ N ∈ Icc 1 ⌊Y⌋₊, ((b N : ℝ) : ℂ) * χ N‖ ≤ C * (q : ℝ) * Y * Real.log Y ^ (-A)

/-- The sum of `b(p)/p` over the primes of `(e^w, e^{cw}]`. -/
noncomputable def bBand (c w : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊Real.exp (c * w)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), b p / (p : ℝ)

/-- Mertens' estimate for the primes `≡ 1 (mod 4)` on a band. -/
def BandBody : Prop :=
  ∃ C : ℝ, ∀ c w : ℝ, 1 ≤ c → Real.log 2 ≤ w → |bBand c w - 1 / 2 * Real.log c| ≤ C / w

/-- (eq:density), line 126; the text of `Weighted.Density`. -/
def Density (F : ℕ → ℝ) (δ E0 x : ℝ) : Prop :=
  ∀ y y' : ℝ, 2 ≤ y → y < y' → y' ≤ x →
    δ * Real.log (Real.log y' / Real.log y) - E0 ≤
      ∑ q ∈ (Icc 1 ⌊y'⌋₊).filter (fun q : ℕ => q.Prime ∧ y < (q : ℝ)), F q / (q : ℝ)

/-- `b` satisfies (eq:density) with `δ = 1/2` and an absolute `E0` (line 412). -/
def DensityBody : Prop := ∃ E0 : ℝ, 0 ≤ E0 ∧ ∀ x : ℝ, Density b (1 / 2) E0 x

/-- `∑_{q ≤ x} b(q)/q ≤ (1/2) log log x + C` (line 408). -/
def BSumBody : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
    ∑ q ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, b q / (q : ℝ) ≤ 1 / 2 * Real.log (Real.log x) + C

/-- Pin: natural or integer squares, the same set. -/
def IntPin : Prop := ∀ n : ℕ, IsTwoSq n ↔ ∃ x y : ℤ, (n : ℤ) = x ^ 2 + y ^ 2

/-- Pin: `b` is nonnegative and multiplicative (the text of `Trunc.MultNN b`). -/
def MultPin : Prop :=
  b 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → b (m * n) = b m * b n) ∧ ∀ n : ℕ, 0 ≤ b n

/-- Pin: `b ≤ 1`. -/
def LePin : Prop := ∀ n : ℕ, b n ≤ 1

/-- Pin: the values at primes (lines 408, 420). -/
def PrimePin : Prop :=
  b 2 = 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 1 → b p = 1) ∧ ∀ p : ℕ, p.Prime → p % 4 = 3 → b p = 0

/-- Pin: the values at prime powers (the Euler product of line 420). -/
def PowPin : Prop :=
  (∀ k : ℕ, b (2 ^ k) = 1) ∧ (∀ p k : ℕ, p.Prime → p % 4 = 1 → b (p ^ k) = 1) ∧
    ∀ p k : ℕ, p.Prime → p % 4 = 3 → b (p ^ k) = if Even k then 1 else 0

/-- Pin: small values. -/
def ValPin : Prop :=
  b 1 = 1 ∧ b 2 = 1 ∧ b 3 = 0 ∧ b 4 = 1 ∧ b 5 = 1 ∧ b 6 = 0 ∧ b 7 = 0 ∧ b 8 = 1 ∧ b 9 = 1 ∧ b 10 = 1 ∧
    b 21 = 0 ∧ b 45 = 1 ∧ b 49 = 1 ∧ b 65 = 1

/-- Pin: the two excluded characters are excluded, and a character of prime conductor `≥ 3` is admissible. -/
def AdmPin : Prop :=
  (∀ q : ℕ, 1 ≤ q → ¬ Admissible (1 : DirichletCharacter ℂ q)) ∧
  ¬ Admissible ((ZMod.χ₄).ringHomComp (Int.castRingHom ℂ)) ∧
  ∀ (p : ℕ) (χ : DirichletCharacter ℂ p), p.Prime → 3 ≤ p → χ ≠ 1 → Admissible χ

/-- Target: prime sums from (5.80). -/
def MainPsi : Prop := SWIK → PsiBody

/-- Target: twisted sums of `b` from (5.80). -/
def MainTwist : Prop := SWIK → BTwistBody

end Sq
