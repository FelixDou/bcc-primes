import RoughDefs

/-!
# RoughPlan: frozen intermediates of Lemma lem:rough (the paper lines 551-569)

Statements only, no proofs. Imports the frozen `RoughDefs` (namespace `Rough`; it imports `MsDefs`, namespace
`ArcsMS`). One definition, `u`, and closed propositions.

Notation in the comments: `μ` is Möbius, `m(t) = ∑_{1 ≤ n ≤ ⌊t⌋₊} μ(n)/n`, `ℓ(t) = ∑_{1 ≤ n ≤ ⌊t⌋₊} μ(n) log n / n`,
`σ = 1/(2 log Z)`, `L = log x`, `Z = Zc x κ = exp(L^{1-κ})`, `U = x^{1/5}`, `M(x) = ∑_{n ≤ x} μ(n)`.

* `u` : the multiplicative function of line 561 (top-level audit's note (1)); `UPins` pins it.
* `ConvId` : the two identities of line 563 for every real cutoff `U`, every real `Z`, every `N : ℕ`, and their
 specialisations to `Rough.Dsum` and `Rough.Esum`.
* `PrimeBounds` : the Mertens consequences, used wherever a sum or product over primes is bounded.
* `UMass` : top-level audit's step (2), `∑_v |u(v)| v^σ ≪ log Z` and `∑_v |u(v)| v^σ log v ≪ (log Z)^2`.
* `MuElem` : `|m(t)| ≤ 1` for every real `t` (elementary).
* `MuCauchy` : partial summation from `MuVP` and from `MuPNT`: `|m(T) - m(t)|` and `|ℓ(T) - ℓ(t)|` for `2 ≤ t ≤ T`.
* `MuSum0`, `MuLogSum` : `∑ μ(n)/n = 0` and `∑ μ(n) log n / n = -1` (as limits of partial sums), from `MuPNT`.
* `MuOverN`, `MuLogOverN` : top-level audit's step (3), each in the two error forms.
* `LogBound` : `|ℓ(t)| ≤ B` for every real `t`, from `MuPNT` (not elementary: it implies `m(t) ≪ 1/log t`).
* `Tail` : top-level audit's step (4), Rankin's trick for `v > U^{1/2}`.
* `UProd`, `UProdTrunc` : top-level audit's step (5), exact, and truncated at `v ≤ W`.
* `AsmD`, `AsmE` : `D(N)` and `E(N)` from a rate `ε` on `[x^{1/10}, ∞)`; the two roots
 `Rough.Main` and `Rough.MainA` specialise `ε` to `exp(-c √(L/10))` and to `(L/10)^{-A}`.
-/

namespace RoughPlan

open Finset

/-- The multiplicative function `u` of line 561 (top-level audit's note (1)): for `v ≥ 1`, `u v = ∏_{p^j ∥ v} u(p^j)`, with
`u(p^j) = p^{-j}` if `p ≤ Z` or `p ∣ N`, and `u(p^j) = -p^{-j}/(p-1)` otherwise. `u Z N 0 = 0`, so that a sum over
all of `ℕ` and a sum over `v ≥ 1` agree. -/
noncomputable def u (Z : ℝ) (N v : ℕ) : ℝ :=
  if v = 0 then 0 else
    ∏ p ∈ v.primeFactors,
      if (p : ℝ) ≤ Z ∨ p ∣ N then ((p : ℝ) ^ v.factorization p)⁻¹
      else -((p : ℝ) ^ v.factorization p)⁻¹ / ((p : ℝ) - 1)

/-- Pins on `u`: its values at `0`, `1` and at prime powers, multiplicativity, and eight values. -/
def UPins : Prop :=
  (∀ (Z : ℝ) (N : ℕ), u Z N 0 = 0 ∧ u Z N 1 = 1) ∧
  (∀ (Z : ℝ) (N p j : ℕ), p.Prime → 1 ≤ j →
    u Z N (p ^ j) =
      if (p : ℝ) ≤ Z ∨ p ∣ N then ((p : ℝ) ^ j)⁻¹ else -((p : ℝ) ^ j)⁻¹ / ((p : ℝ) - 1)) ∧
  (∀ (Z : ℝ) (N a b : ℕ), Nat.Coprime a b → u Z N (a * b) = u Z N a * u Z N b) ∧
  u 2 5 3 = -1 / 6 ∧ u 2 3 9 = 1 / 9 ∧ u 5 1 4 = 1 / 4 ∧ u 2 1 12 = -1 / 24 ∧
  u 3 1 3 = 1 / 3 ∧ u (5 / 2) 1 3 = -1 / 6 ∧ u 2 15 5 = 1 / 5 ∧ u (-1) 1 2 = -1 / 2

/-- Line 563 (top-level audit's note (1)): the two exact identities, for every real cutoff `U`, every real `Z` and every
`N : ℕ` (no hypothesis), and their specialisations to `Dsum` and `Esum` (`U = x^{1/5}`, `Z = Zc x κ`). -/
def ConvId : Prop :=
  (∀ (U Z : ℝ) (N : ℕ),
    ∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d.totient : ℝ) =
      ∑ v ∈ Icc 1 ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) ∧
  (∀ (U Z : ℝ) (N : ℕ),
    -∑ d ∈ (Icc 1 ⌊U⌋₊).filter (fun d : ℕ => Nat.Coprime d N),
        ArcsMS.RZ Z d * ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d / (d.totient : ℝ) =
      -∑ v ∈ Icc 1 ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ)) ∧
  (∀ (x κ : ℝ) (N : ℕ), Rough.Dsum x κ N =
      ∑ v ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊, u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) ∧
  (∀ (x κ : ℝ) (N : ℕ), Rough.Esum x κ N =
      -∑ v ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ)⌋₊, u (Rough.Zc x κ) N v *
        ∑ n ∈ Icc 1 ⌊x ^ (1 / 5 : ℝ) / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ))

/-- From the Mertens pack (Mertens): for `y ≥ 3`, `∑_{p ≤ y} 1/p ≤ log log y + C`,
`∏_{p ≤ y} (1 - 1/p)^{-1} ≤ C log y`, `|∑_{p ≤ y} log p / p - log y| ≤ C` and `|∑_{n ≤ y} Λ(n)/n - log y| ≤ C`. -/
def PrimeBounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 3 ≤ y →
    ∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log y) + C ∧
    ∏ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ ≤ C * Real.log y ∧
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log p / (p : ℝ) - Real.log y| ≤ C ∧
    |∑ n ∈ Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log y| ≤ C

/-- Audit step (2) and its weighted form, with `σ = 1/(2 log Z)`, for `Z ≥ e^2` and `1 ≤ N ≤ e^Z`, for every
truncation `v ≤ V` (so also for the full series). -/
def UMass : Prop :=
  ∃ C : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z → ∀ V : ℕ,
    ∑ v ∈ Icc 1 V, |u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) ≤ C * Real.log Z ∧
    ∑ v ∈ Icc 1 V, |u Z N v| * (v : ℝ) ^ (1 / (2 * Real.log Z)) * Real.log v ≤ C * Real.log Z ^ 2

/-- `|m(t)| ≤ 1` for every real `t` (from `∑_{n ≤ K} μ(n) ⌊K/n⌋ = 1`). -/
def MuElem : Prop :=
  ∀ t : ℝ, |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ 1

/-- Partial summation (top-level audit's step (3), first half): from `MuVP`, and from `MuPNT`, the increments of `m` and `ℓ`
over `(t, T]` for `2 ≤ t ≤ T`. -/
def MuCauchy : Prop :=
  (Rough.MuVP → ∃ c C : ℝ, 0 < c ∧ ∀ t T : ℝ, 2 ≤ t → t ≤ T →
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t)) ∧
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t))) ∧
  (ArcsMS.MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ t T : ℝ, 2 ≤ t → t ≤ T →
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        C * Real.log t ^ (-A) ∧
      |∑ n ∈ Icc 1 ⌊T⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) -
          ∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤
        C * Real.log t ^ (-A))

/-- `∑_n μ(n)/n = 0`, as the limit of the partial sums (the series is not absolutely convergent), from `MuPNT`. -/
def MuSum0 : Prop :=
  ArcsMS.MuPNT → Filter.Tendsto
    (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0)

/-- `∑_n μ(n) log n / n = -1`, as the limit of the partial sums, from `MuPNT`. -/
def MuLogSum : Prop :=
  ArcsMS.MuPNT → Filter.Tendsto
    (fun K : ℕ => ∑ n ∈ Icc 1 K, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ))
    Filter.atTop (nhds (-1))

/-- Audit step (3) for `m`, in the two error forms. -/
def MuOverN : Prop :=
  (Rough.MuVP → ∃ c C : ℝ, 0 < c ∧ ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t))) ∧
  (ArcsMS.MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ C * Real.log t ^ (-A))

/-- Audit step (3) for `ℓ`, in the two error forms. -/
def MuLogOverN : Prop :=
  (Rough.MuVP → ∃ c C : ℝ, 0 < c ∧ ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤
        C * Real.exp (-c * Real.sqrt (Real.log t))) ∧
  (ArcsMS.MuPNT → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤
        C * Real.log t ^ (-A))

/-- `|ℓ(t)| ≤ B` for every real `t`, from `MuPNT`. -/
def LogBound : Prop :=
  ArcsMS.MuPNT → ∃ B : ℝ, ∀ t : ℝ,
    |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤ B

/-- Audit step (4): Rankin's trick for `U^{1/2} < v ≤ U`, uniformly in `Z ≥ e^2`, `U ≥ 1` and `1 ≤ N ≤ e^Z`.
`U^{-1/(4 log Z)} = (U^{1/2})^{-σ}`; at `U = x^{1/5}`, `Z = Zc x κ` it is `exp(-L^κ/20)`. -/
def Tail : Prop :=
  ArcsMS.MuPNT → ∃ C : ℝ, ∀ Z U : ℝ, Real.exp 2 ≤ Z → 1 ≤ U → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z →
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤
      C * Real.log Z * U ^ (-(1 / (4 * Real.log Z))) ∧
    |∑ v ∈ Icc (⌊U ^ (1 / 2 : ℝ)⌋₊ + 1) ⌊U⌋₊, u Z N v *
        ∑ n ∈ Icc 1 ⌊U / (v : ℝ)⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℝ) * (Real.log n + Real.log v) / (n : ℝ)| ≤
      C * Real.log Z ^ 2 * U ^ (-(1 / (4 * Real.log Z)))

/-- Audit step (5), exact: for every real `Z` and `N ≥ 1` the series `∑_v u(v)` converges absolutely to
`cZ(Z) · R`, where `R = ∏_{p ∣ N, p > Z} p/(p-1) · ∏_{p ∤ N, p > Z} (1 - 1/(p-1)^2)` is the limit of the partial
products over `p ≤ y`; and `|R - 1| ≤ C (1 + log N)/Z` for `Z ≥ e^2`, `log N ≤ Z`. -/
def UProd : Prop :=
  ∃ C : ℝ, ∀ (Z : ℝ) (N : ℕ), 1 ≤ N → ∃ R : ℝ,
    Filter.Tendsto
      (fun y : ℕ => ∏ p ∈ (Icc 1 y).filter (fun p : ℕ => p.Prime ∧ Z < (p : ℝ)),
        (if p ∣ N then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2))
      Filter.atTop (nhds R) ∧
    HasSum (fun v : ℕ => u Z N v) (Rough.cZ Z * R) ∧
    (Real.exp 2 ≤ Z → Real.log N ≤ Z → |R - 1| ≤ C * (1 + Real.log N) / Z)

/-- Audit step (5), truncated at `v ≤ W` (the form `AsmE` uses, at `W = U^{1/2}`). -/
def UProdTrunc : Prop :=
  ∃ C : ℝ, ∀ Z : ℝ, Real.exp 2 ≤ Z → ∀ N : ℕ, 1 ≤ N → Real.log N ≤ Z → ∀ W : ℝ, 1 ≤ W →
    |∑ v ∈ Icc 1 ⌊W⌋₊, u Z N v - Rough.cZ Z| ≤
      C * ((1 + Real.log N) / Z) * Rough.cZ Z + C * Real.log Z * W ^ (-(1 / (2 * Real.log Z)))

/-- The `D` half of the lemma from a rate `ε` for `m` on `[x^{1/10}, ∞)`, for `0 < κ < 1`. -/
def AsmD : Prop :=
  ArcsMS.MuPNT → ∀ κ cA : ℝ, 0 < κ → κ < 1 → 0 < cA → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x → ∀ ε : ℝ,
      (∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε) →
      |Rough.Dsum x κ N| ≤ C * Real.log x * (ε + Real.exp (-(Real.log x ^ κ) / 20))

/-- The `E` half of the lemma from a rate `ε` for `m` and for `ℓ + 1` on `[x^{1/10}, ∞)`, for `0 < κ < 1`. -/
def AsmE : Prop :=
  ArcsMS.MuPNT → ∀ κ cA : ℝ, 0 < κ → κ < 1 → 0 < cA → ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ cA * x → ∀ ε : ℝ,
      (∀ t : ℝ, x ^ (1 / 10 : ℝ) ≤ t →
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)| ≤ ε ∧
        |∑ n ∈ Icc 1 ⌊t⌋₊, ((ArithmeticFunction.moebius n : ℤ) : ℝ) * Real.log n / (n : ℝ) + 1| ≤ ε) →
      |Rough.Esum x κ N - Rough.cZ (Rough.Zc x κ)| ≤
        C * (Real.log x / Rough.Zc x κ) * Rough.cZ (Rough.Zc x κ) +
          C * Real.log x ^ 2 * (ε + Real.exp (-(Real.log x ^ κ) / 20))

end RoughPlan
