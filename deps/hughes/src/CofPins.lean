import CofDefs

/-!
# Pins for Cofactor (the paper lines 239-243, 571-596). Statements only; no proofs.

Imports the frozen `CofDefs` (namespace `Cof`) by name, and through it `EngAsmDefs`, `TypeIDefs`, `RoughDefs`
and the engine chain. Closed `Prop`s only: no new shared definition, no proof. Every name below is the frozen
one: `Cof.MobType`, `ArcsAL.sPart`, `ArcsAL.rPart`, `ArcsMS.RZ`, `EngineEnd.sig`, `TypeI.av`,
`EngineEnd.aval`, `EngineEnd.Tup`, `Dirty.Data`, `Dirty.P`; `μ` and `λ` are Mathlib's
`ArithmeticFunction.moebius` and `ArithmeticFunction.liouville` (both `ℤ`-valued, cast to `ℂ` as in
`Cof.MobType`); `τ(n)` is `n.divisors.card`, the form of `Cof.ShiuTau3`.

* `MobMu` : `μ` is of Möbius type with `g0 = μ`, for every real `x`, `κ`.
* `MobLiouville` : `λ` is of Möbius type with `g0 = λ`, for every real `x`, `κ`.
* `SRPart` : `s(n) r(n) = n` and `(s(n), r(n)) = 1`, for every real `Z` and every `n` (`n = 0` included).
* `SRRough` : for `n ≥ 1`, every prime factor of `s(n)` is `≤ Z` and every prime factor of `r(n)` is `> Z`.
* `SRUnique` : if every prime factor of `a` is `≤ Z` and every prime factor of `b` is `> Z`, then
 `s(ab) = a` and `r(ab) = b` (the smooth part of `m = 𝔞 s d` in step (4)).
* `RZRough` : `R_Z(r(n)) = 1` for every `n` (`ArcsMS.RZ`, the `R_Z` of `Rough.Dsum`).
* `SigMul` : `sig ξ (p q) = ξ(p) ξ(q)` for distinct primes `p`, `q`.
* `SigNorm` : `|sig ξ n| ≤ 1` for every `n` when `|ξ(p)| ≤ 1` for every prime `p` (the bound on the
 coefficients that `TypeI.TypeIBody` and `TypeI.ApBody` ask, for `ξ := sig ξ`).
* `AvEq` : `TypeI.av = EngineEnd.aval` on every tuple.
* `Tau3Pow` : `(ℓ+1)^3 ≤ 8^ℓ` for every natural `ℓ`, and `τ(p^ℓ)^3 ≤ 8^ℓ` for every prime power
 (the hypothesis `f(p^ℓ) ≤ A^ℓ` of [MSTT I, Lemma 2.17] for `f = τ^3`, `A = 8`).
* `Tau3Mult` : `τ^3` is multiplicative: `τ(1)^3 = 1` and `τ(mn)^3 = τ(m)^3 τ(n)^3` for coprime `m`, `n`.
* `Tau3Bound` : for every `c > 0` there is `C` with `τ(n)^3 ≤ C n^c` for every `n`.
* `Live` : for every admissible `(c, κ, θ)`, every `K0 ≥ 1` and every real `C_♭`, for all large `x` there are
 bands `X` with `X.K = K0` satisfying the four band hypotheses of `Cof.CofBody` (their text, in their order),
 with every band containing a prime.
-/

namespace CofPins

/-- `μ` (on the naturals, in `ℂ`) is of Möbius type with smooth-part function `μ`. -/
def MobMu : Prop :=
  ∀ x κ : ℝ, Cof.MobType x κ (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
    (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))

/-- The Liouville function `λ` is of Möbius type with smooth-part function `λ`. -/
def MobLiouville : Prop :=
  ∀ x κ : ℝ, Cof.MobType x κ (fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℂ))
    (fun n : ℕ => ((ArithmeticFunction.liouville n : ℤ) : ℂ))

/-- `s(n) r(n) = n` and `s(n)`, `r(n)` are coprime, for every real `Z` and every natural `n`. -/
def SRPart : Prop :=
  ∀ (Z : ℝ) (n : ℕ), ArcsAL.sPart Z n * ArcsAL.rPart Z n = n ∧
    Nat.Coprime (ArcsAL.sPart Z n) (ArcsAL.rPart Z n)

/-- For `n ≥ 1`: the primes of `s(n)` are `≤ Z` and the primes of `r(n)` are `> Z`. -/
def SRRough : Prop :=
  ∀ (Z : ℝ) (n p : ℕ), 1 ≤ n → p.Prime →
    (p ∣ ArcsAL.sPart Z n → (p : ℝ) ≤ Z) ∧ (p ∣ ArcsAL.rPart Z n → Z < (p : ℝ))

/-- A `Z`-smooth `a` times a `Z`-rough `b` has smooth part `a` and rough part `b`. -/
def SRUnique : Prop :=
  ∀ (Z : ℝ) (a b : ℕ), (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Z) →
    (∀ p : ℕ, p.Prime → p ∣ b → Z < (p : ℝ)) →
    ArcsAL.sPart Z (a * b) = a ∧ ArcsAL.rPart Z (a * b) = b

/-- `R_Z(r(n)) = 1` for every natural `n`. -/
def RZRough : Prop :=
  ∀ (Z : ℝ) (n : ℕ), ArcsMS.RZ Z (ArcsAL.rPart Z n) = 1

/-- `sig ξ (p q) = ξ(p) ξ(q)` for distinct primes `p`, `q`. -/
def SigMul : Prop :=
  ∀ (ξ : ℕ → ℂ) (p q : ℕ), p.Prime → q.Prime → p ≠ q → EngineEnd.sig ξ (p * q) = ξ p * ξ q

/-- `|ξ(p)| ≤ 1` on the primes gives `|sig ξ n| ≤ 1` for every natural `n`. -/
def SigNorm : Prop :=
  ∀ ξ : ℕ → ℂ, (∀ p : ℕ, p.Prime → ‖ξ p‖ ≤ 1) → ∀ n : ℕ, ‖EngineEnd.sig ξ n‖ ≤ 1

/-- `TypeI.av` is `EngineEnd.aval`. -/
def AvEq : Prop :=
  ∀ (X : Dirty.Data) (a : EngineEnd.Tup X), TypeI.av a = EngineEnd.aval a

/-- `(ℓ+1)^3 ≤ 8^ℓ`, and `τ(p^ℓ)^3 ≤ 8^ℓ` for every prime `p` and every `ℓ ≥ 0`. -/
def Tau3Pow : Prop :=
  (∀ l : ℕ, (l + 1) ^ 3 ≤ 8 ^ l) ∧
    ∀ (p l : ℕ), p.Prime → (((p ^ l).divisors.card : ℝ)) ^ 3 ≤ (8 : ℝ) ^ l

/-- `n ↦ τ(n)^3` is multiplicative. -/
def Tau3Mult : Prop :=
  (((1 : ℕ).divisors.card : ℝ)) ^ 3 = 1 ∧
    ∀ m n : ℕ, Nat.Coprime m n →
      (((m * n).divisors.card : ℝ)) ^ 3 = ((m.divisors.card : ℝ)) ^ 3 * ((n.divisors.card : ℝ)) ^ 3

/-- `τ(n)^3 ≪_c n^c` for every `c > 0`. -/
def Tau3Bound : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ n : ℕ, ((n.divisors.card : ℝ)) ^ 3 ≤ C * (n : ℝ) ^ c

/-- Non-vacuity of `Cof.CofBody`: the conjuncts before the last are its four band hypotheses, verbatim and in
its order; the last says that every band has a prime. -/
def Live : Prop :=
  ∀ (c κ θ : ℝ), 2 ≤ c → 0 < κ → 0 < θ → 2 * θ + 3 * κ < 1 →
    ∀ K0 : ℕ, 1 ≤ K0 → ∀ Cflat : ℝ, ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∃ (X : Dirty.Data) (_ : X.K = K0),
        (∀ i : Fin X.K, X.band i = (Finset.range (⌊Real.exp (c * X.w i)⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ Real.exp (X.w i) < (p : ℝ))) ∧
        (∀ i j : Fin X.K, (i : ℕ) + 1 = (j : ℕ) → 8 * c * X.w i ≤ X.w j) ∧
        (∀ i : Fin X.K, Cflat * Real.log (Real.log x) ≤ X.w i) ∧
        (∀ i : Fin X.K, c * X.w i ≤ Real.log x ^ θ) ∧
        (∀ i : Fin X.K, (Dirty.P X i).Nonempty)

end CofPins
