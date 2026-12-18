import SqTwistDefs

/-!
# Plan file for SqTwist (the one plan file of the stage; it imports `SqTwistDefs` only)

Statements only, no proofs. Each `def ... : Prop` below is one node, closed on its own. Namespace `SqTwistPlan`.
The one definition is `lam` (the coefficients of (T1)); its values on every prime power are part of the statement
`LamIdentity`, so the gate sees them.

Required intermediates of the goal: (T1) `LamIdentity`, (T2) `MeanFromLam`, (T3) `LamPrimeSum`,
(B1) `Chi4Lam`, (B2) `OneModFour`. The others are seams:
`Hyperbola` (the exact hyperbola cut, used by (P) and (T2)), `MertensLam` (Mertens for Λ, used by (T2) and (B2)),
`PsiConv`, `CharLogSum`, `PsiCore` (route (P), split into the convolution identity, the partial summation for
χ log, and the character-free estimate), `LamSplit`, `PsiNonprincipal`, `TwistChi4` (route (T3)),
`Chi4Recip`, `Chi4Log` (the two alternating series of (B1)), `Transfer` (partial summation from (B2) to bands).

How the five targets follow (root proofs, `pg lean TARGET --uses ...`):
* `Sq.MainPsi` from `PsiConv`, `CharLogSum`, `PsiCore` (with `Sq.SWIK`, its own antecedent, at `A + 2`);
* `Sq.MainTwist` from the node `Sq.MainPsi`, `LamIdentity`, `MeanFromLam`, `LamPrimeSum`
 (`f = b χ`, `a = max A 1`, `M0 = max C 1 * q`);
* `Sq.BandBody` from `OneModFour`, `Transfer` (weight `b`, density `1/2`; `b(p) = 1` iff `p = 2` or
 `p ≡ 1 (4)`, the pin `Sq.PrimePin`);
* `Sq.DensityBody` from the node `Sq.BandBody` (`w = log y`, `c = log y' / log y`, `E0 = max C 0 / log 2`);
* `Sq.BSumBody` from the node `Sq.BandBody` (`w = log 2`, `c = log x / log 2`, plus the term `b(2)/2`).
Below them: `LamPrimeSum` from `LamSplit`, `PsiNonprincipal`, `TwistChi4`; `Chi4Lam` from `Chi4Recip`, `Chi4Log`
(and Mathlib's `Chebyshev.psi_le_const_mul_self`); `OneModFour` from `Chi4Lam` (and the pack mertens:
`MertensV3.First`, `CorrectionBound`, or `MertensLam`); `PsiCore` and `MeanFromLam` may use `Hyperbola`,
`MeanFromLam` uses `MertensLam`.

Conventions. `χ n` for `n : ℕ` is `χ (n : ZMod q)`; `ZMod.χ₄` is Mathlib's nontrivial character modulo 4 with
values in `ℤ`. Sums "over `n ≤ x`" are over `n ∈ Icc 1 ⌊x⌋₊`. Every constant is named by an `∃` placed right
after the variables it may depend on, and before those it may not depend on.
-/

namespace SqTwistPlan

open Finset

/-- The coefficients of (T1) (the top-level audit's route): for a prime power `n = p^k`, `k ≥ 1` (so `p = n.minFac`,
`k = n.factorization p`), `lam χ n = w · χ(n) · log p`, where `w = 1` if `p = 2` or `p ≡ 1 (mod 4)`, `w = 2` if
`p ≡ 3 (mod 4)` and `k` is even, `w = 0` if `p ≡ 3 (mod 4)` and `k` is odd; `lam χ n = 0` if `n` is not a prime
power (then `Λ n = 0`). Note `χ(p)^k = χ(p^k)`. -/
noncomputable def lam {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ((if n.minFac % 4 = 3 then (if Even (n.factorization n.minFac) then 2 else 0) else 1 : ℝ) : ℂ) *
    χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)

/-! ## Seams used by several pieces -/

-- Feeds Sq.MainPsi (through PsiCore) and Sq.MainTwist (through MeanFromLam).
/-- The hyperbola cut, exact: for `g, h : ℕ → ℂ`, real `Y` and real `D > 0`,
`∑_{d m ≤ Y} g(d) h(m) = ∑_{d ≤ D} g(d) H(Y/d) + ∑_{m ≤ Y/D} h(m) (G(Y/m) − G(D))`, where
`G(u) = ∑_{1 ≤ d ≤ u} g(d)` and `H(u) = ∑_{1 ≤ m ≤ u} h(m)`. -/
def Hyperbola : Prop :=
  ∀ (g h : ℕ → ℂ) (Y D : ℝ), 0 < D →
    ∑ n ∈ Icc 1 ⌊Y⌋₊, ∑ z ∈ n.divisorsAntidiagonal, g z.1 * h z.2 =
      ∑ d ∈ Icc 1 ⌊D⌋₊, g d * ∑ m ∈ Icc 1 ⌊Y / (d : ℝ)⌋₊, h m +
        ∑ m ∈ Icc 1 ⌊Y / D⌋₊, h m * (∑ d ∈ Icc 1 ⌊Y / (m : ℝ)⌋₊, g d - ∑ d ∈ Icc 1 ⌊D⌋₊, g d)

-- Feeds Sq.MainTwist (through MeanFromLam) and Sq.BandBody (through OneModFour, if its proof uses it).
/-- Mertens' first theorem for `Λ`: there is `C ≥ 0` with `|∑_{n ≤ x} Λ(n)/n − log x| ≤ C` for every real
`x ≥ 1` (the sum is the pack mertens' `primePowerLogSum x`). -/
def MertensLam : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
    |∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) - Real.log x| ≤ C

/-! ## Route (P): `Sq.MainPsi` -/

-- Feeds Sq.MainPsi.
/-- (P), the identity `χΛ = (χμ) ⋆ (χ log)`: for every Dirichlet character `χ` (any level) and every `n`,
`χ(n) Λ(n) = ∑_{d m = n} χ(d) μ(d) · χ(m) log m` (both sides are `0` at `n = 0`). -/
def PsiConv : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ),
    χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) =
      ∑ z ∈ n.divisorsAntidiagonal,
        (χ z.1 * ((ArithmeticFunction.moebius z.1 : ℤ) : ℂ)) * (χ z.2 * ((Real.log z.2 : ℝ) : ℂ))

-- Feeds Sq.MainPsi.
/-- (P), partial summation: for a nonprincipal character `χ` modulo `q ≥ 1` (every partial sum of `χ` has
absolute value at most `q − 1`) and every real `y ≥ 1`, `|∑_{m ≤ y} χ(m) log m| ≤ 2 q log y`. -/
def CharLogSum : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → χ ≠ 1 →
    ∀ y : ℝ, 1 ≤ y → ‖∑ m ∈ Icc 1 ⌊y⌋₊, χ m * ((Real.log m : ℝ) : ℂ)‖ ≤ 2 * (q : ℝ) * Real.log y

-- Feeds Sq.MainPsi.
/-- (P) without the character: for every `A > 0` there is `C` (depending on `A` only) such that for all
`a, c : ℕ → ℂ` and `K, B ≥ 0` with `|a| ≤ 1`, `|c(m)| ≤ log m`, `|∑_{d ≤ u} a(d)| ≤ K u (log u)^{−(A+2)}` for
`u ≥ 2` and `|∑_{m ≤ y} c(m)| ≤ B log y` for `y ≥ 1`, one has, for every real `x ≥ 2`,
`|∑_{n ≤ x} ∑_{d m = n} a(d) c(m)| ≤ C (K + B) x (log x)^{−A}` (split at `d = √x`; for `MainPsi`,
`a = χμ`, `c = χ log`, `K = C_SWIK √q`, `B = 2q`). -/
def PsiCore : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (a c : ℕ → ℂ) (K B : ℝ), 0 ≤ K → 0 ≤ B →
    (∀ n : ℕ, ‖a n‖ ≤ 1) → (∀ m : ℕ, ‖c m‖ ≤ Real.log m) →
    (∀ u : ℝ, 2 ≤ u → ‖∑ d ∈ Icc 1 ⌊u⌋₊, a d‖ ≤ K * u * Real.log u ^ (-(A + 2))) →
    (∀ y : ℝ, 1 ≤ y → ‖∑ m ∈ Icc 1 ⌊y⌋₊, c m‖ ≤ B * Real.log y) →
    ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, ∑ z ∈ n.divisorsAntidiagonal, a z.1 * c z.2‖ ≤
        C * (K + B) * x * Real.log x ^ (-A)

/-! ## Route (T): `Sq.MainTwist` -/

-- Feeds Sq.MainTwist.
/-- (T1) For every Dirichlet character `χ` (any level), with `f = b χ`: the values of `lam χ` (zero off prime
powers; `χ(p)^k log p` at `p^k` for `p = 2` or `p ≡ 1 (4)`; `2 χ(p)^k log p` or `0` at `p^k` for `p ≡ 3 (4)`, as
`k` is even or odd), the bound `|lam χ| ≤ 2 Λ`, and the identity `f(n) log n = ∑_{d m = n} lam χ (d) f(m)` for
`n ≥ 1` (Euler factors `(1 − χ(p) X)^{−1}` and `(1 − χ(p)^2 X^2)^{−1}`). -/
def LamIdentity : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q),
    (∀ n : ℕ, ¬ IsPrimePow n → lam χ n = 0) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → (p = 2 ∨ p % 4 = 1) →
      lam χ (p ^ k) = χ p ^ k * ((Real.log p : ℝ) : ℂ)) ∧
    (∀ p k : ℕ, p.Prime → 1 ≤ k → p % 4 = 3 →
      lam χ (p ^ k) = if Even k then 2 * χ p ^ k * ((Real.log p : ℝ) : ℂ) else 0) ∧
    (∀ n : ℕ, ‖lam χ n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) ∧
    ∀ n : ℕ, 1 ≤ n →
      ((Sq.b n : ℝ) : ℂ) * χ n * ((Real.log n : ℝ) : ℂ) =
        ∑ z ∈ n.divisorsAntidiagonal, lam χ z.1 * (((Sq.b z.2 : ℝ) : ℂ) * χ z.2)

-- Feeds Sq.MainTwist.
/-- (T2) The general lemma, no character in it: for every real `a ≥ 1` there is `C_a` such that for all
`f, lam : ℕ → ℂ` and `M0 ≥ 1` with `|f| ≤ 1`, `|lam| ≤ 2Λ`, `f(n) log n = ∑_{d m = n} lam(d) f(m)` for `n ≥ 1`, and
`|∑_{d ≤ t} lam(d)| ≤ M0 t (log t)^{−(a+1)}` for every real `t ≥ 2`, one has
`|∑_{n ≤ Y} f(n)| ≤ C_a M0 Y (log Y)^{−a}` for every real `Y ≥ 2`. -/
def MeanFromLam : Prop :=
  ∀ a : ℝ, 1 ≤ a → ∃ C : ℝ, ∀ (f lam : ℕ → ℂ) (M0 : ℝ), 1 ≤ M0 →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    (∀ n : ℕ, ‖lam n‖ ≤ 2 * ArithmeticFunction.vonMangoldt n) →
    (∀ n : ℕ, 1 ≤ n →
      f n * ((Real.log n : ℝ) : ℂ) = ∑ z ∈ n.divisorsAntidiagonal, lam z.1 * f z.2) →
    (∀ t : ℝ, 2 ≤ t → ‖∑ d ∈ Icc 1 ⌊t⌋₊, lam d‖ ≤ M0 * t * Real.log t ^ (-(a + 1))) →
    ∀ Y : ℝ, 2 ≤ Y → ‖∑ n ∈ Icc 1 ⌊Y⌋₊, f n‖ ≤ C * M0 * Y * Real.log Y ^ (-a)

-- Feeds Sq.MainTwist.
/-- (T3) The hypothesis of (T2) for `lam χ`, with `M0 = C q`, from `Sq.PsiBody`: for every `A > 0` there is `C`
such that for every modulus `q ≥ 1`, every admissible `χ` modulo `q` and every real `t ≥ 2`,
`|∑_{d ≤ t} lam χ (d)| ≤ C q t (log t)^{−A}`. -/
def LamPrimeSum : Prop :=
  Sq.PsiBody → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → Sq.Admissible χ →
    ∀ t : ℝ, 2 ≤ t → ‖∑ d ∈ Icc 1 ⌊t⌋₊, lam χ d‖ ≤ C * (q : ℝ) * t * Real.log t ^ (-A)

-- Feeds Sq.MainTwist (through LamPrimeSum).
/-- (T3), the split: for every Dirichlet character `χ` (any level) and real `t ≥ 1`,
`|∑_{d ≤ t} lam χ (d) − (1/2) (∑_{n ≤ t} χ(n) Λ(n) + ∑_{n ≤ t} χ(n) χ₄(n) Λ(n))| ≤ √t log t`
(the difference is carried by the powers of `2` and the even powers of the primes `p ≡ 3 (4)`). -/
def LamSplit : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ), 1 ≤ t →
    ‖∑ d ∈ Icc 1 ⌊t⌋₊, lam χ d -
        (1 / 2 : ℂ) * (∑ n ∈ Icc 1 ⌊t⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) +
          ∑ n ∈ Icc 1 ⌊t⌋₊,
            χ n * ((ZMod.χ₄ n : ℤ) : ℂ) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ))‖ ≤
      Real.sqrt t * Real.log t

-- Feeds Sq.MainTwist (through LamPrimeSum).
/-- (T3), `Sq.PsiBody` for every nonprincipal character: for every `A > 0` there is `C` such that for every
`q ≥ 1`, every `χ` modulo `q` with conductor `≠ 1` and every real `x ≥ 2`,
`|∑_{n ≤ x} χ(n) Λ(n)| ≤ C q x (log x)^{−A}` (pass to the primitive character, conductor `> 2`; the prime powers
of the primes of `q` cost `O(q log x)`). -/
def PsiNonprincipal : Prop :=
  Sq.PsiBody → ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
    χ.conductor ≠ 1 → ∀ x : ℝ, 2 ≤ x →
      ‖∑ n ∈ Icc 1 ⌊x⌋₊, χ n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
        C * (q : ℝ) * x * Real.log x ^ (-A)

-- Feeds Sq.MainTwist (through LamPrimeSum).
/-- (T3), the twist by `χ₄`: for an admissible `χ` modulo `q ≥ 1` there is a character `ψ` modulo `4q` with
conductor `≠ 1` and `ψ(n) = χ(n) χ₄(n)` for every `n`. -/
def TwistChi4 : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q → Sq.Admissible χ →
    ∃ ψ : DirichletCharacter ℂ (4 * q), ψ.conductor ≠ 1 ∧ ∀ n : ℕ, ψ n = χ n * ((ZMod.χ₄ n : ℤ) : ℂ)

/-! ## Route (B): `Sq.BandBody`, `Sq.DensityBody`, `Sq.BSumBody` -/

-- Feeds Sq.BandBody, Sq.DensityBody, Sq.BSumBody (through Chi4Lam).
/-- (B1), the alternating series `L(1, χ₄)`: there is `L ≥ 2/3` with `|∑_{m ≤ z} χ₄(m)/m − L| ≤ 1/z` for every real
`z ≥ 1` (`L = π/4`). -/
def Chi4Recip : Prop :=
  ∃ L : ℝ, 2 / 3 ≤ L ∧ ∀ z : ℝ, 1 ≤ z →
    |∑ m ∈ Icc 1 ⌊z⌋₊, ((ZMod.χ₄ m : ℤ) : ℝ) / (m : ℝ) - L| ≤ 1 / z

-- Feeds Sq.BandBody, Sq.DensityBody, Sq.BSumBody (through Chi4Lam).
/-- (B1), the alternating series with `log`: `|∑_{n ≤ N} χ₄(n) log n / n| ≤ 1` for every `N` (`log n / n`
decreases for `n ≥ 3`). -/
def Chi4Log : Prop :=
  ∀ N : ℕ, |∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * Real.log n / (n : ℝ)| ≤ 1

-- Feeds Sq.BandBody, Sq.DensityBody, Sq.BSumBody (through OneModFour).
/-- (B1) There is `C ≥ 0` with `|∑_{n ≤ N} χ₄(n) Λ(n)/n| ≤ C` for every `N`. -/
def Chi4Lam : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |∑ n ∈ Icc 1 N, ((ZMod.χ₄ n : ℤ) : ℝ) * ArithmeticFunction.vonMangoldt n / (n : ℝ)| ≤ C

-- Feeds Sq.BandBody (and through it Sq.DensityBody, Sq.BSumBody).
/-- (B2) Mertens for the progression `1 (mod 4)`: there is `C ≥ 0` with
`|∑_{p ≤ y, p ≡ 1 (4)} log p / p − (1/2) log y| ≤ C` for every real `y ≥ 2`. -/
def OneModFour : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 2 ≤ y →
    |∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ p % 4 = 1), Real.log p / (p : ℝ) -
        1 / 2 * Real.log y| ≤ C

-- Feeds Sq.BandBody (and through it Sq.DensityBody, Sq.BSumBody).
/-- Partial summation, any weight (the pack mertens' transfer with a weight `a` on the primes and a density `κ`):
if `|∑_{p ≤ x} a(p) log p / p − κ log x| ≤ C0` for every real `x ≥ 2`, then
`|∑_{e^w < p ≤ e^{cw}} a(p)/p − κ log c| ≤ 2 C0 / w` for `c ≥ 1`, `w ≥ log 2` (the band sum written as in
`Sq.bBand`; with `a = Sq.b` it is `Sq.bBand c w`). -/
def Transfer : Prop :=
  ∀ (a : ℕ → ℝ) (κ C0 : ℝ),
    (∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime, a p * Real.log p / (p : ℝ) - κ * Real.log x| ≤ C0) →
    ∀ c w : ℝ, 1 ≤ c → Real.log 2 ≤ w →
      |∑ p ∈ (Icc 1 ⌊Real.exp (c * w)⌋₊).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ)), a p / (p : ℝ) -
          κ * Real.log c| ≤ 2 * C0 / w

end SqTwistPlan
