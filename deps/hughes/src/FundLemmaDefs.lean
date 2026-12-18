import Mathlib

/-!
# Frozen definitions for FundLemma: the Fundamental Lemma of sieve theory

Source: J. Friedlander and H. Iwaniec, *Opera de Cribro* (AMS Colloquium Publications 57, 2010), Section 6.5,
Theorem 6.9 (the bounds (6.78), (6.79)), with the dimension condition (5.38) of Section 5.5 and the beta-sieve
(6.55) of Section 6.4. Only definitions; no proofs. Nothing here depends on any other file of the formalization.

* `primesLT z` : the primes `p < z` (`z` real).
* `V g z = ∏_{p < z} (1 - g p)` ((5.12)); `gm g d = ∏_{p ∣ d} g p`, the density at a squarefree `d`.
* `Dim g κ K z` : the one-sided dimension condition (5.38), `V(w)/V(z) ≤ K (log z / log w)^κ` for every real
 `2 ≤ w < z`, written without the division.
* `lvl z D` : the squarefree `d < D` all of whose prime factors are `< z` (the divisors of `P(z)` below `D`).
* `S A a z = ∑_{n ∈ A, no prime p < z divides n} a n`, the sifted sum of the finite weighted set `(A, a)`;
 `Ad A a d = ∑_{n ∈ A, d ∣ n} a n`; `Rem A a X g z D = ∑_{d ∈ lvl z D} |Ad A a d - X * gm g d|`, the remainder
 `∑_{d ∣ P(z), d < D} |r_d|` for the approximation `A_d = X g(d) + r_d`.
* `Lower` : (6.79): if `κ > 0`, `K ≥ 1`, `z ≥ 2`, `D ≥ z^(9κ+1)`, `0 ≤ g(p) < 1` for the primes `p < z`, (5.38)
 holds, the weights are nonnegative and `X ≥ 0`, then with `s = log D / log z`
 `S(A, z) ≥ X V(z) (1 - e^(9κ - s) K^10) - Rem`.
* `Upper` : (6.78): the same with `D ≥ z^(9κ+2)`: `S(A, z) ≤ X V(z) (1 + e^(9κ - s) K^10) + Rem`.

Differences from the printed Theorem 6.9, all deliberate: `κ > 0` (printed `κ ≥ 0`); `K ≥ 1` (printed `K > 1`);
the remainder is the sum of `|r_d|` over all `d ∣ P(z)`, `d < D` (printed: the signed sums `∑ λ_d^± r_d` with
weights `|λ_d^±| ≤ 1` supported there); the upper bound is stated for `D ≥ z^(9κ+2)` (printed `D ≥ z^(9κ+1)` for
both; Proposition 6.7 gives the upper bound for `s ≥ β + 1` only, `β = 9κ + 1`); `g` is any real function with
`0 ≤ g(p) < 1` at the primes `p < z` (`g(p) = 0` allowed), and its values elsewhere are not used.
-/

namespace FundLemma

open Finset

/-- The primes `p < z`. -/
noncomputable def primesLT (z : ℝ) : Finset ℕ := (Finset.range ⌈z⌉₊).filter Nat.Prime

/-- `V(z) = ∏_{p < z} (1 - g(p))`. -/
noncomputable def V (g : ℕ → ℝ) (z : ℝ) : ℝ := ∏ p ∈ primesLT z, (1 - g p)

/-- The density at `d`: `∏_{p ∣ d} g(p)`. -/
noncomputable def gm (g : ℕ → ℝ) (d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, g p

/-- The dimension condition (5.38): `V(w) ≤ K (log z / log w)^κ V(z)` for every real `2 ≤ w < z`. -/
def Dim (g : ℕ → ℝ) (κ K z : ℝ) : Prop :=
  ∀ w : ℝ, 2 ≤ w → w < z → V g w ≤ K * (Real.log z / Real.log w) ^ κ * V g z

open Classical in
/-- The squarefree `d < D` all of whose prime factors are `< z`. -/
noncomputable def lvl (z D : ℝ) : Finset ℕ :=
  (Finset.range ⌈D⌉₊).filter fun d : ℕ => Squarefree d ∧ ∀ p ∈ d.primeFactors, (p : ℝ) < z

/-- The sifted sum `S(A, z) = ∑_{n ∈ A, (n, P(z)) = 1} a_n`. -/
noncomputable def S (A : Finset ℕ) (a : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∑ n ∈ A.filter (fun n : ℕ => ∀ p ∈ primesLT z, ¬ p ∣ n), a n

/-- `A_d = ∑_{n ∈ A, d ∣ n} a_n`. -/
noncomputable def Ad (A : Finset ℕ) (a : ℕ → ℝ) (d : ℕ) : ℝ := ∑ n ∈ A.filter (fun n : ℕ => d ∣ n), a n

/-- The remainder `∑_{d ∣ P(z), d < D} |A_d - X g(d)|`. -/
noncomputable def Rem (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ) (g : ℕ → ℝ) (z D : ℝ) : ℝ :=
  ∑ d ∈ lvl z D, |Ad A a d - X * gm g d|

/-- The lower bound (6.79) of the Fundamental Lemma, sifting variable `s = log D / log z ≥ 9κ + 1`. -/
def Lower : Prop :=
  ∀ κ K z D : ℝ, 0 < κ → 1 ≤ K → 2 ≤ z → z ^ (9 * κ + 1) ≤ D →
    ∀ g : ℕ → ℝ, (∀ p ∈ primesLT z, 0 ≤ g p ∧ g p < 1) → Dim g κ K z →
      ∀ (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ), (∀ n ∈ A, 0 ≤ a n) → 0 ≤ X →
        X * V g z * (1 - Real.exp (9 * κ - Real.log D / Real.log z) * K ^ 10) - Rem A a X g z D ≤ S A a z

/-- The upper bound (6.78) of the Fundamental Lemma, sifting variable `s = log D / log z ≥ 9κ + 2`. -/
def Upper : Prop :=
  ∀ κ K z D : ℝ, 0 < κ → 1 ≤ K → 2 ≤ z → z ^ (9 * κ + 2) ≤ D →
    ∀ g : ℕ → ℝ, (∀ p ∈ primesLT z, 0 ≤ g p ∧ g p < 1) → Dim g κ K z →
      ∀ (A : Finset ℕ) (a : ℕ → ℝ) (X : ℝ), (∀ n ∈ A, 0 ≤ a n) → 0 ≤ X →
        S A a z ≤ X * V g z * (1 + Real.exp (9 * κ - Real.log D / Real.log z) * K ^ 10) + Rem A a X g z D

/-- Pin: the primes below `7`, below `2` and below `5/2`. -/
def PrimesPin : Prop := primesLT 7 = {2, 3, 5} ∧ primesLT 2 = ∅ ∧ primesLT (5 / 2) = {2}

/-- Pin: `V` and `gm` at small arguments. -/
def VPin : Prop :=
  ∀ g : ℕ → ℝ, V g 2 = 1 ∧ V g 4 = (1 - g 2) * (1 - g 3) ∧ gm g 1 = 1 ∧ gm g 6 = g 2 * g 3

/-- Pin: the levels: `d < 7` (and `d < 13/2`) squarefree with prime factors `< 4`; with prime factors `< 3`. -/
def LvlPin : Prop := lvl 4 7 = {1, 2, 3, 6} ∧ lvl 4 (13 / 2) = {1, 2, 3, 6} ∧ lvl 3 7 = {1, 2}

/-- Pin: the integers `0, …, 6` with weight `1`: two of them (`1`, `5`) have no prime factor `< 4` (`0` is
divisible by every prime); four are even; all seven are multiples of `1`. -/
def SiftPin : Prop :=
  S (Finset.range 7) (fun _ => 1) 4 = 2 ∧ Ad (Finset.range 7) (fun _ => 1) 2 = 4 ∧
    Ad (Finset.range 7) (fun _ => 1) 1 = 7

/-- Pin (non-vacuity of the hypotheses): the zero density has every dimension, with `K = 1`. -/
def DimPin : Prop := ∀ κ z : ℝ, 0 ≤ κ → Dim (fun _ => 0) κ 1 z

end FundLemma
