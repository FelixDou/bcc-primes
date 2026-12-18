import Mathlib
import FundLemmaDefs

/-!
# Frozen definitions for Moduli (the paper, Corollary cor:moduli, FIRST claim, lines 190-192; proof at
lines 501-507, first paragraph)

Imports Mathlib and the frozen `FundLemmaDefs` (for `FundLemma.Lower`) only. Only definitions; no proofs.

The conclusion.
* `Good b κ h` : there is a prime `p ≡ b (mod h)` with `h < p ≤ h exp((log h)^κ)`.
* `exc b κ H` : the integers `1 ≤ h ≤ H` coprime to `b` that are not `Good`.
* `ModuliBody` : for every integer `b ≠ 0` and all `A, κ > 0` there are `C, H0` with `#exc b κ H ≤ C H (log H)^{-A}`
 for `H ≥ H0`.

The five hypotheses of the target. Each is the text of a statement that is already kernel-checked outside this
stage (the top-level audit composes them at the audit); none is to be proved here.
* `CofIn` : the second display of Theorem thm:cofactor (lines 180-187) at `ξ = 1`, written without the structure
 `Dirty.Data` of the chain: `band c w` = the primes of `(e^w, e^{cw}]`, a tuple `a` takes one prime from each band
 `band c (w i)`, `i < K0`, with `w i = L^κ (8c)^{t_i}`, `t` strictly increasing, `c w_i ≤ L^ϑ`;
 `Sh K0 c w G ν x h = ∑_{a, x < ah - ν ≤ 2x} G(ah - ν)`; `Lw w n = Λ_w(n) = ∏_{p ≤ w} p/(p-1) · 1[P^-(n) > w]`.
 It is the text of `ThmCof.Std2Body` with `X : Data` replaced by `(K0, w)` and `ξ` by `1`.
* `APIn` : primes in progressions, `θ(y; d, r) = θ_d(y)/φ(d) + O(d y (log y)^{-A})` for every `d ≥ 1`, every `r`
 coprime to `d`, every real `y ≥ 2` (a consequence of the Siegel-Walfisz input of the chain).
* `FundLemma.Lower` : the lower bound of the fundamental lemma of sieve theory (FundLemma).
* `DyadicIn` : at least `c y / log y` primes in `(y, 2y]` for `y ≥ y0`.
* `BandEst` : `|∑_{p ∈ band c w} 1/p - log c| ≤ C / w` for `c ≥ 1`, `w ≥ log 2` (Mertens).

Target: `Main := CofIn → APIn → FundLemma.Lower → DyadicIn → BandEst → ModuliBody`.
-/

namespace Moduli

open Finset

/-! ## The conclusion -/

/-- There is a prime `p ≡ b (mod h)` with `h < p ≤ h exp((log h)^κ)`. -/
def Good (b : ℤ) (κ : ℝ) (h : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ b [ZMOD (h : ℤ)] ∧ (h : ℝ) < (p : ℝ) ∧
    (p : ℝ) ≤ (h : ℝ) * Real.exp (Real.log (h : ℝ) ^ κ)

open Classical in
/-- The exceptional moduli: `1 ≤ h ≤ H`, `(h, b) = 1`, not `Good`. -/
noncomputable def exc (b : ℤ) (κ H : ℝ) : Finset ℕ :=
  (Icc 1 ⌊H⌋₊).filter fun h : ℕ => Nat.Coprime h b.natAbs ∧ ¬ Good b κ h

/-- Corollary cor:moduli, first claim (lines 190-192). -/
def ModuliBody : Prop :=
  ∀ b : ℤ, b ≠ 0 → ∀ A κ : ℝ, 0 < A → 0 < κ → ∃ C H0 : ℝ, ∀ H : ℝ, H0 ≤ H →
    ((exc b κ H).card : ℝ) ≤ C * H * Real.log H ^ (-A)

/-! ## Hypothesis 1: Theorem thm:cofactor, second display, at `ξ = 1` -/

/-- The primes of the band `(e^w, e^{cw}]`. -/
noncomputable def band (c w : ℝ) : Finset ℕ :=
  (Finset.range (⌊Real.exp (c * w)⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Real.exp w < (p : ℝ))

/-- The model `Λ_w(n) = ∏_{p ≤ w} p/(p-1) · 1[every prime factor of n is > w]` (line 61). -/
noncomputable def Lw (w : ℝ) (n : ℕ) : ℝ :=
  (∏ p ∈ (Icc 1 ⌊w⌋₊).filter Nat.Prime, (p : ℝ) / ((p : ℝ) - 1)) *
    (if ∀ p ∈ n.primeFactors, w < (p : ℝ) then 1 else 0)

open Classical in
/-- `S_h = ∑_{a, x < ah - ν ≤ 2x} G(ah - ν)`, over the tuples `a` with one prime from each band `band c (w i)`;
`ah` is the product of the tuple times `h`. -/
noncomputable def Sh (K : ℕ) (c : ℝ) (w : Fin K → ℝ) (G : ℕ → ℂ) (ν : ℤ) (x : ℝ) (h : ℕ) : ℂ :=
  ∑ a : (i : Fin K) → {p : ℕ // p ∈ band c (w i)},
    if x < (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ∧
        (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν : ℤ) : ℝ) ≤ 2 * x then
      G (((((∏ i, (a i).1) * h : ℕ) : ℤ) - ν).toNat)
    else 0

/-- Theorem thm:cofactor, second display, standard start `w_1 = L^κ`, at `ξ = 1`. `B` depends on `A` only. -/
def CofIn : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ,
    ∀ (c κ θ : ℝ), 2 ≤ c → 0 < θ → θ < 1 / 2 → 0 < κ → κ < θ → κ < (1 - 2 * θ) / 3 →
      ∃ K0 : ℕ, 1 ≤ K0 ∧ ∀ ν : ℤ, ν ≠ 0 →
        ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
          ∀ (w : Fin K0 → ℝ) (wc : ℝ),
            (∃ t : Fin K0 → ℕ, StrictMono t ∧ ∀ i : Fin K0, w i = Real.log x ^ κ * (8 * c) ^ (t i)) →
            (∀ i : Fin K0, c * w i ≤ Real.log x ^ θ) →
            Real.log x ^ B ≤ wc → wc ≤ Real.exp (Real.log x ^ (1 - κ)) →
            ∑ h ∈ Icc 1 (⌊2 * x⌋₊ + ν.natAbs),
                ‖Sh K0 c w (fun n : ℕ => (((ArithmeticFunction.vonMangoldt n - Lw wc n : ℝ)) : ℂ)) ν x h‖ ≤
              C * x * Real.log x ^ (-A)

/-! ## Hypothesis 2: primes in progressions -/

/-- `θ(y; d, r)`: the sum of `log p` over the primes `p ≤ y` with `p ≡ r (mod d)`. -/
noncomputable def thetaAP (d r : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ p % d = r % d), Real.log (p : ℝ)

/-- `θ_d(y)`: the sum of `log p` over the primes `p ≤ y` that do not divide `d`. -/
noncomputable def thetaCop (d : ℕ) (y : ℝ) : ℝ :=
  ∑ p ∈ (Icc 1 ⌊y⌋₊).filter (fun p : ℕ => p.Prime ∧ ¬ p ∣ d), Real.log (p : ℝ)

/-- Primes in progressions with a saving of any power of `log y`, uniformly in the modulus. -/
def APIn : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ d r : ℕ, 1 ≤ d → Nat.Coprime r d → ∀ y : ℝ, 2 ≤ y →
    |thetaAP d r y - thetaCop d y / (d.totient : ℝ)| ≤ C * (d : ℝ) * y * Real.log y ^ (-A)

/-! ## Hypothesis 4: primes in dyadic intervals -/

/-- The number of primes in `(y, 2y]`. -/
noncomputable def dyadicCount (y : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊2 * y⌋₊).filter fun p : ℕ => p.Prime ∧ y < (p : ℝ)).card

/-- At least `c y / log y` primes in `(y, 2y]`. -/
def DyadicIn : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ y0 : ℝ, ∀ y : ℝ, y0 ≤ y → c * y / Real.log y ≤ (dyadicCount y : ℝ)

/-! ## Hypothesis 5: the band sum -/

/-- `V = ∑_{p ∈ band c w} 1/p`. -/
noncomputable def Vsum (c w : ℝ) : ℝ := ∑ p ∈ band c w, (1 : ℝ) / p

/-- `|V - log c| ≤ C / w`, uniformly in `c ≥ 1` and `w ≥ log 2`. -/
def BandEst : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 1 ≤ c → ∀ w : ℝ, Real.log 2 ≤ w → |Vsum c w - Real.log c| ≤ C / w

/-! ## Target and pins -/

/-- The first claim of Corollary cor:moduli from Theorem thm:cofactor and four classical facts. -/
def Main : Prop := CofIn → APIn → FundLemma.Lower → DyadicIn → BandEst → ModuliBody

/-- Pin on `Good`: `p = 3` for `h = 2`, `b = 1`; no prime for `h = 1` (the range `1 < p ≤ 1` is empty); the lower
end is strict (`h = 2`, `b = 2`: only `p = 2`); the upper end is included (`h = 2`, `b = 1`, `κ` with
`(log 2)^κ = log(3/2)`: only `p = 3 = 2 exp(log(3/2))`); a negative class (`h = 3`, `b = -1`: `p = 5`). -/
def GoodPin : Prop :=
  Good 1 1 2 ∧ ¬ Good 1 1 1 ∧ (∀ κ : ℝ, ¬ Good 2 κ 2) ∧
    Good 1 (Real.log (Real.log (3 / 2)) / Real.log (Real.log 2)) 2 ∧ Good (-1) 1 3

/-- Pin on `exc`: for `b = 1` the modulus `1` is exceptional and `2` is not; for `b = 2` the modulus `2` is left
out because it is not coprime to `b` (although it is not `Good`). -/
def ExcPin : Prop := exc 1 1 2 = {1} ∧ exc 2 1 2 = {1} ∧ ¬ Good 2 1 2

end Moduli
